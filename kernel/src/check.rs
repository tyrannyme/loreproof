//! Static checks (spec 2.5, 2.6) and the resolved, well-formed view they produce.
use crate::syntax::{Atom, Dom as SDom, Lit, Located, Op, Pos, Stmt, Sum, Term};
use crate::Error;
use std::collections::HashMap;

/// A value: an integer, or an entity id (see `View::ents` for how ids are ordered).
pub type Val = i64;

/// A column or variable type.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Ty {
    Sort(usize),
    Int,
    Time,
}

impl Ty {
    /// Whether the type is `int` or `time`.
    pub fn numeric(self) -> bool {
        !matches!(self, Ty::Sort(_))
    }
}

/// A resolved term: rule variable, `_`, constant of the column's type, or unknown.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum T {
    Var(usize),
    Any,
    Const(Val),
    Unk(usize),
}

/// A resolved atom.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct RAtom {
    pub pred: usize,
    pub args: Vec<T>,
}

/// A resolved literal; a guard carries `true` when it compares entities.
#[derive(Clone, Debug)]
pub enum RLit {
    Pos(RAtom),
    Neg(RAtom),
    Guard(Vec<(i64, T)>, Op, Vec<(i64, T)>, bool),
}

/// A rule or constraint; a constraint's head is its own predicate over its head variables, which come first in `vars`.
/// `vars` gives each variable's name and type, indexed by `T::Var`; `at` is the statement's position; `stmt` indexes
/// `View::stmts` (`None` for the built-in `before_violated`).
#[derive(Clone, Debug)]
pub struct Rule {
    pub head: RAtom,
    pub body: Vec<RLit>,
    pub vars: Vec<(String, Ty)>,
    pub at: Pos,
    pub stmt: Option<usize>,
}

/// A predicate or constraint. A constraint's columns are the types of its head variables; `guarded` is recorded only.
#[derive(Clone, Debug)]
pub struct Pred {
    pub name: String,
    pub cols: Vec<Ty>,
    pub derived: bool,
    pub constraint: bool,
    pub guarded: bool,
}

/// The domain of an unknown: an integer range or a set of entity ids.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Dom {
    Range(Val, Val),
    Set(Vec<Val>),
}

impl Dom {
    /// Whether the domain contains the value.
    pub fn has(&self, v: Val) -> bool {
        match self {
            Dom::Range(lo, hi) => *lo <= v && v <= *hi,
            Dom::Set(s) => s.contains(&v),
        }
    }
}

/// A declared unknown; the name keeps its `?`; `sealed` is recorded only.
#[derive(Clone, Debug)]
pub struct Unknown {
    pub name: String,
    pub ty: Ty,
    pub dom: Dom,
    pub sealed: bool,
}

/// A well-formed view: the user's statements as parsed, and their resolved form, which includes the built-ins of spec 2.5.
#[derive(Clone, Debug, Default)]
pub struct View {
    /// The user's statements as parsed, in file order, duplicates included; `Display` gives each one's canonical text.
    pub stmts: Vec<Located>,
    /// Sort names; `Ty::Sort` indexes them.
    pub sorts: Vec<String>,
    /// Entities as (name, sort index), sorted bytewise by name; an entity's value is its index here. So comparing two
    /// ids compares the names bytewise, which is what entity guards do (spec 2.4): `eval` and `proof` rely on this.
    pub ents: Vec<(String, usize)>,
    /// Predicates and constraints; `RAtom::pred` indexes them.
    pub preds: Vec<Pred>,
    /// Unknowns; `T::Unk` indexes them.
    pub unks: Vec<Unknown>,
    /// Facts as written (constants and unknowns), without duplicates, in first-occurrence order.
    pub facts: Vec<RAtom>,
    /// Rules and constraints.
    pub rules: Vec<Rule>,
    /// Closures (constants and `_`).
    pub closures: Vec<RAtom>,
    /// Indices into `rules`, grouped by stratum: one per strongly connected component of the dependency graph, in an
    /// order where every predicate is computed before those that depend on it.
    pub strata: Vec<Vec<usize>>,
    /// For each predicate: some fact containing an unknown belongs to it or to a base predicate it depends on (spec 3.4).
    pub uncertain: Vec<bool>,
    names: HashMap<String, usize>,
    unk_names: HashMap<String, usize>,
}

/// The built-in declarations of spec 2.5.
pub const PRELUDE: &str = "pred before(time, time, int).\n\
     constraint before_violated(A, B, G) :- before(A, B, G), A + G > B.\n";

fn fail<X>(code: &'static str, at: &Pos, msg: String) -> Result<X, Error> {
    Err(Error::at(code, &at.file, at.line, msg))
}

/// Evaluates one side of a numeric guard left to right in 64-bit arithmetic (spec 2.4); `None` on overflow.
#[inline] // On the evaluator's hottest path, in another module.
pub fn sum(side: &[(i64, T)], val: impl Fn(T) -> Val) -> Option<Val> {
    let mut acc = val(side[0].1);
    for &(sign, t) in &side[1..] {
        acc = if sign > 0 { acc.checked_add(val(t))? } else { acc.checked_sub(val(t))? };
    }
    Some(acc)
}

type Vars = Vec<(String, Option<Ty>)>;

fn var(vars: &mut Vars, x: &str) -> usize {
    vars.iter().position(|v| v.0 == x).unwrap_or_else(|| {
        vars.push((x.to_string(), None));
        vars.len() - 1
    })
}

impl View {
    /// The index of a predicate or constraint by name.
    pub fn pred(&self, n: &str) -> Option<usize> {
        self.names.get(n).copied()
    }
    /// The id of an entity by name.
    pub fn ent(&self, n: &str) -> Option<usize> {
        self.ents.binary_search_by(|e| e.0.as_str().cmp(n)).ok()
    }
    /// The index of an unknown by name (with its `?`).
    pub fn unk(&self, n: &str) -> Option<usize> {
        self.unk_names.get(n).copied()
    }
    fn add_pred(&mut self, p: Pred) {
        self.names.insert(p.name.clone(), self.preds.len());
        self.preds.push(p);
    }
    fn ty(&self, n: &str) -> Option<Ty> {
        match n {
            "int" => Some(Ty::Int),
            "time" => Some(Ty::Time),
            _ => self.sorts.iter().position(|s| s == n).map(Ty::Sort),
        }
    }
    /// Canonical text of a value of the given type (spec 5.1).
    pub fn val(&self, ty: Ty, v: Val) -> String {
        match ty {
            Ty::Sort(_) => self.ents[v as usize].0.clone(),
            _ => v.to_string(),
        }
    }
    /// Canonical text of a non-variable term.
    pub fn term(&self, ty: Ty, t: T) -> String {
        match t {
            T::Const(v) => self.val(ty, v),
            T::Unk(u) => self.unks[u].name.clone(),
            T::Any | T::Var(_) => "_".into(),
        }
    }
    /// Canonical text of an atom over already-rendered arguments.
    pub fn show(&self, pred: usize, args: impl Iterator<Item = String>) -> String {
        format!("{}({})", self.preds[pred].name, args.collect::<Vec<_>>().join(","))
    }
    /// Canonical text of a variable-free atom.
    pub fn atom(&self, a: &RAtom) -> String {
        self.show(a.pred, a.args.iter().zip(&self.preds[a.pred].cols).map(|(t, ty)| self.term(*ty, *t)))
    }
    /// Text of a variable-free guard, such as `3 + 16 <= 20` or `?e != alda`.
    pub fn guard_text(&self, l: &[(i64, T)], op: Op, r: &[(i64, T)], ent: bool) -> String {
        let side = |s: &[(i64, T)]| {
            let mut out = String::new();
            for (i, &(sign, t)) in s.iter().enumerate() {
                out += if i == 0 {
                    ""
                } else if sign > 0 {
                    " + "
                } else {
                    " - "
                };
                out += &self.term(if ent { Ty::Sort(0) } else { Ty::Int }, t);
            }
            out
        };
        format!("{} {} {}", side(l), op.text(), side(r))
    }
    /// Whether a closure covers a pattern: in every column the closure has `_` or the same constant (spec 3.4, 4.2).
    pub fn covers(c: &RAtom, p: &RAtom) -> bool {
        c.pred == p.pred && c.args.iter().zip(&p.args).all(|(c, p)| *c == T::Any || (c == p && matches!(p, T::Const(_))))
    }
    /// Whether a fact may match a pattern: no column separates them (spec 4.2, `absent` rule 2).
    pub fn may_match(&self, f: &RAtom, p: &RAtom) -> bool {
        f.pred == p.pred
            && !f.args.iter().zip(&p.args).any(|(&f, &p)| match (f, p) {
                (_, T::Any) => false,
                (T::Const(a), T::Const(b)) => a != b,
                (T::Const(c), T::Unk(u)) | (T::Unk(u), T::Const(c)) => !self.unks[u].dom.has(c),
                _ => false,
            })
    }

    fn resolve(&self, t: &Term, ty: Ty, vars: &mut Vars, at: &Pos) -> Result<T, Error> {
        match t {
            Term::Any => Ok(T::Any),
            Term::Int(n) if ty.numeric() => Ok(T::Const(*n)),
            Term::Int(n) => fail("type", at, format!("integer {n} in an entity column")),
            Term::Ent(e) => {
                let id = self.ent(e).map_or_else(|| fail("name", at, format!("undeclared entity {e}")), Ok)?;
                if Ty::Sort(self.ents[id].1) != ty {
                    return fail("type", at, format!("entity {e} has the wrong sort"));
                }
                Ok(T::Const(id as Val))
            }
            Term::Unk(u) => {
                let k = self.unk(u).map_or_else(|| fail("name", at, format!("undeclared unknown {u}")), Ok)?;
                if self.unks[k].ty != ty {
                    return fail("type", at, format!("unknown {u} has the wrong type"));
                }
                Ok(T::Unk(k))
            }
            Term::Var(x) => {
                let k = var(vars, x);
                match vars[k].1 {
                    Some(t0) if t0 != ty => fail("type", at, format!("variable {x} is used with two types")),
                    _ => {
                        vars[k].1 = Some(ty);
                        Ok(T::Var(k))
                    }
                }
            }
        }
    }

    fn resolve_atom(&self, a: &Atom, vars: &mut Vars, at: &Pos) -> Result<RAtom, Error> {
        let pred = self.pred(&a.pred).filter(|&p| !self.preds[p].constraint);
        let pred = pred.map_or_else(|| fail("name", at, format!("undeclared predicate {}", a.pred)), Ok)?;
        let cols = &self.preds[pred].cols;
        if cols.len() != a.args.len() {
            return fail("type", at, format!("{} takes {} arguments", a.pred, cols.len()));
        }
        let args = a.args.iter().zip(cols).map(|(t, ty)| self.resolve(t, *ty, vars, at)).collect::<Result<_, _>>()?;
        Ok(RAtom { pred, args })
    }

    /// Types a guard (spec 2.4); untyped variables are left to the safety check.
    fn guard(&self, l: &Sum, op: Op, r: &Sum, vars: &mut Vars, at: &Pos) -> Result<RLit, Error> {
        let mut side = |s: &Sum| -> Result<Vec<(i64, T, Option<Ty>)>, Error> {
            s.iter()
                .map(|(sign, t)| match t {
                    Term::Var(x) => {
                        let k = var(vars, x);
                        Ok((*sign, T::Var(k), vars[k].1))
                    }
                    Term::Unk(u) => match self.unk(u) {
                        Some(k) => Ok((*sign, T::Unk(k), Some(self.unks[k].ty))),
                        None => fail("name", at, format!("undeclared unknown {u}")),
                    },
                    Term::Int(n) => Ok((*sign, T::Const(*n), Some(Ty::Int))),
                    Term::Ent(e) => match self.ent(e) {
                        Some(id) => Ok((*sign, T::Const(id as Val), Some(Ty::Sort(self.ents[id].1)))),
                        None => fail("name", at, format!("undeclared entity {e}")),
                    },
                    Term::Any => unreachable!("the grammar has no _ in guards"),
                })
                .collect()
        };
        let (ls, rs) = (side(l)?, side(r)?);
        let sort = |t: Option<Ty>| matches!(t, Some(Ty::Sort(_)));
        let ent = ls.len() == 1 && rs.len() == 1 && (sort(ls[0].2) || sort(rs[0].2));
        if ent {
            if let (Some(a), Some(b)) = (ls[0].2, rs[0].2) {
                if a != b {
                    return fail("type", at, "guard compares values of different types".into());
                }
            }
        } else if ls.iter().chain(&rs).any(|x| sort(x.2)) {
            return fail("type", at, "entity used in arithmetic".into());
        }
        let strip = |s: Vec<(i64, T, Option<Ty>)>| s.into_iter().map(|x| (x.0, x.1)).collect();
        Ok(RLit::Guard(strip(ls), op, strip(rs), ent))
    }

    /// Resolves, types and safety-checks a rule (`head`) or a constraint (`cons`, its predicate and head variables).
    fn rule(
        &self,
        head: Option<&Atom>,
        cons: Option<(usize, &[String])>,
        body: &[Lit],
        at: &Pos,
        stmt: Option<usize>,
    ) -> Result<Rule, Error> {
        let mut vars: Vars = vec![];
        let head = match (head, cons) {
            (Some(h), _) => {
                let h = self.resolve_atom(h, &mut vars, at)?;
                if self.preds[h.pred].name == "before" {
                    return fail("name", at, "the built-in before cannot be a rule head".into());
                }
                h
            }
            (None, Some((c, vs))) => RAtom { pred: c, args: vs.iter().map(|x| T::Var(var(&mut vars, x))).collect() },
            (None, None) => unreachable!("a rule has a head or is a constraint"),
        };
        let mut lits = vec![];
        for l in body {
            match l {
                Lit::Pos(a) => lits.push(Some(RLit::Pos(self.resolve_atom(a, &mut vars, at)?))),
                Lit::Neg(a) => lits.push(Some(RLit::Neg(self.resolve_atom(a, &mut vars, at)?))),
                Lit::Guard(..) => lits.push(None),
            }
        }
        for (l, slot) in body.iter().zip(lits.iter_mut()) {
            if let Lit::Guard(a, op, b) = l {
                *slot = Some(self.guard(a, *op, b, &mut vars, at)?);
            }
        }
        let body: Vec<RLit> = lits.into_iter().flatten().collect();
        let mut positive = vec![false; vars.len()];
        for l in &body {
            if let RLit::Pos(a) = l {
                for t in &a.args {
                    if let T::Var(v) = t {
                        positive[*v] = true;
                    }
                }
            }
        }
        // Every variable occurs in the head, an atom or a guard; safe means each one occurs in a positive atom.
        if let Some(v) = positive.iter().position(|p| !p) {
            return fail("unsafe", at, format!("variable {} does not occur in a positive body atom", vars[v].0));
        }
        let vars = vars.into_iter().map(|(n, t)| (n, t.expect("variables of positive atoms are typed"))).collect();
        Ok(Rule { head, body, vars, at: at.clone(), stmt })
    }
}

/// Checks the statements (the first `builtin` of them come from the prelude) and builds the view.
pub fn check(mut stmts: Vec<Located>, builtin: usize) -> Result<View, Error> {
    let mut v = View::default();
    let user = |i: usize, n: &str| i >= builtin && (n == "before" || n == "before_violated");
    for l in &stmts {
        if let Stmt::Sort(s) = &l.stmt {
            if !v.sorts.contains(s) {
                v.sorts.push(s.clone());
            }
        }
    }
    // Predicates and entities.
    let mut decl: Vec<&Stmt> = vec![];
    let mut ents: Vec<(String, usize, &Pos)> = vec![];
    for (i, l) in stmts.iter().enumerate() {
        match &l.stmt {
            Stmt::Pred(n, tys, guarded) => {
                if user(i, n) {
                    return fail("name", &l.at, format!("built-in {n} cannot be redeclared"));
                }
                if let Some(p) = v.pred(n) {
                    // Parsed statements are equal exactly when their canonical texts are (spec 2.3): `[01, 2]` is `[1, 2]`.
                    if decl[p] != &l.stmt {
                        return fail("name", &l.at, format!("conflicting declaration of {n}"));
                    }
                    continue;
                }
                let cols = tys.iter().map(|t| v.ty(t)).collect::<Option<Vec<_>>>();
                let cols = cols.map_or_else(|| fail("name", &l.at, format!("undeclared sort in {n}")), Ok)?;
                v.add_pred(Pred { name: n.clone(), cols, derived: false, constraint: false, guarded: *guarded });
                decl.push(&l.stmt);
            }
            Stmt::Entity(n, s) => match v.ty(s) {
                Some(Ty::Sort(k)) => ents.push((n.clone(), k, &l.at)),
                _ => return fail("name", &l.at, format!("undeclared sort {s}")),
            },
            _ => {}
        }
    }
    // This sort assigns entity ids in bytewise name order (see `View::ents`).
    ents.sort_by(|a, b| (&a.0, a.1).cmp(&(&b.0, b.1)));
    for w in ents.windows(2) {
        if w[0].0 == w[1].0 && w[0].1 != w[1].1 {
            return fail("name", w[1].2, format!("entity {} declared with two sorts", w[1].0));
        }
    }
    ents.dedup_by(|a, b| a.0 == b.0);
    v.ents = ents.into_iter().map(|e| (e.0, e.1)).collect();
    // Unknowns and constraint names.
    let mut udecl: Vec<&Stmt> = vec![];
    for (i, l) in stmts.iter().enumerate() {
        match &l.stmt {
            Stmt::Unknown(u, ty, dom, sealed) => {
                if let Some(k) = v.unk(u) {
                    if udecl[k] != &l.stmt {
                        return fail("name", &l.at, format!("conflicting declaration of {u}"));
                    }
                    continue;
                }
                let ty = v.ty(ty).map_or_else(|| fail("name", &l.at, format!("undeclared sort {ty}")), Ok)?;
                let dom = match dom {
                    SDom::Range(lo, hi) if lo > hi => return fail("type", &l.at, format!("empty range for {u}")),
                    SDom::Range(lo, hi) => Dom::Range(*lo, *hi),
                    SDom::Set(es) => {
                        let mut ids = vec![];
                        for e in es {
                            match v.resolve(&Term::Ent(e.clone()), ty, &mut vec![], &l.at)? {
                                T::Const(id) if !ids.contains(&id) => ids.push(id),
                                _ => return fail("type", &l.at, format!("{e} repeated in the domain of {u}")),
                            }
                        }
                        Dom::Set(ids)
                    }
                };
                v.unk_names.insert(u.clone(), v.unks.len());
                v.unks.push(Unknown { name: u.clone(), ty, dom, sealed: *sealed });
                udecl.push(&l.stmt);
            }
            Stmt::Constraint(n, ..) => {
                if user(i, n) || v.pred(n).is_some() {
                    return fail("name", &l.at, format!("constraint name {n} is already taken"));
                }
                v.add_pred(Pred { name: n.clone(), cols: vec![], derived: true, constraint: true, guarded: false });
            }
            _ => {}
        }
    }
    for l in &stmts {
        // A rule head `before` is reported as a name error below, not as facts on a derived predicate.
        if let Some(p) = if let Stmt::Rule(h, _) = &l.stmt { v.pred(&h.pred).filter(|_| h.pred != "before") } else { None } {
            v.preds[p].derived = true;
        }
    }
    // Facts, rules, constraints and closures. `stmt` indexes the user's statements, which follow the built-in ones.
    for (i, l) in stmts.iter().enumerate() {
        let stmt = i.checked_sub(builtin);
        match &l.stmt {
            Stmt::Fact(a) | Stmt::Closed(a) => {
                let ra = v.resolve_atom(a, &mut vec![], &l.at)?;
                if v.preds[ra.pred].derived {
                    return fail("type", &l.at, format!("derived predicate {} cannot have facts or closures", a.pred));
                }
                if matches!(l.stmt, Stmt::Fact(_)) {
                    v.facts.push(ra)
                } else {
                    v.closures.push(ra)
                }
            }
            Stmt::Rule(h, b) => v.rules.push(v.rule(Some(h), None, b, &l.at, stmt)?),
            Stmt::Constraint(n, vs, b) => {
                if let Some(x) = vs.iter().enumerate().find_map(|(i, x)| vs[..i].contains(x).then_some(x)) {
                    return fail("type", &l.at, format!("variable {x} is repeated in the head of {n}"));
                }
                let c = v.pred(n).expect("constraint registered above");
                let r = v.rule(None, Some((c, vs)), b, &l.at, stmt)?;
                v.preds[c].cols = r.vars[..vs.len()].iter().map(|x| x.1).collect();
                v.rules.push(r);
            }
            _ => {}
        }
    }
    // Facts without duplicates, first occurrence kept: sorted, each copy follows its first occurrence.
    let mut order: Vec<usize> = (0..v.facts.len()).collect();
    order.sort_unstable_by(|&a, &b| v.facts[a].cmp(&v.facts[b]).then(a.cmp(&b)));
    let mut keep = vec![true; v.facts.len()];
    for w in order.windows(2).filter(|w| v.facts[w[0]] == v.facts[w[1]]) {
        keep[w[1]] = false;
    }
    let mut keep = keep.into_iter();
    v.facts.retain(|_| keep.next().unwrap_or(false));
    stratify(&mut v)?;
    v.stmts = stmts.split_off(builtin);
    Ok(v)
}

/// Groups rules into strata, one per strongly connected component of the graph with an edge from each rule's head
/// to each predicate of its body; rejects a negated atom inside its head's component (spec 2.6.7). Also computes
/// `uncertain`. Tarjan's algorithm, with an explicit stack: linear time, no recursion.
fn stratify(v: &mut View) -> Result<(), Error> {
    const NONE: usize = usize::MAX;
    let n = v.preds.len();
    let mut adj = vec![vec![]; n];
    for r in &v.rules {
        for l in &r.body {
            if let RLit::Pos(a) | RLit::Neg(a) = l {
                adj[r.head.pred].push(a.pred);
            }
        }
    }
    // Components are numbered in the order Tarjan completes them, which puts every component after those it reaches.
    let (mut index, mut low, mut comp) = (vec![NONE; n], vec![0; n], vec![NONE; n]);
    let (mut stack, mut next, mut ncomp) = (vec![], 0, 0);
    for root in 0..n {
        if index[root] != NONE {
            continue;
        }
        let mut calls = vec![(root, 0)];
        (index[root], low[root], next) = (next, next, next + 1);
        stack.push(root);
        while let Some(&mut (p, ref mut i)) = calls.last_mut() {
            if let Some(&q) = adj[p].get(*i) {
                *i += 1;
                if index[q] == NONE {
                    (index[q], low[q], next) = (next, next, next + 1);
                    stack.push(q);
                    calls.push((q, 0));
                } else if comp[q] == NONE {
                    // Visited and not yet in a component: q is on the stack.
                    low[p] = low[p].min(index[q]);
                }
                continue;
            }
            calls.pop();
            if let Some(&(caller, _)) = calls.last() {
                low[caller] = low[caller].min(low[p]);
            }
            if low[p] == index[p] {
                while let Some(q) = stack.pop() {
                    comp[q] = ncomp;
                    if q == p {
                        break;
                    }
                }
                ncomp += 1;
            }
        }
    }
    let mut strata = vec![vec![]; ncomp];
    for (i, r) in v.rules.iter().enumerate() {
        if r.body.iter().any(|l| matches!(l, RLit::Neg(a) if comp[a.pred] == comp[r.head.pred])) {
            let name = &v.preds[r.head.pred].name;
            return fail("unstratified", &r.at, format!("{name} depends negatively on itself"));
        }
        strata[comp[r.head.pred]].push(i);
    }
    // A component's members depend on the same base predicates; components come after those they depend on.
    let mut uncertain = vec![false; n];
    for f in v.facts.iter().filter(|f| f.args.iter().any(|t| matches!(t, T::Unk(_)))) {
        uncertain[f.pred] = true;
    }
    for rules in &strata {
        let any = rules.iter().flat_map(|&r| &v.rules[r].body).any(|l| matches!(l, RLit::Pos(a) | RLit::Neg(a) if uncertain[a.pred]));
        for &r in rules {
            uncertain[v.rules[r].head.pred] |= any;
        }
    }
    v.strata = strata.into_iter().filter(|s| !s.is_empty()).collect();
    v.uncertain = uncertain;
    Ok(())
}

#[cfg(test)]
mod tests {
    use crate::load_str;

    fn code(src: &str) -> &'static str {
        load_str(src).err().map_or("ok", |e| e.code)
    }

    const BASE: &str = "sort person. entity ann : person. entity bob : person. pred p(person). pred q(person, int).\n";

    #[test]
    fn names() {
        assert_eq!(code(&format!("{BASE} p(carl).")), "name");
        assert_eq!(code(&format!("{BASE} r(ann).")), "name");
        assert_eq!(code(&format!("{BASE} pred p(int).")), "name");
        assert_eq!(code(&format!("{BASE} pred p(person).")), "ok");
        assert_eq!(code(&format!("{BASE} entity ann : place.")), "name");
        assert_eq!(code(&format!("{BASE} sort place. entity ann : place.")), "name");
        assert_eq!(code(&format!("{BASE} pred before(time, time, int).")), "name");
        assert_eq!(code(&format!("{BASE} constraint p() :- p(ann).")), "name");
        assert_eq!(code(&format!("{BASE} constraint c() :- p(ann). constraint c() :- p(ann).")), "name");
        assert_eq!(code(&format!("{BASE} before(1, 2, 3) :- p(ann).")), "name");
    }

    #[test]
    fn types() {
        assert_eq!(code(&format!("{BASE} p(3).")), "type");
        assert_eq!(code(&format!("{BASE} q(ann, bob).")), "type");
        assert_eq!(code(&format!("{BASE} p(ann, ann).")), "type");
        assert_eq!(code(&format!("{BASE} pred t(time). r(X) :- q(_, X), t(X). pred r(int).")), "type");
        assert_eq!(code(&format!("{BASE} constraint c(X) :- q(X, N), X < N.")), "type");
        assert_eq!(code(&format!("{BASE} constraint c(X) :- q(X, N), X + 1 < N.")), "type");
        assert_eq!(code(&format!("{BASE} constraint c(X) :- p(X), p(Y), X < Y.")), "ok");
        assert_eq!(code(&format!("{BASE} pred t(time). constraint c(N) :- q(_, N), t(T), N + T < 4.")), "ok");
        assert_eq!(code(&format!("{BASE} p(X) :- p(X). p(ann).")), "type");
        assert_eq!(code(&format!("{BASE} p(X) :- p(X). closed p(_).")), "type");
        assert_eq!(code(&format!("{BASE} unknown ?u : int in [3, 2].")), "type");
        assert_eq!(code(&format!("{BASE} unknown ?u : person in {{ann, ann}}.")), "type");
        assert_eq!(code(&format!("{BASE} constraint c(X, X) :- p(X).")), "type");
        assert_eq!(code(&format!("{BASE} constraint c(X) :- p(X), X != ann, bob > X, ann < bob.")), "ok");
        assert_eq!(code(&format!("{BASE} constraint c(X) :- p(X), X != carl.")), "name");
        assert_eq!(code(&format!("{BASE} constraint c(X) :- p(X), X != 3.")), "type");
        assert_eq!(code(&format!("{BASE} constraint c(N) :- q(_, N), N > ann.")), "type");
        assert_eq!(code(&format!("{BASE} constraint c(N) :- q(_, N), ann + 1 > N.")), "type");
        assert_eq!(code(&format!("{BASE} sort place. entity rome : place. constraint c(X) :- p(X), X != rome.")), "type");
    }

    #[test]
    fn declarations_are_exposed() {
        let v = load_str(&format!("{BASE} pred g(int) guarded. unknown ?u : person in {{bob, ann}} sealed. g(1). g(1).")).unwrap();
        let g = &v.preds[v.pred("g").unwrap()];
        assert!(g.guarded && !v.preds[v.pred("p").unwrap()].guarded);
        let u = &v.unks[v.unk("?u").unwrap()];
        assert!(u.sealed);
        assert_eq!(u.dom, crate::check::Dom::Set(vec![1, 0]));
        assert_eq!(v.stmts.len(), 9);
        assert_eq!(v.stmts[8].stmt.to_string(), "g(1).");
        assert_eq!(v.stmts[8].at.to_string(), "t.lore:2");
        fn shareable<X: Send + Sync>(_: &X) {}
        shareable(&v);
    }

    #[test]
    fn safety() {
        assert_eq!(code(&format!("{BASE} pred r(person). r(X) :- not p(X).")), "unsafe");
        assert_eq!(code(&format!("{BASE} pred r(person). r(X) :- p(X), not q(Y, 1).")), "unsafe");
        assert_eq!(code(&format!("{BASE} constraint c(X) :- p(Y).")), "unsafe");
        assert_eq!(code(&format!("{BASE} constraint c() :- q(_, N), N < M.")), "unsafe");
        assert_eq!(code(&format!("{BASE} constraint c() :- not p(ann), 1 < 2.")), "ok");
        assert_eq!(code(&format!("{BASE} pred r(person). r(X) :- p(X), not q(X, _).")), "ok");
    }

    #[test]
    fn stratification() {
        let neg = "pred a(person). pred b(person). a(X) :- p(X), not b(X). b(X) :- p(X), not a(X).";
        assert_eq!(code(&format!("{BASE} {neg}")), "unstratified");
        let selfneg = "pred a(person). a(X) :- p(X), not a(X).";
        assert_eq!(code(&format!("{BASE} {selfneg}")), "unstratified");
        let pos = "pred a(person). pred b(person). a(X) :- b(X). b(X) :- a(X). b(X) :- p(X), not q(X, 1).";
        assert_eq!(code(&format!("{BASE} {pos}")), "ok");
    }
}
