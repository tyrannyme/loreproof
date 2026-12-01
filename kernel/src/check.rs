//! Static checks (spec 2.5, 2.7) and the resolved, well-formed view they produce. Entity names are read as their
//! representatives (spec 2.6) in one place, `View::ent`, so nothing after it knows that aliases exist.
use crate::syntax::{Atom, Dom as SDom, Kind, Lit, Located, Op, Pos, Stmt, Sum, Term};
use crate::Error;
use std::collections::{HashMap, HashSet};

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

/// A resolved term: rule variable, `_`, constant of the column's type, or symbol (unknown or choice) plus an offset,
/// which is 0 unless the term is an offset term `?u + n` or `?u - n` (spec 2.3).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum T {
    Var(usize),
    Any,
    Const(Val),
    Sym(usize, i64),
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

/// A predicate, constraint or `unreachable` statement. `constraint` is set for both of the latter, which share their
/// form and namespace (spec 2.3), and `unreachable` for the last only. A constraint's columns are the types of its head
/// variables; `guarded` is recorded only.
#[derive(Clone, Debug)]
pub struct Pred {
    pub name: String,
    pub cols: Vec<Ty>,
    pub derived: bool,
    pub constraint: bool,
    pub unreachable: bool,
    pub guarded: bool,
}

/// The domain of an unknown or a choice: an integer range or a set of entity ids, in declaration order.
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
    /// The number of values, saturating at `u64::MAX`.
    pub fn size(&self) -> u64 {
        match self {
            Dom::Range(lo, hi) => u64::try_from(i128::from(*hi) - i128::from(*lo) + 1).unwrap_or(u64::MAX),
            Dom::Set(s) => s.len() as u64,
        }
    }
    /// The values in the order of spec 3.5: integers ascending, entities bytewise by name (that is, by id). Allocates
    /// `size()` values.
    pub fn values(&self) -> Vec<Val> {
        match self {
            Dom::Range(lo, hi) => (*lo..=*hi).collect(),
            Dom::Set(s) => {
                let mut s = s.clone();
                s.sort_unstable();
                s
            }
        }
    }
}

/// A declared unknown or choice: a symbol that stands for a value (spec 2.3). The name keeps its `?`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Symbol {
    pub name: String,
    pub ty: Ty,
    pub dom: Dom,
    pub kind: Kind,
}

/// Dependency bit: on an unknown (spec 3.4).
pub const ON_UNKNOWN: u8 = 1;
/// Dependency bit: on a choice (spec 3.5).
pub const ON_CHOICE: u8 = 2;

impl Symbol {
    /// `ON_CHOICE` for a choice, `ON_UNKNOWN` for an unknown.
    pub fn bit(&self) -> u8 {
        if self.kind == Kind::Choice {
            ON_CHOICE
        } else {
            ON_UNKNOWN
        }
    }
}

/// A well-formed view: the user's statements as parsed, and their resolved form, which includes the built-ins of spec 2.5.
#[derive(Clone, Debug, Default)]
pub struct View {
    /// The user's statements as parsed, in file order, duplicates included; `Display` gives each one's canonical text.
    pub stmts: Vec<Located>,
    /// Sort names; `Ty::Sort` indexes them.
    pub sorts: Vec<String>,
    /// Entities as (name, sort index), sorted bytewise by name; an entity's value is the index of its representative
    /// here (spec 2.6, see `ent`). So comparing two ids compares the representatives' names bytewise, which is what
    /// entity guards do (spec 2.4): `eval` and `proof` rely on this.
    pub ents: Vec<(String, usize)>,
    /// Predicates and constraints; `RAtom::pred` indexes them.
    pub preds: Vec<Pred>,
    /// Unknowns and choices, in first-declaration order; `T::Sym` indexes them.
    pub syms: Vec<Symbol>,
    /// Facts as written (constants, unknowns and choices), without duplicates, in first-occurrence order.
    pub facts: Vec<RAtom>,
    /// Rules and constraints.
    pub rules: Vec<Rule>,
    /// Closures (constants and `_`).
    pub closures: Vec<RAtom>,
    /// Indices into `rules`, grouped by stratum: one per strongly connected component of the dependency graph, in an
    /// order where every predicate is computed before those that depend on it.
    pub strata: Vec<Vec<usize>>,
    /// For each predicate: `ON_UNKNOWN` when some fact containing an unknown belongs to it or to a base predicate it
    /// depends on (spec 3.4), and `ON_CHOICE` likewise for a choice (spec 3.5).
    pub uncertain: Vec<u8>,
    names: HashMap<String, usize>,
    sym_names: HashMap<String, usize>,
    /// For each index into `ents`, that of its representative: the smallest of its class (spec 2.6).
    rep: Vec<usize>,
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
    /// The id of an entity by name: that of its representative (spec 2.6). Every entity name is read through here.
    pub fn ent(&self, n: &str) -> Option<usize> {
        self.index(n).map(|i| self.rep[i])
    }
    /// The index of a name in `ents`, which is not its id when the name is an alias.
    fn index(&self, n: &str) -> Option<usize> {
        self.ents.binary_search_by(|e| e.0.as_str().cmp(n)).ok()
    }
    /// The classes of two or more names that `same` makes (spec 2.6), each with its representative first and then the
    /// other names bytewise, in bytewise order of representative.
    pub fn aliases(&self) -> Vec<Vec<&str>> {
        let mut classes: Vec<Vec<&str>> = vec![vec![]; self.ents.len()];
        self.ents.iter().zip(&self.rep).for_each(|(e, &r)| classes[r].push(&e.0));
        classes.retain(|c| c.len() > 1);
        classes
    }
    /// The index of an unknown or a choice by name (with its `?`).
    pub fn sym(&self, n: &str) -> Option<usize> {
        self.sym_names.get(n).copied()
    }
    /// The choices, as indices into `syms`, bytewise by name: the order of spec 3.5.
    pub fn choices(&self) -> Vec<usize> {
        let mut c: Vec<usize> = (0..self.syms.len()).filter(|&k| self.syms[k].kind == Kind::Choice).collect();
        c.sort_by(|&a, &b| self.syms[a].name.cmp(&self.syms[b].name));
        c
    }
    /// The choice assignment within values by symbol index, as (name, value text), bytewise by name (spec 5.2).
    pub fn assignment(&self, vals: &[Val]) -> Vec<(String, String)> {
        self.choices().into_iter().map(|c| (self.syms[c].name.clone(), self.val(self.syms[c].ty, vals[c]))).collect()
    }
    /// The dependency bits of the symbols among some terms: `ON_UNKNOWN`, `ON_CHOICE`, both or neither.
    pub fn bits<'a>(&self, terms: impl IntoIterator<Item = &'a T>) -> u8 {
        terms.into_iter().fold(0, |b, t| if let T::Sym(k, _) = t { b | self.syms[*k].bit() } else { b })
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
            T::Sym(u, 0) => self.syms[u].name.clone(),
            T::Sym(u, n) => format!("{}{}{}", self.syms[u].name, if n < 0 { '-' } else { '+' }, n.unsigned_abs()),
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
    /// Whether a fact may match a pattern: no column separates them (spec 4.2, `absent` rule 2). A symbol without an
    /// offset counts as one with offset 0.
    pub fn may_match(&self, f: &RAtom, p: &RAtom) -> bool {
        f.pred == p.pred
            && !f.args.iter().zip(&p.args).any(|(&f, &p)| match (f, p) {
                (_, T::Any) => false,
                (T::Const(a), T::Const(b)) => a != b,
                // `?u + n` is `c` only when `?u` is `c - n`, which must then lie in the domain.
                (T::Const(c), T::Sym(u, n)) | (T::Sym(u, n), T::Const(c)) => {
                    i64::try_from(i128::from(c) - i128::from(n)).map_or(true, |v| !self.syms[u].dom.has(v))
                }
                (T::Sym(u, n), T::Sym(w, m)) => u == w && n != m,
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
            Term::Sym(u) | Term::Off(u, _) => {
                let k = self.sym(u).map_or_else(|| fail("name", at, format!("undeclared unknown or choice {u}")), Ok)?;
                if self.syms[k].ty != ty {
                    return fail("type", at, format!("{u} has the wrong type"));
                }
                match t {
                    Term::Off(..) if !ty.numeric() => fail("type", at, format!("offset on the entity-valued {u}")),
                    Term::Off(_, n) => Ok(T::Sym(k, *n)),
                    _ => Ok(T::Sym(k, 0)),
                }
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
                    Term::Sym(u) => match self.sym(u) {
                        Some(k) => Ok((*sign, T::Sym(k, 0), Some(self.syms[k].ty))),
                        None => fail("name", at, format!("undeclared unknown or choice {u}")),
                    },
                    Term::Int(n) => Ok((*sign, T::Const(*n), Some(Ty::Int))),
                    Term::Ent(e) => match self.ent(e) {
                        Some(id) => Ok((*sign, T::Const(id as Val), Some(Ty::Sort(self.ents[id].1)))),
                        None => fail("name", at, format!("undeclared entity {e}")),
                    },
                    Term::Any | Term::Off(..) => unreachable!("the grammar has no _ and no offset term in guards"),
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
                v.add_pred(Pred { name: n.clone(), cols, derived: false, constraint: false, unreachable: false, guarded: *guarded });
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
    v.rep = classes(&v, &stmts)?;
    // Unknowns, choices and constraint names. An unknown and a choice of the same name conflict (spec 2.3).
    let mut udecl: Vec<&Stmt> = vec![];
    for (i, l) in stmts.iter().enumerate() {
        match &l.stmt {
            Stmt::Symbol(u, ty, dom, kind) => {
                // A redeclaration is identical when it is so as written or, names read as representatives, resolved
                // (spec 2.3): `{a, b}` is `{a, c}` when `same b = c`, and `{a}` when `same a = b`.
                let same = |k: usize| udecl[k] == &l.stmt || symbol(&v, u, ty, dom, *kind, &l.at).is_ok_and(|s| s == v.syms[k]);
                match v.sym(u) {
                    Some(k) if same(k) => continue,
                    Some(_) => return fail("name", &l.at, format!("conflicting declaration of {u}")),
                    None => {}
                }
                v.sym_names.insert(u.clone(), v.syms.len());
                v.syms.push(symbol(&v, u, ty, dom, *kind, &l.at)?);
                udecl.push(&l.stmt);
            }
            Stmt::Constraint(n, ..) | Stmt::Unreachable(n, ..) => {
                if user(i, n) || v.pred(n).is_some() {
                    return fail("name", &l.at, format!("constraint or unreachable name {n} is already taken"));
                }
                let unreachable = matches!(l.stmt, Stmt::Unreachable(..));
                v.add_pred(Pred { name: n.clone(), cols: vec![], derived: true, constraint: true, unreachable, guarded: false });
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
            Stmt::Constraint(n, vs, b) | Stmt::Unreachable(n, vs, b) => {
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

/// The declaration of an unknown or a choice, resolved. A name written twice in a domain is a `type` error; two names
/// of one entity are its representative, listed once (spec 2.6).
fn symbol(v: &View, u: &str, ty: &str, dom: &SDom, kind: Kind, at: &Pos) -> Result<Symbol, Error> {
    let ty = v.ty(ty).map_or_else(|| fail("name", at, format!("undeclared sort {ty}")), Ok)?;
    let dom = match dom {
        SDom::Range(lo, hi) if lo > hi => return fail("type", at, format!("empty range for {u}")),
        SDom::Range(lo, hi) => Dom::Range(*lo, *hi),
        SDom::Set(es) => {
            let (mut ids, mut names, mut seen) = (vec![], HashSet::new(), HashSet::new());
            for e in es {
                if !names.insert(e) {
                    return fail("type", at, format!("{e} repeated in the domain of {u}"));
                }
                if let T::Const(id) = v.resolve(&Term::Ent(e.clone()), ty, &mut vec![], at)? {
                    if seen.insert(id) {
                        ids.push(id);
                    }
                }
            }
            Dom::Set(ids)
        }
    };
    Ok(Symbol { name: u.to_string(), ty, dom, kind })
}

/// The classes of `same` (spec 2.6): for each index into `ents`, that of the smallest name of its class. Union-find
/// in which a root always points to a smaller one, so a parent is never larger than its child, and one pass in index
/// order then resolves every entry.
fn classes(v: &View, stmts: &[Located]) -> Result<Vec<usize>, Error> {
    let mut parent: Vec<usize> = (0..v.ents.len()).collect();
    let root = |parent: &mut Vec<usize>, mut i: usize| {
        while parent[i] != i {
            parent[i] = parent[parent[i]];
            i = parent[i];
        }
        i
    };
    for l in stmts {
        let Stmt::Same(a, b) = &l.stmt else { continue };
        let id = |e: &str| v.index(e).map_or_else(|| fail("name", &l.at, format!("undeclared entity {e}")), Ok);
        let (a, b) = (id(a)?, id(b)?);
        if v.ents[a].1 != v.ents[b].1 {
            return fail("type", &l.at, format!("{} and {} are entities of different sorts", v.ents[a].0, v.ents[b].0));
        }
        let (x, y) = (root(&mut parent, a), root(&mut parent, b));
        parent[x.max(y)] = x.min(y);
    }
    for i in 0..parent.len() {
        parent[i] = parent[parent[i]];
    }
    Ok(parent)
}

/// Groups rules into strata, one per strongly connected component of the graph with an edge from each rule's head
/// to each predicate of its body; rejects a negated atom inside its head's component (spec 2.7.7). Also computes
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
    let mut uncertain = vec![0; n];
    for f in &v.facts {
        uncertain[f.pred] |= v.bits(&f.args);
    }
    for rules in &strata {
        let body = rules.iter().flat_map(|&r| &v.rules[r].body);
        let any = body.fold(0, |b, l| if let RLit::Pos(a) | RLit::Neg(a) = l { b | uncertain[a.pred] } else { b });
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
        let u = &v.syms[v.sym("?u").unwrap()];
        assert_eq!(u.kind, crate::Kind::Unknown(Some(crate::Marking::Sealed)));
        assert_eq!(u.dom, crate::check::Dom::Set(vec![1, 0]));
        assert_eq!(v.stmts.len(), 9);
        assert_eq!(v.stmts[8].stmt.to_string(), "g(1).");
        assert_eq!(v.stmts[8].at.to_string(), "t.lore:2");
        fn shareable<X: Send + Sync>(_: &X) {}
        shareable(&v);
    }

    #[test]
    fn choices_share_the_symbol_table() {
        use crate::check::{Dom, ON_CHOICE, ON_UNKNOWN};
        use crate::{Kind, Marking};
        assert_eq!(code(&format!("{BASE} unknown ?c : int in [1, 2]. choice ?c : int in [1, 2].")), "name");
        assert_eq!(code(&format!("{BASE} choice ?c : int in [1, 2]. choice ?c : int in [1, 3].")), "name");
        assert_eq!(code(&format!("{BASE} unknown ?c : int in [1, 2] undecided. unknown ?c : int in [1, 2].")), "name");
        assert_eq!(code(&format!("{BASE} choice ?c : int in [1, 2]. choice ?c : int in [01, 2].")), "ok");
        assert_eq!(code(&format!("{BASE} choice ?c : int in [2, 1].")), "type");
        assert_eq!(code(&format!("{BASE} choice ?c : person in {{ann, bob, ann}}.")), "type");
        assert_eq!(code(&format!("{BASE} choice ?c : person in {{ann, carl}}.")), "name");
        assert_eq!(code(&format!("{BASE} choice ?c : place in {{ann}}.")), "name");
        assert_eq!(code(&format!("{BASE} choice ?c : int in [1, 2]. p(?c).")), "type");
        assert_eq!(code(&format!("{BASE} p(?c).")), "name");
        let src = "unknown ?u : int in [0, 1] unknowable. choice ?b : person in {bob, ann}. choice ?a_ : int in [-1, 1].\n\
                   pred r(person). pred s(int). pred d(person). q(?b, ?u). r(ann). s(?a_). d(X) :- q(X, _).";
        let v = load_str(&format!("{BASE} {src}")).unwrap();
        let names: Vec<&str> = v.choices().into_iter().map(|c| v.syms[c].name.as_str()).collect();
        assert_eq!(names, ["?a_", "?b"]);
        let (u, b, a) = (&v.syms[v.sym("?u").unwrap()], &v.syms[v.sym("?b").unwrap()], &v.syms[v.sym("?a_").unwrap()]);
        assert_eq!((u.kind, b.kind), (Kind::Unknown(Some(Marking::Unknowable)), Kind::Choice));
        assert_eq!((u.bit(), b.bit()), (ON_UNKNOWN, ON_CHOICE));
        // Entity values in bytewise order of name, which is the order of ids; integers ascending.
        assert_eq!((b.dom.values(), b.dom.size()), (vec![0, 1], 2));
        assert_eq!((a.dom.values(), a.dom.size()), (vec![-1, 0, 1], 3));
        assert_eq!(Dom::Range(i64::MIN, i64::MAX).size(), u64::MAX);
        assert_eq!(Dom::Range(i64::MIN + 1, i64::MAX).size(), u64::MAX);
        assert_eq!(Dom::Range(0, i64::MAX).size(), 1 << 63);
        let un = |p: &str| v.uncertain[v.pred(p).unwrap()];
        assert_eq!((un("q"), un("d"), un("r"), un("s")), (ON_UNKNOWN | ON_CHOICE, ON_UNKNOWN | ON_CHOICE, 0, ON_CHOICE));
    }

    #[test]
    fn same_reads_every_name_as_its_representative() {
        let src = "sort s. sort t. entity m : s. entity b : s. entity z : s. entity a : s. entity q : t.\n\
                   same z = m. same m = b. same a = a. pred p(s).";
        let v = load_str(src).unwrap();
        assert_eq!(v.aliases(), [["b", "m", "z"]]);
        assert_eq!((v.ent("z"), v.ent("m"), v.ent("b"), v.ent("a"), v.ent("y")), (Some(1), Some(1), Some(1), Some(0), None));
        assert!(load_str("sort s. entity a : s. same a = a.").unwrap().aliases().is_empty());
        assert_eq!(code(&format!("{src} same z = q.")), "type");
        assert_eq!(code(&format!("{src} same z = y.")), "name");
        assert_eq!(code(&format!("{src} same y = y.")), "name");
        // Declarations are identical in canonical form, names read as representatives (spec 2.3).
        assert_eq!(code(&format!("{src} unknown ?u : s in {{a, z}}. unknown ?u : s in {{a, m}}.")), "ok");
        assert_eq!(code(&format!("{src} unknown ?u : s in {{a, z}}. unknown ?u : s in {{m, a}}.")), "name");
        assert_eq!(code(&format!("{src} unknown ?u : s in {{z, m, b}}. choice ?u : s in {{b}}.")), "name");
        assert_eq!(code(&format!("{src} unknown ?u : s in {{z, m, b}}. unknown ?u : s in {{b}}.")), "ok");
        assert_eq!(code(&format!("{src} unknown ?u : s in {{z, a, z}}.")), "type");
        let v = load_str(&format!("{src} choice ?c : s in {{z, a, m}}. p(z). p(m). closed p(m).")).unwrap();
        assert_eq!(v.syms[0].dom, crate::check::Dom::Set(vec![1, 0]));
        assert_eq!((v.facts.len(), v.atom(&v.facts[0]), v.atom(&v.closures[0])), (1, "p(b)".into(), "p(b)".into()));
    }

    #[test]
    fn offsets_separate_and_overflow() {
        use crate::check::{RAtom, T};
        let v = load_str("unknown ?u : int in [-9223372036854775808, 0]. unknown ?w : int in [0, 5]. pred q(int). q(?u + 1).").unwrap();
        let at = |t: T| RAtom { pred: v.facts[0].pred, args: vec![t] };
        let may = |f: T, p: T| v.may_match(&at(f), &at(p));
        assert_eq!(v.atom(&v.facts[0]), "q(?u+1)");
        assert!(may(T::Sym(0, 1), T::Const(1)) && !may(T::Sym(0, 1), T::Const(2)));
        // `?u + 1 = MIN` needs `?u = MIN - 1`, outside every domain; so does `?u - 1 = MAX` with `?u = MAX + 1`.
        assert!(!may(T::Sym(0, 1), T::Const(i64::MIN)) && !may(T::Sym(0, -1), T::Const(i64::MAX)));
        assert!(may(T::Sym(0, 0), T::Const(i64::MIN)) && may(T::Sym(0, -1), T::Const(i64::MIN + 1)) && may(T::Const(-4), T::Sym(0, 2)));
        assert!(!may(T::Sym(0, 1), T::Sym(0, 2)) && !may(T::Sym(0, 0), T::Sym(0, 2)) && may(T::Sym(0, 3), T::Sym(0, 3)));
        assert!(may(T::Sym(0, 1), T::Sym(1, 900)) && may(T::Sym(0, 1), T::Any));
        assert_eq!(code("sort s. entity a : s. unknown ?e : s in {a}. pred p(s). p(?e + 0)."), "type");
        assert_eq!(code("unknown ?u : int in [0, 1]. pred p(time). p(?u + 1)."), "type");
        assert_eq!(code("unknown ?u : int in [0, 1]. pred p(int). constraint c() :- p(?u - 1), not p(?u + 1)."), "ok");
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
