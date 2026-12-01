//! Lexing and parsing of views, witness files and proof files (spec 2.1, 2.3, 2.4, 3.1, 4.1).
use crate::Error;
use std::fmt::{self, Display, Formatter};

/// Words that may not be used as names (spec 2.1).
const RESERVED: &str = "sort pred entity unknown choice same closed constraint unreachable not in int time guarded sealed \
    undecided unknowable proof fact absent derive with from using violation qed";

fn reserved(w: &str) -> bool {
    RESERVED.split_whitespace().any(|r| r == w)
}

/// A term as written. `Sym` is an unknown or a choice (spec 2.3); its name keeps the leading `?`. `Off` is an offset
/// term `?u + n` or `?u - n` (spec 2.3), with the signed offset; it occurs only as an atom's term or a binding's value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Term {
    Var(String),
    Any,
    Ent(String),
    Int(i64),
    Sym(String),
    Off(String, i64),
}

/// An atom as written.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Atom {
    pub pred: String,
    pub args: Vec<Term>,
}

/// A comparison operator of a guard.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    Lt,
    Le,
    Gt,
    Ge,
    Eq,
    Ne,
}

const OPS: [(&str, Op); 6] = [("<", Op::Lt), ("<=", Op::Le), (">", Op::Gt), (">=", Op::Ge), ("=", Op::Eq), ("!=", Op::Ne)];

impl Op {
    /// The operator as written.
    pub fn text(self) -> &'static str {
        OPS.iter().find(|o| o.1 == self).map_or("", |o| o.0)
    }
    /// Whether `a op b` holds.
    pub fn holds<V: Ord>(self, a: V, b: V) -> bool {
        match self {
            Op::Lt => a < b,
            Op::Le => a <= b,
            Op::Gt => a > b,
            Op::Ge => a >= b,
            Op::Eq => a == b,
            Op::Ne => a != b,
        }
    }
}

/// One side of a guard: `(sign, addend)` pairs; the first sign is always +1.
pub type Sum = Vec<(i64, Term)>;

/// A body literal as written.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Lit {
    Pos(Atom),
    Neg(Atom),
    Guard(Sum, Op, Sum),
}

/// The domain of an unknown or a choice as written.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Dom {
    Range(i64, i64),
    Set(Vec<String>),
}

/// What a `?` name is declared as (spec 2.3): an unknown, with its optional marking, or a choice.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Unknown(Option<Marking>),
    Choice,
}

/// The marking of an unknown (spec 2.3): recorded for the layer above, with no effect in the kernel.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Marking {
    Sealed,
    Undecided,
    Unknowable,
}

const MARKINGS: [(&str, Marking); 3] =
    [("sealed", Marking::Sealed), ("undecided", Marking::Undecided), ("unknowable", Marking::Unknowable)];

impl Marking {
    /// The marking as written.
    pub fn text(self) -> &'static str {
        MARKINGS.iter().find(|m| m.1 == self).map_or("", |m| m.0)
    }
}

/// A view statement as written. Types are `int`, `time` or a sort name.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stmt {
    /// `sort s.`
    Sort(String),
    /// `pred p(T1, ..., Tn)`: name, column types, `guarded`.
    Pred(String, Vec<String>, bool),
    /// `entity e : s.`: name, sort.
    Entity(String, String),
    /// `same e1 = e2.`: two names of one entity (spec 2.6).
    Same(String, String),
    /// `unknown ?u : T in D` with an optional marking, or `choice ?c : T in D`: name with `?`, type, domain, kind.
    Symbol(String, String, Dom, Kind),
    /// `p(a1, ..., an).`
    Fact(Atom),
    /// `head :- body.`
    Rule(Atom, Vec<Lit>),
    /// `constraint c(V1, ..., Vm) :- body.`: name, head variables, body.
    Constraint(String, Vec<String>, Vec<Lit>),
    /// `unreachable u(V1, ..., Vm) :- body.`: name, head variables, body (spec 2.3, 3.5).
    Unreachable(String, Vec<String>, Vec<Lit>),
    /// `closed p(a1, ..., an).`
    Closed(Atom),
}

fn join<X: Display>(xs: &[X], sep: &str) -> String {
    xs.iter().map(X::to_string).collect::<Vec<_>>().join(sep)
}

impl Display for Term {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        match self {
            Term::Var(s) | Term::Ent(s) | Term::Sym(s) => f.write_str(s),
            Term::Any => f.write_str("_"),
            Term::Int(n) => write!(f, "{n}"),
            Term::Off(s, n) => write!(f, "{s}{}{}", if *n < 0 { '-' } else { '+' }, n.unsigned_abs()),
        }
    }
}

/// Canonical form of spec 5.1: `p(a1,...,an)`.
impl Display for Atom {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        write!(f, "{}({})", self.pred, join(&self.args, ","))
    }
}

impl Display for Lit {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        let sum = |s: &Sum| {
            let mut out = String::new();
            for (i, (k, t)) in s.iter().enumerate() {
                out += if i == 0 {
                    ""
                } else if *k > 0 {
                    " + "
                } else {
                    " - "
                };
                out += &t.to_string();
            }
            out
        };
        match self {
            Lit::Pos(a) => write!(f, "{a}"),
            Lit::Neg(a) => write!(f, "not {a}"),
            Lit::Guard(l, op, r) => write!(f, "{} {} {}", sum(l), op.text(), sum(r)),
        }
    }
}

/// Canonical text of a statement: one line, atoms as in spec 5.1, single spaces elsewhere. It parses back to the same statement.
impl Display for Stmt {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        match self {
            Stmt::Sort(s) => write!(f, "sort {s}."),
            Stmt::Pred(p, tys, g) => write!(f, "pred {p}({}){}.", tys.join(","), if *g { " guarded" } else { "" }),
            Stmt::Entity(e, s) => write!(f, "entity {e} : {s}."),
            Stmt::Same(a, b) => write!(f, "same {a} = {b}."),
            Stmt::Symbol(u, ty, dom, kind) => {
                let dom = match dom {
                    Dom::Range(lo, hi) => format!("[{lo},{hi}]"),
                    Dom::Set(es) => format!("{{{}}}", es.join(",")),
                };
                let (word, mark) = match kind {
                    Kind::Choice => ("choice", String::new()),
                    Kind::Unknown(m) => ("unknown", m.map_or(String::new(), |m| format!(" {}", m.text()))),
                };
                write!(f, "{word} {u} : {ty} in {dom}{mark}.")
            }
            Stmt::Fact(a) => write!(f, "{a}."),
            Stmt::Rule(h, b) => write!(f, "{h} :- {}.", join(b, ", ")),
            Stmt::Constraint(c, vs, b) => write!(f, "constraint {c}({}) :- {}.", vs.join(","), join(b, ", ")),
            Stmt::Unreachable(u, vs, b) => write!(f, "unreachable {u}({}) :- {}.", vs.join(","), join(b, ", ")),
            Stmt::Closed(a) => write!(f, "closed {a}."),
        }
    }
}

/// A source position; displays as `file:line`.
#[derive(Clone, Debug)]
pub struct Pos {
    pub file: std::sync::Arc<str>,
    pub line: usize,
}

impl Display for Pos {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        write!(f, "{}:{}", self.file, self.line)
    }
}

/// A statement with its position.
#[derive(Clone, Debug)]
pub struct Located {
    pub stmt: Stmt,
    pub at: Pos,
}

/// One proof step (spec 4.1).
#[derive(Clone, Debug)]
pub enum Step {
    Fact(Atom),
    Absent(Atom),
    Derive { violation: bool, atom: Atom, with: Vec<(String, Term)>, from: Vec<usize>, using: Vec<Atom> },
}

/// A proof certificate: name, goal (`violation` flag and atom) and steps.
#[derive(Clone, Debug)]
pub struct Proof {
    pub name: String,
    pub violation: bool,
    pub goal: Atom,
    pub steps: Vec<Step>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum K {
    Ident,
    Var,
    Any,
    Nat,
    Unk,
    Punct,
    Bad,
    End,
}

#[derive(Clone, Copy)]
struct Tok<'a> {
    k: K,
    s: &'a str,
    line: usize,
}

/// Parser over a token stream that is lexed on demand; `cur` is the current token.
#[derive(Clone, Copy)]
struct P<'a> {
    src: &'a [u8],
    pos: usize,
    line: usize,
    cur: Tok<'a>,
    file: &'a str,
}

type R<X> = Result<X, Error>;

impl<'a> P<'a> {
    fn new(file: &'a str, src: &'a [u8]) -> P<'a> {
        let mut p = P { src, pos: 0, line: 1, cur: Tok { k: K::End, s: "", line: 1 }, file };
        p.bump();
        p
    }
    /// Lexes the next token (spec 2.1). Whitespace is exactly space, tab, line feed, and a carriage return directly
    /// followed by a line feed; a comment runs to the next line feed and may hold any byte but a bare carriage return.
    /// Any other byte that starts no token (a bare carriage return, inside a comment or not, a control character, a
    /// non-ASCII byte, `;`) becomes a `Bad` token, which no rule accepts, so it is a `parse` error exactly where the
    /// parser reaches it.
    fn bump(&mut self) {
        let b = self.src;
        while let Some(&c) = b.get(self.pos) {
            match c {
                b' ' | b'\t' => self.pos += 1,
                b'\r' if b.get(self.pos + 1) == Some(&b'\n') => self.pos += 1,
                b'\n' => {
                    self.line += 1;
                    self.pos += 1;
                }
                // The comment stops before any carriage return, so a bare one in it is lexed as `Bad` next.
                b'%' => self.pos += b[self.pos..].iter().take_while(|&&c| c != b'\n' && c != b'\r').count(),
                _ => break,
            }
        }
        let word = |mut j: usize, upper: bool| {
            while j < b.len()
                && (b[j].is_ascii_lowercase() || b[j].is_ascii_digit() || b[j] == b'_' || (upper && b[j].is_ascii_uppercase()))
            {
                j += 1;
            }
            j
        };
        let i = self.pos;
        let Some(&c) = b.get(i) else {
            self.cur = Tok { k: K::End, s: "end of file", line: self.line };
            return;
        };
        let (k, j) = match c {
            b'a'..=b'z' => (K::Ident, word(i + 1, false)),
            b'A'..=b'Z' => (K::Var, word(i + 1, true)),
            b'_' => (K::Any, i + 1),
            b'0'..=b'9' => (K::Nat, i + b[i..].iter().take_while(|b| b.is_ascii_digit()).count()),
            b'?' if b.get(i + 1).is_some_and(|b| b.is_ascii_lowercase()) => (K::Unk, word(i + 2, false)),
            _ if matches!(b.get(i..i + 2), Some(b":-" | b"!=" | b"<=" | b">=")) => (K::Punct, i + 2),
            _ if b"()[]{},.:+-=<>".contains(&c) => (K::Punct, i + 1),
            _ => (K::Bad, i + 1),
        };
        // Every token but `Bad` is printable ASCII; a `Bad` byte that is not shows as `?`, keeping messages one line.
        let s = if c.is_ascii_graphic() { std::str::from_utf8(&b[i..j]).unwrap_or("?") } else { "?" };
        self.cur = Tok { k, s, line: self.line };
        self.pos = j;
    }
    fn err(&self, code: &'static str, what: &str) -> Error {
        Error::at(code, self.file, self.cur.line, format!("{} at '{}'", what, self.cur.s))
    }
    fn is(&self, s: &str) -> bool {
        matches!(self.cur.k, K::Ident | K::Punct) && self.cur.s == s
    }
    fn eat(&mut self, s: &str) -> bool {
        let yes = self.is(s);
        if yes {
            self.bump();
        }
        yes
    }
    fn expect(&mut self, s: &str) -> R<()> {
        if self.eat(s) {
            Ok(())
        } else {
            Err(self.err("parse", &format!("expected '{s}'")))
        }
    }
    fn take(&mut self, k: K, what: &str) -> R<String> {
        if self.cur.k != k {
            return Err(self.err("parse", &format!("expected {what}")));
        }
        let s = self.cur.s.to_string();
        self.bump();
        Ok(s)
    }
    /// A name; a reserved word in its place is a `parse` error (spec 2.1).
    fn name(&mut self) -> R<String> {
        if self.cur.k == K::Ident && reserved(self.cur.s) {
            return Err(self.err("parse", "reserved word used as a name"));
        }
        self.take(K::Ident, "a name")
    }
    fn sym(&mut self) -> R<String> {
        if self.cur.k == K::Unk && reserved(&self.cur.s[1..]) {
            return Err(self.err("parse", "reserved word used as an unknown or choice name"));
        }
        self.take(K::Unk, "an unknown or a choice")
    }
    /// An integer literal with an optional leading `-`.
    fn int(&mut self) -> R<i64> {
        let neg = self.eat("-");
        let mut v: i128 = 0;
        if self.cur.k == K::Nat {
            for b in self.cur.s.bytes() {
                v = (v * 10 + i128::from(b - b'0')).min(1 << 64);
            }
        }
        match i64::try_from(if neg { -v } else { v }) {
            Ok(n) if self.cur.k == K::Nat => {
                self.bump();
                Ok(n)
            }
            Ok(_) => Err(self.err("parse", "expected an integer")),
            Err(_) => Err(self.err("overflow", "integer literal out of range")),
        }
    }
    fn term(&mut self) -> R<Term> {
        Ok(match self.cur.k {
            K::Var => Term::Var(self.take(K::Var, "")?),
            K::Any => {
                self.bump();
                Term::Any
            }
            K::Ident => Term::Ent(self.name()?),
            K::Unk => Term::Sym(self.sym()?),
            _ => Term::Int(self.int()?),
        })
    }
    fn list<X>(&mut self, mut f: impl FnMut(&mut Self) -> R<X>) -> R<Vec<X>> {
        let mut v = vec![f(self)?];
        while self.eat(",") {
            v.push(f(self)?);
        }
        Ok(v)
    }
    /// `(x, ..., x)` with zero or more items.
    fn parens<X>(&mut self, f: impl FnMut(&mut Self) -> R<X>) -> R<Vec<X>> {
        self.expect("(")?;
        if self.eat(")") {
            return Ok(vec![]);
        }
        let v = self.list(f)?;
        self.expect(")")?;
        Ok(v)
    }
    /// An atom's term or a binding's value: a term, or an offset term `?u + n` or `?u - n` (spec 2.3).
    fn arg(&mut self) -> R<Term> {
        let t = self.term()?;
        let Some(sign) = [("+", 1), ("-", -1)].into_iter().find_map(|(s, k)| self.eat(s).then_some(k)) else { return Ok(t) };
        match t {
            Term::Sym(_) if self.cur.k != K::Nat => Err(self.err("parse", "expected a natural number")),
            // At a `nat`, `int` reads no sign; a `nat` beyond `i64::MAX` is an out-of-range literal (spec 2.1).
            Term::Sym(u) => Ok(Term::Off(u, sign * self.int()?)),
            _ => Err(self.err("parse", "only an unknown or a choice takes an offset")),
        }
    }
    fn atom(&mut self) -> R<Atom> {
        Ok(Atom { pred: self.name()?, args: self.parens(|p| p.arg())? })
    }
    fn addend(&mut self, first: bool) -> R<Term> {
        match self.cur.k {
            K::Var | K::Unk | K::Nat | K::Ident => self.term(),
            K::Punct if first && self.is("-") => self.term(),
            _ => Err(self.err("parse", "expected a variable, integer, entity or unknown in guard")),
        }
    }
    fn sum(&mut self) -> R<Sum> {
        let mut s = vec![(1, self.addend(true)?)];
        loop {
            let sign = if self.eat("+") {
                1
            } else if self.eat("-") {
                -1
            } else {
                return Ok(s);
            };
            s.push((sign, self.addend(false)?));
        }
    }
    fn lit(&mut self) -> R<Lit> {
        if self.eat("not") {
            return Ok(Lit::Neg(self.atom()?));
        }
        // A name followed by `(` starts an atom; any other name is an entity addend of a guard.
        let mut next = *self;
        next.bump();
        if self.cur.k == K::Ident && next.is("(") {
            return Ok(Lit::Pos(self.atom()?));
        }
        let l = self.sum()?;
        let op = OPS.iter().find(|o| self.is(o.0)).ok_or_else(|| self.err("parse", "expected a comparison"))?.1;
        self.bump();
        Ok(Lit::Guard(l, op, self.sum()?))
    }
    fn ty(&mut self) -> R<String> {
        if self.is("int") || self.is("time") {
            return self.take(K::Ident, "");
        }
        self.name()
    }
    fn stmt(&mut self) -> R<Stmt> {
        let s = if self.eat("sort") {
            Stmt::Sort(self.name()?)
        } else if self.eat("pred") {
            let n = self.name()?;
            let tys = self.parens(|p| p.ty())?;
            Stmt::Pred(n, tys, self.eat("guarded"))
        } else if self.eat("entity") {
            let n = self.name()?;
            self.expect(":")?;
            Stmt::Entity(n, self.name()?)
        } else if self.eat("same") {
            let a = self.name()?;
            self.expect("=")?;
            Stmt::Same(a, self.name()?)
        } else if self.is("unknown") || self.is("choice") {
            let choice = self.is("choice");
            self.bump();
            let u = self.sym()?;
            self.expect(":")?;
            let ty = self.ty()?;
            self.expect("in")?;
            let dom = if ty == "int" || ty == "time" {
                self.expect("[")?;
                let lo = self.int()?;
                self.expect(",")?;
                let hi = self.int()?;
                self.expect("]")?;
                Dom::Range(lo, hi)
            } else {
                self.expect("{")?;
                let v = self.list(|p| p.name())?;
                self.expect("}")?;
                Dom::Set(v)
            };
            // A choice has no marking; an unknown at most one (spec 2.3). Anything else fails at the `.` expected next.
            let marking = if choice { None } else { MARKINGS.iter().find(|m| self.is(m.0)).map(|m| m.1) };
            if marking.is_some() {
                self.bump();
            }
            Stmt::Symbol(u, ty, dom, if choice { Kind::Choice } else { Kind::Unknown(marking) })
        } else if self.eat("closed") {
            Stmt::Closed(self.atom()?)
        } else if self.is("constraint") || self.is("unreachable") {
            let constraint = self.is("constraint");
            self.bump();
            let n = self.name()?;
            let vars = self.parens(|p| p.take(K::Var, "a variable"))?;
            self.expect(":-")?;
            let body = self.list(|p| p.lit())?;
            if constraint {
                Stmt::Constraint(n, vars, body)
            } else {
                Stmt::Unreachable(n, vars, body)
            }
        } else {
            let a = self.atom()?;
            if self.eat(":-") {
                Stmt::Rule(a, self.list(|p| p.lit())?)
            } else {
                Stmt::Fact(a)
            }
        };
        self.expect(".")?;
        Ok(s)
    }
}

fn terms_ok(a: &Atom, var: bool, any: bool, unk: bool) -> bool {
    a.args.iter().all(|t| match t {
        Term::Var(_) => var,
        Term::Any => any,
        Term::Sym(_) | Term::Off(..) => unk,
        Term::Ent(_) | Term::Int(_) => true,
    })
}

/// Context restrictions that the grammar of 2.3 and 2.4 places on terms.
fn shape(s: &Stmt) -> Option<&'static str> {
    let body_ok = |b: &[Lit], unk: bool| {
        b.iter().all(|l| match l {
            Lit::Pos(a) | Lit::Neg(a) => terms_ok(a, true, true, unk),
            Lit::Guard(x, _, y) => unk || x.iter().chain(y).all(|(_, t)| !matches!(t, Term::Sym(_))),
        })
    };
    match s {
        Stmt::Fact(a) if !terms_ok(a, false, false, true) => Some("a fact holds only entities, integers, unknowns and choices"),
        Stmt::Closed(a) if !terms_ok(a, false, true, false) => Some("a closure holds only entities, integers and _"),
        Stmt::Rule(h, b) if !terms_ok(h, true, false, false) || !body_ok(b, false) => {
            Some("rules may not contain unknowns or choices, and rule heads may not contain _")
        }
        Stmt::Constraint(_, _, b) | Stmt::Unreachable(_, _, b) if !body_ok(b, true) => Some("bad term in constraint body"),
        _ => None,
    }
}

/// Parses one `.lore` file into located statements.
pub fn parse_view(file: &str, src: &[u8]) -> Result<Vec<Located>, Error> {
    let mut p = P::new(file, src);
    let (name, mut out): (std::sync::Arc<str>, _) = (file.into(), vec![]);
    while p.cur.k != K::End {
        let at = Pos { file: name.clone(), line: p.cur.line };
        let stmt = p.stmt()?;
        if let Some(why) = shape(&stmt) {
            return Err(Error::at("parse", file, at.line, why.into()));
        }
        out.push(Located { stmt, at });
    }
    Ok(out)
}

/// Parses a witness file, or a choices file of the same form, into `(name, value, line)` entries (spec 3.1, 3.5).
pub fn parse_witness(file: &str, src: &[u8]) -> Result<Vec<(String, Term, usize)>, Error> {
    let mut p = P::new(file, src);
    let mut out = vec![];
    while p.cur.k != K::End {
        let at = p.cur.line;
        let u = p.sym()?;
        p.expect("=")?;
        let v = if p.cur.k == K::Ident { Term::Ent(p.name()?) } else { Term::Int(p.int()?) };
        p.expect(".")?;
        out.push((u, v, at));
    }
    Ok(out)
}

impl P<'_> {
    fn step(&mut self) -> R<Step> {
        if self.eat("fact") {
            return Ok(Step::Fact(self.atom()?));
        }
        if self.eat("absent") {
            return Ok(Step::Absent(self.atom()?));
        }
        self.expect("derive")?;
        let violation = self.eat("violation");
        let atom = self.atom()?;
        let mut with = vec![];
        if self.eat("with") {
            with = self.list(|p| {
                let v = p.take(K::Var, "a variable")?;
                p.expect("=")?;
                Ok((v, p.arg()?))
            })?;
        }
        let mut from = vec![];
        if self.eat("from") {
            // A number too large for `usize` refers to a missing step, which makes the step invalid, not the file.
            from = self.list(|p| Ok(p.take(K::Nat, "a step number")?.parse::<usize>().unwrap_or(usize::MAX)))?;
        }
        let using = if self.eat("using") { self.list(|p| p.atom())? } else { vec![] };
        Ok(Step::Derive { violation, atom, with, from, using })
    }
    fn proof(&mut self) -> R<Proof> {
        self.expect("proof")?;
        let name = self.name()?;
        self.expect(":")?;
        let violation = self.eat("violation");
        let goal = self.atom()?;
        self.expect(".")?;
        let mut steps = vec![];
        while !self.is("qed") {
            if self.cur.s != (steps.len() + 1).to_string() {
                return Err(self.err("parse", &format!("expected step number {}", steps.len() + 1)));
            }
            self.bump();
            self.expect(":")?;
            steps.push(self.step()?);
            self.expect(".")?;
        }
        if steps.is_empty() {
            return Err(self.err("parse", "a proof needs at least one step"));
        }
        self.expect("qed")?;
        self.expect(".")?;
        Ok(Proof { name, violation, goal, steps })
    }
}

/// Parses a proof file (spec 4.1). Term kinds, types and bindings are left to verification, which makes such steps invalid.
pub fn parse_proofs(file: &str, src: &[u8]) -> Result<Vec<Proof>, Error> {
    let mut p = P::new(file, src);
    let (mut out, mut names): (Vec<Proof>, std::collections::HashSet<String>) = Default::default();
    while p.cur.k != K::End {
        let at = p.cur.line;
        let pr = p.proof()?;
        if !names.insert(pr.name.clone()) {
            return Err(Error::at("parse", file, at, format!("duplicate proof name {}", pr.name)));
        }
        out.push(pr);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn code(src: &str) -> &'static str {
        parse_view("t", src.as_bytes()).err().map_or("ok", |e| e.code)
    }

    #[test]
    fn integer_literal_range() {
        assert_eq!(code("p(9223372036854775807)."), "ok");
        assert_eq!(code("p(9223372036854775808)."), "overflow");
        assert_eq!(code("p(-9223372036854775808)."), "ok");
        assert_eq!(code("p(-9223372036854775809)."), "overflow");
        assert_eq!(code("p(99999999999999999999999999)."), "overflow");
        assert_eq!(code("c(X) :- p(X), X - 9223372036854775808 > 0."), "overflow");
    }

    #[test]
    fn grammar_contexts() {
        assert_eq!(code("p(X)."), "parse");
        assert_eq!(code("p(_) :- q(a)."), "parse");
        assert_eq!(code("p(X) :- q(X, ?u)."), "parse");
        assert_eq!(code("p(X) :- q(X), X < ?u."), "parse");
        assert_eq!(code("constraint c(X) :- q(X, ?u), X < ?u."), "ok");
        assert_eq!(code("constraint c(X, X) :- q(X)."), "ok");
        assert_eq!(code("constraint c(X) :- q(X), X != alda, a0 < X, alda = alda."), "ok");
        assert_eq!(code("constraint c(X) :- q(X), alda."), "parse");
        assert_eq!(code("constraint c(X) :- q(X), X = _."), "parse");
        assert_eq!(code("unknown ?u : s in {}."), "parse");
        assert_eq!(code("closed p(?u)."), "parse");
        assert_eq!(code("c(X) :- p(X), X < -3, -3 < X, X - 3 > 0."), "ok");
        assert_eq!(code("c(X) :- p(X), X - -3 > 0."), "parse");
        assert_eq!(code("sort not."), "parse");
        assert_eq!(code("unknown ?in : int in [1, 2]."), "parse");
        assert_eq!(code("pred p(sort)."), "parse");
        assert_eq!(code("p(a). % comment \u{e9} \x0c \x00"), "ok");
        assert_eq!(code("p(a\u{e9})."), "parse");
        assert_eq!(code("p(a)\x0c."), "parse");
        assert_eq!(code("p(a)\x0b."), "parse");
        assert_eq!(code("p(a)\t\r\n."), "ok");
        assert_eq!(code("p(a).\r\n% c\r\np(b).\r\n"), "ok");
        assert_eq!(code("p(a).\r\r\n"), "parse");
        assert_eq!(code("p(a).\rp(b)."), "parse");
        assert_eq!(code("p(a)\r."), "parse");
        assert_eq!(code("p(a).\r"), "parse");
        assert_eq!(code("p(a). % c\r"), "parse");
        assert_eq!(code("p(a). % c\rp(b).\n"), "parse");
        assert_eq!(code("p(a). % c\r\r\n"), "parse");
        assert_eq!(code("% \r\np(a)."), "ok");
        assert_eq!(code("p(a) # x."), "parse");
    }

    #[test]
    fn choices_and_markings() {
        let kind = |src: &str| match &parse_view("t", src.as_bytes()).unwrap()[0].stmt {
            Stmt::Symbol(_, _, _, k) => *k,
            s => panic!("{s}"),
        };
        assert_eq!(kind("choice ?c : int in [1, 2]."), Kind::Choice);
        assert_eq!(kind("unknown ?c : int in [1, 2]."), Kind::Unknown(None));
        for m in [Marking::Sealed, Marking::Undecided, Marking::Unknowable] {
            assert_eq!(kind(&format!("unknown ?c : s in {{a}} {}.", m.text())), Kind::Unknown(Some(m)));
            assert_eq!(code(&format!("choice ?c : int in [1, 2] {}.", m.text())), "parse");
            assert_eq!(code(&format!("unknown ?c : int in [1, 2] {} sealed.", m.text())), "parse");
        }
        for w in ["choice", "undecided", "unknowable", "sealed", "same"] {
            assert_eq!(code(&format!("sort {w}.")), "parse", "{w}");
            assert_eq!(code(&format!("choice ?{w} : int in [1, 2].")), "parse", "{w}");
            assert_eq!(code(&format!("p({w}).")), "parse", "{w}");
        }
        assert_eq!(code("choice ?c : int in [-3, -1]. choice ?d : time in [0, 9]. choice ?e : s in {a, b}."), "ok");
        assert_eq!(code("choice ?c : s in {}."), "parse");
        assert_eq!(code("choice ?c : int in {a}."), "parse");
        assert_eq!(code("choice ?c : int in [1, 99999999999999999999]."), "overflow");
        assert_eq!(code("choice c : int in [1, 2]."), "parse");
        assert_eq!(code("p(X) :- q(X, ?c)."), "parse");
        assert_eq!(code("closed p(?c)."), "parse");
        assert_eq!(code("constraint c(X) :- q(X, ?c), X < ?c, not r(?c)."), "ok");
    }

    #[test]
    fn proof_numbering() {
        let ok = "proof a: p(x).\n 1: fact p(x).\nqed.";
        assert!(parse_proofs("t", ok.as_bytes()).is_ok());
        let bad = "proof a: p(x).\n 2: fact p(x).\nqed.";
        assert_eq!(parse_proofs("t", bad.as_bytes()).unwrap_err().code, "parse");
        // A repeated binding, a variable in an atom and a reference past the end parse; verification rejects them.
        let late = "proof a: p(x).\n 1: derive p(X) with X = a, X = b from 99999999999999999999999.\nqed.";
        assert!(parse_proofs("t", late.as_bytes()).is_ok());
        for bad in ["with from 1", "from using before(1,2,3)", "with X = a using", "from 1, using before(1,2,3)", "from x"] {
            let src = format!("proof a: p(x).\n 1: derive p(x) {bad}.\nqed.");
            assert_eq!(parse_proofs("t", src.as_bytes()).unwrap_err().code, "parse", "{bad}");
        }
        assert_eq!(parse_proofs("t", b"proof a: p(x).\nqed.").unwrap_err().code, "parse");
        assert!(parse_proofs("t", b"proof a: p(x).\r\n 1: fact p(x). % c\r\nqed.\r\n").is_ok());
        assert_eq!(parse_proofs("t", b"proof a: p(x).\n 1: fact p(x). % c\rqed.\n").unwrap_err().code, "parse");
        assert_eq!(parse_proofs("t", b"proof a: p(x).\n 1: fact p(x).\rqed.").unwrap_err().code, "parse");
    }

    #[test]
    fn canonical_text_parses_back() {
        let src = "sort s . pred p ( s , int ) guarded . entity a : s . unknown ?u : int in [ -3 , 4 ] sealed .\n\
                   unknown ?e : s in { a } . p ( a , -1 ) . closed p ( _ , 3 ) . pred q ( s ) .\n\
                   q ( X ) :- p ( X , N ) , not p ( X , 0 ) , -2 + N - 1 < 3 , X != a .\n\
                   constraint c ( X , N ) :- p ( X , N ) , N >= ?u , ?e = X . pred z ( ) . z ( ) .\n\
                   choice ?c : time in [ 01 , 2 ] . choice ?d : s in { a } . unknown ?v : int in [ 0 , 0 ] undecided .\n\
                   unknown ?w : s in { a } unknowable . p ( ?d , ?c ) . unreachable u ( X ) :- p ( X , ?c ) , ?c > 1 .\n\
                   same a = a . p ( a , ?u + 05 ) . p ( a , ?u - 3 ) . p ( a , ?u - 0 ) . constraint c2 ( ) :- p ( a , ?u - 1 ) .";
        let want = [
            "sort s.",
            "pred p(s,int) guarded.",
            "entity a : s.",
            "unknown ?u : int in [-3,4] sealed.",
            "unknown ?e : s in {a}.",
            "p(a,-1).",
            "closed p(_,3).",
            "pred q(s).",
            "q(X) :- p(X,N), not p(X,0), -2 + N - 1 < 3, X != a.",
            "constraint c(X,N) :- p(X,N), N >= ?u, ?e = X.",
            "pred z().",
            "z().",
            "choice ?c : time in [1,2].",
            "choice ?d : s in {a}.",
            "unknown ?v : int in [0,0] undecided.",
            "unknown ?w : s in {a} unknowable.",
            "p(?d,?c).",
            "unreachable u(X) :- p(X,?c), ?c > 1.",
            "same a = a.",
            "p(a,?u+5).",
            "p(a,?u-3).",
            "p(a,?u+0).",
            "constraint c2() :- p(a,?u-1).",
        ];
        let stmts = parse_view("t", src.as_bytes()).unwrap();
        let text: Vec<String> = stmts.iter().map(|l| l.stmt.to_string()).collect();
        assert_eq!(text, want);
        let again = parse_view("t", text.join("\n").as_bytes()).unwrap();
        assert!(stmts.iter().zip(&again).all(|(a, b)| a.stmt == b.stmt));
    }

    #[test]
    fn same_and_offset_terms() {
        assert_eq!(code("same a = b."), "ok");
        assert_eq!(code("same a = b = c."), "parse");
        assert_eq!(code("same a = ?u."), "parse");
        assert_eq!(code("p(?u + 1). p(?u+1). p(?u - 9223372036854775807). p(a, ?u - 0)."), "ok");
        assert_eq!(code("p(?u + 9223372036854775808)."), "overflow");
        assert_eq!(code("p(?u - 9223372036854775808)."), "overflow");
        for bad in ["p(?u + -1).", "p(?u +).", "p(?u + ?v).", "p(?u + X).", "p(1 + 2).", "p(a - 1).", "p(?u + 1 + 1).", "p(_ + 1)."] {
            assert_eq!(code(bad), "parse", "{bad}");
        }
        // Not in rules, closures, rule heads or domains; in a guard `?u + 1` is a sum, as before.
        for bad in ["p(X) :- q(X, ?u + 1).", "closed p(?u + 1).", "unknown ?v : int in [?u + 1, 2]."] {
            assert_eq!(code(bad), "parse", "{bad}");
        }
        assert_eq!(code("constraint c(X) :- q(X, ?u + 1), not q(X, ?u - 2), X < ?u + 1."), "ok");
        let off = |src: &str| match &parse_view("t", src.as_bytes()).unwrap()[0].stmt {
            Stmt::Fact(a) => a.args[0].clone(),
            s => panic!("{s}"),
        };
        assert_eq!(off("p(?u - 7)."), Term::Off("?u".into(), -7));
        assert_eq!(off("p(?u + 0)."), Term::Off("?u".into(), 0));
        assert_eq!(off("p(?u)."), Term::Sym("?u".into()));
        let pf = "proof a: p(?u+1).\n 1: derive p(?u + 1) with X = ?u - 2 from 1 using before(?u+1, ?v - 2, 0).\nqed.";
        let Step::Derive { with, using, .. } = &parse_proofs("t", pf.as_bytes()).unwrap()[0].steps[0] else { panic!() };
        assert_eq!((with[0].1.to_string(), using[0].to_string()), ("?u-2".into(), "before(?u+1,?v-2,0)".into()));
    }

    #[test]
    fn witness_codes() {
        let code = |w: &str| parse_witness("w", w.as_bytes()).err().map_or("ok", |e| e.code);
        assert_eq!(code("?t = -5. ?who = bob."), "ok");
        assert_eq!(code("?t = 5 ?who = bob."), "parse");
        assert_eq!(code("?in = 5."), "parse");
        assert_eq!(code("?t = 99999999999999999999."), "overflow");
        assert_eq!(code("?t = -5.\r\n?who = bob.\r\n"), "ok");
        assert_eq!(code("?t = -5. % x\r?who = bob."), "parse");
        assert_eq!(code("?t = -5.\r"), "parse");
    }
}
