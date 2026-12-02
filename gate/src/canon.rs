//! The canon: every statement with the entry that owns it, continuities, exclusions, retractions, claim sets,
//! expectations and proofs (system spec 2, 3, 4), and the kernel input files of a continuity's view.
use crate::contrib::{Attr, ClaimLine, Contribution, Expect, Section, Src, Standing};
use crate::text::Text;
use loreproof_kernel::syntax::{self, Atom, Lit, Located, Pos, Stmt, Term};
use loreproof_kernel::View;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::{Arc, OnceLock};

/// The system prelude (spec 4.2), in canonical form: claim sets, when they are held, continuities, and which
/// continuities a merged continuity merges.
pub const PRELUDE: [&str; 8] = [
    "sort claimset.",
    "pred claimset(claimset).",
    "pred claim_from(claimset,time).",
    "pred claim_until(claimset,time).",
    "constraint claim_until_before_from(S,F,U) :- claim_from(S,F), claim_until(S,U), F > U.",
    "sort continuity.",
    "pred in_continuity(continuity).",
    "pred merges(continuity,continuity).",
];

/// Predicates whose facts belong to the system: each view states its own (spec 4.2).
pub const SYSTEM_FACTS: [&str; 2] = ["in_continuity", "merges"];

/// Messages of the prelude's constraints.
pub const PRELUDE_MESSAGES: [(&str, &str); 1] =
    [("claim_until_before_from", "claim set {S} is said to be held from {F} until {U}: it would cease to be held before it began")];

/// A contribution's status (spec 2).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize, PartialOrd, Ord)]
#[serde(rename_all = "lowercase")]
pub enum Status {
    Active,
    Stale,
    Quarantined,
    Superseded,
    /// Every piece of its content is in a retired continuity (spec 4.3).
    Retired,
}

impl Status {
    pub fn word(self) -> &'static str {
        match self {
            Status::Active => "active",
            Status::Stale => "stale",
            Status::Quarantined => "quarantined",
            Status::Superseded => "superseded",
            Status::Retired => "retired",
        }
    }
    /// Whether the contribution's statements are in views (spec 4.1).
    pub fn in_view(self) -> bool {
        matches!(self, Status::Active | Status::Stale)
    }
}

#[derive(Clone, Debug)]
pub struct CStmt {
    pub owner: u32,
    pub cont: String,
    pub src: Src,
    pub retracted: Option<u32>,
    /// The entry whose proposal this statement was adopted from (spec 9).
    pub adopted_from: Option<u32>,
    /// For a fact carried into a merged continuity, the strand it was carried from (spec 4.4).
    pub carried: Option<String>,
}

/// A proposed statement (spec 9): on record, never in a view.
#[derive(Clone, Debug)]
pub struct Proposal {
    pub owner: u32,
    pub cont: String,
    pub src: Src,
    /// The entry that adopted it.
    pub adopted: Option<u32>,
    /// A proposed removal (`@proposed-retract`): adopting it retracts the statement.
    pub retract: bool,
}

/// A telling rule (spec 11.1).
#[derive(Clone, Debug)]
pub struct Telling {
    pub owner: u32,
    pub name: String,
    pub text: String,
    pub forbid: Vec<String>,
    pub line: usize,
}

/// A reviewer's recorded verdict on one telling rule for one artifact (spec 11.2, `attested`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TellingVerdict {
    pub entry: u32,
    pub artifact: String,
    pub rule: String,
    /// `upheld`, `broken` or `not applicable`.
    pub verdict: String,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub quote: String,
    pub reviewer: String,
}

#[derive(Clone, Debug)]
pub struct Excl {
    pub owner: u32,
    pub cont: String,
    pub src: Src,
}

#[derive(Clone, Debug)]
pub struct ClaimSet {
    pub owner: u32,
    pub name: String,
    pub cont: String,
    pub standing: Standing,
    pub entities: Vec<(String, String, usize)>,
    pub lines: Vec<ClaimLine>,
}

#[derive(Clone, Debug)]
pub struct Exp {
    pub owner: u32,
    pub cont: String,
    pub index: usize,
    pub item: Expect,
}

impl Exp {
    /// The constraint name the expectation compiles to (spec 4.1).
    pub fn name(&self) -> String {
        format!("expect_{}_{}", self.owner, self.index)
    }
    /// The compiled constraint.
    pub fn statement(&self) -> Stmt {
        let a = self.item.atom.clone();
        Stmt::Constraint(self.name(), vec![], vec![if self.item.neg { Lit::Pos(a) } else { Lit::Neg(a) }])
    }
}

/// A stored proof file of a contribution, for one continuity.
#[derive(Clone, Debug)]
pub struct ProofFile {
    pub owner: u32,
    pub cont: String,
    pub text: String,
    pub goals: Vec<(String, String)>,
}

#[derive(Clone, Debug)]
pub struct Entry {
    pub n: u32,
    pub contrib: Contribution,
    pub author: String,
    pub status: Status,
    /// When its content was decided: its `date:`, else the date it was accepted; empty when not recorded (spec 12).
    pub date: String,
    /// The pending record it was approved from, if any (`store::Store::lock` reconciles with it).
    pub pending: String,
}

#[derive(Clone, Debug)]
pub struct Cont {
    pub name: String,
    pub parent: Option<String>,
    pub owner: u32,
    /// The entry that retired it (spec 4.3).
    pub retired: Option<u32>,
    /// For a merged continuity, the continuities it merges (its strands, spec 4.4); empty otherwise.
    pub merges: Vec<String>,
}

/// A problem found while applying a contribution's structure: line and message.
#[derive(Clone, Debug, Serialize)]
pub struct Problem {
    pub line: usize,
    pub message: String,
}

fn problem(line: usize, message: impl Into<String>) -> Problem {
    Problem { line, message: message.into() }
}

/// How a statement was retracted: by `@retract`, with its entry by `@supersedes N`, or by adopting entry `N`'s proposed
/// removal. Only the wording of a reason depends on it, never a class.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Route {
    Retract,
    Supersede(u32),
    Adopt(u32),
}

/// What applying a contribution changed in the canon: what authority classes (spec 7.2), whatever directives made the
/// change. Indices are into the canon after the contribution; each change carries the line of what made it.
#[derive(Clone, Debug, Default)]
pub struct Effect {
    /// Statements added (into `stmts`): written in `@in`, adopted from a proposal (`CStmt::adopted_from`), or carried
    /// from a strand (`CStmt::carried`).
    pub added: Vec<usize>,
    /// Statements retracted (into `stmts`), with the line and the route.
    pub retracted: Vec<(usize, usize, Route)>,
    /// Exclusions declared (into `excludes`).
    pub excluded: Vec<usize>,
    /// Exclusions that leave with their superseded entry (into `excludes`), with the line.
    pub unexcluded: Vec<(usize, usize)>,
    /// Continuities created and retired, with the line.
    pub created: Vec<(String, usize)>,
    pub retired: Vec<(String, usize)>,
    /// Entries superseded, and entries whose proposal is adopted, with the line.
    pub superseded: Vec<(u32, usize)>,
    pub adopted: Vec<(u32, usize)>,
    /// Proposed statements and removals made (into `proposals`), and open ones withdrawn with their superseded entry.
    pub proposed: Vec<usize>,
    pub withdrawn: Vec<(usize, usize)>,
    /// Telling rules declared, and those removed with their superseded entry (into `tellings`).
    pub told: Vec<usize>,
    pub untold: Vec<(usize, usize)>,
    /// Expectations declared (into `expects`).
    pub expects: Vec<usize>,
}

#[derive(Clone, Debug, Default)]
pub struct Canon {
    pub entries: Vec<Entry>,
    pub conts: Vec<Cont>,
    pub stmts: Vec<CStmt>,
    pub excludes: Vec<Excl>,
    pub claimsets: Vec<ClaimSet>,
    pub expects: Vec<Exp>,
    pub proofs: Vec<ProofFile>,
    pub proposals: Vec<Proposal>,
    pub tellings: Vec<Telling>,
    /// Artifact texts by entry (path, text), loaded when telling rules need them (spec 11.1).
    pub texts: BTreeMap<u32, Vec<crate::store::ArtifactText>>,
    /// Reviewers' verdicts on telling rules, in the order they were recorded.
    pub verdicts: Vec<TellingVerdict>,
    /// Stored witness per continuity: unknown -> value text.
    pub witness: BTreeMap<String, BTreeMap<String, String>>,
}

/// The prelude's statements, parsed once.
pub fn prelude() -> &'static [Located] {
    static P: OnceLock<Vec<Located>> = OnceLock::new();
    P.get_or_init(|| syntax::parse_view("system", PRELUDE.join("\n").as_bytes()).expect("the system prelude parses"))
}

/// Where a statement of a built view came from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Origin {
    System,
    Stmt(usize),
    Claim(usize),
    Expect(usize),
    Extra(usize),
}

/// A continuity's view as kernel statements, already parsed (the canon keeps every statement parsed, so nothing is
/// rendered as text and parsed again), with where each one came from. Statements are grouped into named pseudo-files
/// (`system`, `e<entry>`, `expect`, `extra`), one statement per line, so a kernel position names its origin.
#[derive(Clone, Debug, Default)]
pub struct Built {
    stmts: Vec<Located>,
    files: HashMap<String, (Arc<str>, Vec<Origin>)>,
    /// Canonical atom text of each fact as written -> its origins.
    pub facts: HashMap<String, Vec<Origin>>,
    /// Expectations compiled in, by index into `Canon::expects`.
    pub expects: Vec<usize>,
    /// Each name that `same` makes an alias, with its representative (kernel spec 2.6): set by `view`.
    pub reps: HashMap<String, String>,
    /// Each representative with its other names, in bytewise order (`View::aliases`).
    pub aka: BTreeMap<String, Vec<String>>,
    /// Each representative whose class was first declared under another name, with that name: what output shows
    /// (spec 13.2: an entity is shown under the name it was first declared with, followed by its other names).
    pub display: HashMap<String, String>,
    /// What each statement added with `add_text` is, by its index there (a claim line supposed true, say); empty: "the
    /// fact being tested".
    pub labels: Vec<String>,
}

impl Built {
    /// Appends one statement to a pseudo-file.
    fn add(&mut self, file: &str, stmt: Stmt, o: Origin) {
        let (name, lines) = self.files.entry(file.to_string()).or_insert_with(|| (Arc::from(file), vec![]));
        lines.push(o);
        let at = Pos { file: name.clone(), line: lines.len() };
        if let Stmt::Fact(a) = &stmt {
            self.facts.entry(a.text()).or_default().push(o);
        }
        self.stmts.push(Located { stmt, at });
    }
    /// Adds statements given as text (a query's constraint, say) to the `extra` pseudo-file.
    pub fn add_text(&mut self, lines: &[String]) -> Result<(), loreproof_kernel::Error> {
        for (i, x) in lines.iter().enumerate() {
            for l in syntax::parse_view("extra", x.as_bytes())? {
                self.add("extra", l.stmt, Origin::Extra(i));
            }
        }
        Ok(())
    }
    /// The origin of a kernel position: a pseudo-file and line.
    pub fn locate(&self, file: &str, line: usize) -> Option<Origin> {
        self.files.get(file)?.1.get(line.checked_sub(1)?).copied()
    }
    /// Where statement `i` of the canon is: pseudo-file and line.
    pub fn position(&self, i: usize) -> Option<(String, usize)> {
        self.files.iter().find_map(|(f, (_, os))| os.iter().position(|o| *o == Origin::Stmt(i)).map(|p| (f.clone(), p + 1)))
    }
    /// The statements, in order (none once `view` has moved them into the kernel's view).
    pub fn statements(&self) -> impl Iterator<Item = &Stmt> {
        self.stmts.iter().map(|l| &l.stmt)
    }
    /// The kernel view of these statements; they are moved into it, so this is done once (the origins stay). When
    /// `same` makes aliases, the kernel reads every name as its representative (kernel spec 2.6), so facts are also
    /// found by their text with representatives.
    /// Every name the statements use that none of them declares, with where it is used, in order: so that a contribution
    /// is told of all its undeclared names at once, not only the first the kernel reports.
    pub fn undeclared(&self) -> Vec<(Pos, String)> {
        use loreproof_kernel::syntax::{Dom, Lit, Term};
        let (mut sorts, mut preds, mut ents, mut syms): (BTreeSet<&str>, BTreeSet<&str>, BTreeSet<&str>, BTreeSet<&str>) =
            (BTreeSet::from(["int", "time"]), BTreeSet::from(["before"]), BTreeSet::new(), BTreeSet::new());
        for l in &self.stmts {
            match &l.stmt {
                Stmt::Sort(x) => _ = sorts.insert(x),
                Stmt::Pred(x, ..) | Stmt::Constraint(x, ..) | Stmt::Unreachable(x, ..) => _ = preds.insert(x),
                Stmt::Entity(x, _) => _ = ents.insert(x),
                Stmt::Symbol(x, ..) => _ = syms.insert(x),
                _ => {}
            }
        }
        let mut found: Vec<(Pos, &str, String)> = vec![];
        for l in &self.stmts {
            let at = &l.at;
            let mut uses: Vec<(&str, &str)> = vec![];
            let mut atoms: Vec<&loreproof_kernel::syntax::Atom> = vec![];
            let mut terms: Vec<&Term> = vec![];
            match &l.stmt {
                Stmt::Pred(_, cols, _) => uses.extend(cols.iter().map(|c| ("sort", c.as_str()))),
                Stmt::Entity(_, sort) => uses.push(("sort", sort)),
                Stmt::Symbol(_, ty, dom, _) => {
                    uses.push(("sort", ty));
                    if let Dom::Set(es) = dom {
                        uses.extend(es.iter().map(|e| ("entity", e.as_str())));
                    }
                }
                Stmt::Same(a, b) => uses.extend([("entity", a.as_str()), ("entity", b.as_str())]),
                Stmt::Fact(a) | Stmt::Closed(a) => atoms.push(a),
                _ => {}
            }
            let body: &[Lit] = match &l.stmt {
                Stmt::Rule(h, b) => {
                    atoms.push(h);
                    b
                }
                Stmt::Constraint(_, _, b) | Stmt::Unreachable(_, _, b) => b,
                _ => &[],
            };
            for x in body {
                match x {
                    Lit::Pos(a) | Lit::Neg(a) => atoms.push(a),
                    Lit::Guard(x, _, y) => terms.extend(x.iter().chain(y).map(|t| &t.1)),
                }
            }
            for a in atoms {
                uses.push(("predicate", &a.pred));
                terms.extend(&a.args);
            }
            for t in terms {
                match t {
                    Term::Ent(e) => uses.push(("entity", e)),
                    Term::Sym(u) | Term::Off(u, _) => uses.push(("unknown", u)),
                    _ => {}
                }
            }
            for (what, name) in uses {
                let declared = match what {
                    "sort" => sorts.contains(name),
                    "predicate" => preds.contains(name),
                    "entity" => ents.contains(name),
                    _ => syms.contains(name),
                };
                if !declared {
                    found.push((at.clone(), what, name.to_string()));
                }
            }
        }
        let mut seen: BTreeSet<(String, String)> = BTreeSet::new();
        let near = |w: &str, n: &str| {
            let of = match w {
                "sort" => &sorts,
                "predicate" => &preds,
                "entity" => &ents,
                _ => &syms,
            };
            crate::text::did_you_mean(n, of.iter().copied())
        };
        found
            .into_iter()
            .filter(|(_, w, n)| seen.insert((w.to_string(), n.clone())))
            .map(|(at, w, n)| (at, format!("undeclared {w} {n}{}", near(w, &n))))
            .collect()
    }

    /// The first entity of the statement at a position that is in a column of another sort, and the sort that column takes.
    pub fn wrong_sort(&self, file: &str, line: usize) -> Option<String> {
        let (mut sort_of, mut cols_of): (HashMap<&str, &str>, HashMap<&str, &Vec<String>>) = Default::default();
        for l in &self.stmts {
            match &l.stmt {
                Stmt::Entity(e, s) => _ = sort_of.insert(e, s),
                Stmt::Pred(p, cols, _) => _ = cols_of.insert(p, cols),
                _ => {}
            }
        }
        let l = self.stmts.iter().find(|l| l.at.line == line && &*l.at.file == file)?;
        let mut atoms: Vec<&Atom> = vec![];
        match &l.stmt {
            Stmt::Fact(a) | Stmt::Closed(a) => atoms.push(a),
            Stmt::Rule(h, _) => atoms.push(h),
            _ => {}
        }
        if let Stmt::Rule(_, b) | Stmt::Constraint(_, _, b) | Stmt::Unreachable(_, _, b) = &l.stmt {
            atoms.extend(b.iter().filter_map(|x| if let Lit::Pos(a) | Lit::Neg(a) = x { Some(a) } else { None }));
        }
        atoms.into_iter().find_map(|a| {
            a.args.iter().zip(cols_of.get(a.pred.as_str())?.iter()).enumerate().find_map(|(k, (t, want))| {
                let Term::Ent(e) = t else { return None };
                let is = sort_of.get(e.as_str())?;
                (is != want).then(|| format!("{}'s column {} takes a {want} and {e} is a {is}", a.pred, k + 1))
            })
        })
    }

    pub fn view(&mut self) -> Result<View, loreproof_kernel::Error> {
        let mut first: HashMap<String, usize> = HashMap::new();
        for (k, l) in self.stmts.iter().enumerate() {
            if let Stmt::Entity(e, _) = &l.stmt {
                first.entry(e.clone()).or_insert(k);
            }
        }
        crate::just::settings::size(self.stmts.len());
        let v = View::new(std::mem::take(&mut self.stmts))?;
        for class in loreproof_explain::text::aliases(&v) {
            self.aka.insert(class[0].to_string(), class[1..].iter().map(|s| s.to_string()).collect());
            for n in &class[1..] {
                self.reps.insert(n.to_string(), class[0].to_string());
            }
            if let Some(f) = class.iter().min_by_key(|n| first.get(**n).copied().unwrap_or(usize::MAX)).filter(|f| **f != class[0]) {
                self.display.insert(class[0].to_string(), f.to_string());
            }
        }
        if !self.reps.is_empty() {
            let keyed: Vec<(String, Vec<Origin>)> = self.facts.iter().map(|(k, o)| (self.rep_text(k), o.clone())).collect();
            for (k, o) in keyed {
                let e = self.facts.entry(k).or_default();
                for x in o {
                    if !e.contains(&x) {
                        e.push(x);
                    }
                }
            }
        }
        Ok(v)
    }
    /// The representative of an entity name (itself unless `same` makes it an alias).
    pub fn rep<'a>(&'a self, name: &'a str) -> &'a str {
        self.reps.get(name).map_or(name, String::as_str)
    }
    /// A canonical atom's text with every entity name read as its representative.
    pub fn rep_text(&self, atom: &str) -> String {
        rep_atom(atom, &|n| self.rep(n).to_string())
    }
    /// Every name of an entity's class: the one it was first declared with, then the others in bytewise order.
    pub fn names_of(&self, name: &str) -> Vec<String> {
        let r = self.rep(name);
        let lead = self.display.get(r).map_or(r, String::as_str);
        let mut all: Vec<String> = vec![lead.to_string()];
        all.extend(
            std::iter::once(r).chain(self.aka.get(r).into_iter().flatten().map(String::as_str)).filter(|n| *n != lead).map(str::to_string),
        );
        all
    }
    /// "corin (also known as vell)" for a name with other names, else the name.
    pub fn known_as(&self, name: &str) -> String {
        let mut all = self.names_of(name);
        all.retain(|n| n != name);
        if all.is_empty() {
            name.to_string()
        } else {
            format!("{name} (also known as {})", all.join(", "))
        }
    }
    /// The name an entity is shown under: the one its class was first declared with (spec 13.2).
    pub fn shown_name<'a>(&'a self, name: &'a str) -> &'a str {
        let r = self.rep(name);
        self.display.get(r).map_or(r, String::as_str)
    }
    /// Text from the kernel's view (atoms, guards, bindings, with every entity as its representative) with every
    /// representative shown under the name its class was first declared with. Only whole names outside a predicate's
    /// position are replaced, so predicate names and unknowns are left alone.
    pub fn shown(&self, text: &str) -> String {
        if self.display.is_empty() {
            return text.to_string();
        }
        let b = text.as_bytes();
        let (mut out, mut i, mut copied) = (String::with_capacity(text.len()), 0, 0);
        let word = |c: u8| c.is_ascii_alphanumeric() || c == b'_';
        while i < b.len() {
            if b[i].is_ascii_lowercase() && (i == 0 || !(word(b[i - 1]) || b[i - 1] == b'?')) {
                let start = i;
                while i < b.len() && word(b[i]) {
                    i += 1;
                }
                if let Some(d) = self.display.get(&text[start..i]).filter(|_| b.get(i) != Some(&b'(')) {
                    out.push_str(&text[copied..start]);
                    out.push_str(d);
                    copied = i;
                }
            } else {
                i += 1;
            }
        }
        out.push_str(&text[copied..]);
        out
    }
}

/// The representative of each name that the `same` statements among `stmts` join with another (kernel spec 2.6): the
/// bytewise smallest name of its class. Names joined with nothing are not listed.
pub fn representatives<'a>(stmts: impl Iterator<Item = &'a Stmt>) -> BTreeMap<String, String> {
    fn root(p: &BTreeMap<String, String>, x: &str) -> String {
        let mut x = x.to_string();
        while let Some(y) = p.get(&x).filter(|y| **y != x) {
            x = y.clone();
        }
        x
    }
    let mut parent: BTreeMap<String, String> = BTreeMap::new();
    for st in stmts {
        if let Stmt::Same(a, b) = st {
            let (x, y) = (root(&parent, a), root(&parent, b));
            let (lo, hi) = if x <= y { (x, y) } else { (y, x) };
            parent.insert(hi.clone(), lo.clone());
            parent.entry(lo.clone()).or_insert(lo);
        }
    }
    let names: Vec<String> = parent.keys().cloned().collect();
    let out: BTreeMap<String, String> = names.into_iter().map(|n| (root(&parent, &n), n)).map(|(r, n)| (n, r)).collect();
    // A name whose class is itself alone (`same a = a.`) is no alias.
    let joined: BTreeSet<String> = out.iter().filter(|(n, r)| n != r).map(|(_, r)| r.clone()).collect();
    out.into_iter().filter(|(n, r)| n != r || joined.contains(n)).collect()
}

/// A canonical atom's text (`p(a,b,?u+5)`) with each argument mapped by `rep`.
pub fn rep_atom(atom: &str, rep: &dyn Fn(&str) -> String) -> String {
    let Some((p, rest)) = atom.split_once('(') else { return atom.to_string() };
    let tail = if rest.ends_with(").") { ")." } else { ")" };
    let inner = rest.strip_suffix(tail).unwrap_or(rest);
    if inner.is_empty() {
        return atom.to_string();
    }
    let args: Vec<String> = inner.split(',').map(rep).collect();
    format!("{p}({}{tail}", args.join(","))
}

impl Canon {
    pub fn head(&self) -> u32 {
        self.entries.len() as u32
    }
    pub fn status(&self, n: u32) -> Status {
        self.entries[n as usize - 1].status
    }
    pub fn entry(&self, n: u32) -> &Entry {
        &self.entries[n as usize - 1]
    }
    pub fn cont(&self, name: &str) -> Option<&Cont> {
        self.conts.iter().find(|c| c.name == name)
    }
    /// `[c, parent, ..., trunk]`.
    pub fn chain(&self, c: &str) -> Vec<String> {
        let mut out = vec![];
        let mut cur = Some(c.to_string());
        while let Some(n) = cur {
            cur = self.cont(&n).and_then(|x| x.parent.clone());
            out.push(n);
        }
        out
    }
    /// The continuities that are evaluated (not retired), parents before children.
    pub fn cont_names(&self) -> Vec<String> {
        self.conts.iter().filter(|c| c.retired.is_none()).map(|c| c.name.clone()).collect()
    }
    /// Whether a continuity exists and is retired.
    pub fn retired(&self, c: &str) -> bool {
        self.cont(c).is_some_and(|x| x.retired.is_some())
    }
    /// Entries with proposals that are still open (not adopted, and the entry neither withdrawn nor out of view),
    /// with the indices of their statements in `proposals`.
    pub fn open_proposals(&self) -> BTreeMap<u32, Vec<usize>> {
        let mut out: BTreeMap<u32, Vec<usize>> = BTreeMap::new();
        for (i, p) in self.proposals.iter().enumerate() {
            if p.adopted.is_none() && self.status(p.owner).in_view() {
                out.entry(p.owner).or_default().push(i);
            }
        }
        out
    }
    /// The telling rules in force: of entries in view, the latest declaration of each name.
    pub fn tellings_in_force(&self) -> Vec<&Telling> {
        let mut by: BTreeMap<&str, &Telling> = BTreeMap::new();
        for t in self.tellings.iter().filter(|t| self.status(t.owner).in_view()) {
            by.insert(&t.name, t);
        }
        by.into_values().collect()
    }
    /// Who decided a statement and when (spec 12): its `@by`, else its entry's author and date. For an adopted
    /// statement, the proposal's entry. Returns (name, date, note).
    pub fn decided(&self, owner: u32, src: &Src, adopted_from: Option<u32>) -> (String, String, String) {
        if let Some(Attr { name, date, note, .. }) = &src.by {
            return (name.clone(), date.clone(), note.clone());
        }
        let e = self.entry(adopted_from.unwrap_or(owner));
        (e.author.clone(), e.date.clone(), String::new())
    }
    /// "attributed to NAME on DATE" for statement `i` of the canon, with the adoption when there was one.
    pub fn attribution(&self, i: usize) -> String {
        let s = &self.stmts[i];
        let (name, date, _) = self.decided(s.owner, &s.src, s.adopted_from);
        let mut out = format!("attributed to {name}{}", if date.is_empty() { String::new() } else { format!(" on {date}") });
        if let Some(p) = s.adopted_from {
            out += &format!(", proposed in entry {p}, adopted by entry {}", s.owner);
        }
        out
    }
    /// Continuities that have `c` in their chain (including `c`).
    pub fn descendants(&self, c: &str) -> Vec<String> {
        self.conts.iter().filter(|x| self.chain(&x.name).iter().any(|y| y == c)).map(|x| x.name.clone()).collect()
    }

    /// The exclusions in force for a chain: (statement text, position in the chain of the continuity declaring it).
    fn exclusions(&self, chain: &[String]) -> HashMap<&str, usize> {
        let mut out: HashMap<&str, usize> = HashMap::new();
        for e in self.excludes.iter().filter(|e| self.status(e.owner).in_view()) {
            if let Some(k) = chain.iter().position(|c| *c == e.cont) {
                let x = out.entry(e.src.text.as_str()).or_insert(k);
                *x = (*x).min(k);
            }
        }
        out
    }

    /// Whether an exclusion declared at a continuity below position `held` of the chain removes `text`.
    fn excluded(ex: &HashMap<&str, usize>, held: usize, text: &str) -> bool {
        ex.get(text).is_some_and(|&k| k < held)
    }

    /// Claim sets in a continuity's view: indices into `claimsets`.
    pub fn claimsets_in(&self, cont: &str) -> Vec<usize> {
        let chain = self.chain(cont);
        let ex = self.exclusions(&chain);
        (0..self.claimsets.len())
            .filter(|&i| {
                let cs = &self.claimsets[i];
                let Some(h) = chain.iter().position(|c| *c == cs.cont) else { return false };
                self.status(cs.owner).in_view() && !Self::excluded(&ex, h, &format!("claimset({}).", cs.name))
            })
            .collect()
    }

    /// Statements in a continuity's view: indices into `stmts`. The one definition of what a view contains (spec 4.1).
    pub fn stmts_in(&self, cont: &str) -> Vec<usize> {
        self.stmts_of(cont, false)
    }

    /// The view of every continuity that is evaluated, as statement indices, computed once: what authority reads
    /// whenever a rule asks what a continuity's view contains.
    pub fn index(&self) -> Index {
        Index { views: self.cont_names().into_iter().map(|c| (c.clone(), self.stmts_in(&c).into_iter().collect())).collect() }
    }

    /// Statements in a continuity's view; with `as_retired`, also those of entries retired with their continuity: the
    /// view a retired continuity had, which is what happened there (spec 4.4).
    fn stmts_of(&self, cont: &str, as_retired: bool) -> Vec<usize> {
        let chain = self.chain(cont);
        let ex = self.exclusions(&chain);
        let live = |o: u32| self.status(o).in_view() || (as_retired && self.status(o) == Status::Retired);
        (0..self.stmts.len())
            .filter(|&i| {
                let s = &self.stmts[i];
                let Some(h) = chain.iter().position(|c| *c == s.cont) else { return false };
                s.retracted.is_none() && live(s.owner) && !(matches!(s.src.stmt, Stmt::Fact(_)) && Self::excluded(&ex, h, &s.src.text))
            })
            .collect()
    }

    /// Builds the statements of `cont`'s view; with `expectations`, the expectations of that continuity's active and
    /// stale contributions are compiled in (except those in `skip`).
    pub fn build(&self, cont: &str, expectations: bool, skip: &BTreeSet<usize>) -> Built {
        let mut b = Built::default();
        for l in prelude() {
            b.add("system", l.stmt.clone(), Origin::System);
        }
        for i in self.claimsets_in(cont) {
            let n = &self.claimsets[i].name;
            b.add("system", Stmt::Entity(n.clone(), "claimset".into()), Origin::Claim(i));
            b.add("system", Stmt::Fact(Atom { pred: "claimset".into(), args: vec![Term::Ent(n.clone())] }), Origin::Claim(i));
        }
        // Every continuity is an entity; the view of `cont` says it is in `cont` and in each ancestor (spec 4.2).
        for c in &self.conts {
            b.add("system", Stmt::Entity(c.name.clone(), "continuity".into()), Origin::System);
        }
        for c in self.chain(cont) {
            // A merged continuity's view, and those below it, say which continuities it merges (spec 4.2).
            for e in self.cont(&c).map(|x| x.merges.clone()).unwrap_or_default() {
                let args = vec![Term::Ent(c.clone()), Term::Ent(e)];
                b.add("system", Stmt::Fact(Atom { pred: "merges".into(), args }), Origin::System);
            }
            b.add("system", Stmt::Fact(Atom { pred: "in_continuity".into(), args: vec![Term::Ent(c)] }), Origin::System);
        }
        let mut by_owner: BTreeMap<u32, Vec<usize>> = BTreeMap::new();
        for i in self.stmts_in(cont) {
            by_owner.entry(self.stmts[i].owner).or_default().push(i);
        }
        for (owner, idx) in by_owner {
            let file = format!("e{owner}");
            for i in idx {
                b.add(&file, self.stmts[i].src.stmt.clone(), Origin::Stmt(i));
            }
        }
        if expectations {
            for (i, e) in self.expects.iter().enumerate() {
                if e.cont == cont && self.status(e.owner).in_view() && !skip.contains(&i) {
                    b.add("expect", e.statement(), Origin::Expect(i));
                    b.expects.push(i);
                }
            }
        }
        b
    }

    /// The owners of a fact text (canonical atom, as written) in a built view.
    pub fn owners(&self, b: &Built, atom: &str) -> Vec<u32> {
        let mut out: Vec<u32> = b
            .facts
            .get(atom)
            .into_iter()
            .flatten()
            .filter_map(|o| match o {
                Origin::Stmt(i) => Some(self.stmts[*i].owner),
                Origin::Claim(i) => Some(self.claimsets[*i].owner),
                _ => None,
            })
            .collect();
        out.sort();
        out.dedup();
        out
    }

    /// The canonical text of every rule and constraint in force (spec 2: hashed into each verdict).
    pub fn rules_text(&self) -> String {
        let mut v: Vec<&str> = self
            .stmts_in("trunk")
            .into_iter()
            .map(|i| &self.stmts[i])
            .filter(|s| matches!(s.src.stmt, Stmt::Rule(..) | Stmt::Constraint(..) | Stmt::Unreachable(..)))
            .map(|s| s.src.text.as_str())
            .collect();
        v.sort();
        v.join("\n")
    }

    /// Applies contribution `n` to the canon (spec 3): continuities, retirements, supersession, retractions, additions,
    /// exclusions, carries, adoptions, proposals, telling rules, claim sets, expectations and proofs; statuses other than
    /// supersession and retirement are not touched. Returns what changed, for authority to class (spec 7.2), and the
    /// problems found; with problems, the canon is half-applied and must be dropped.
    pub fn apply(&mut self, n: u32, author: &str, c: &Contribution) -> (Effect, Vec<Problem>) {
        let (mut eff, mut probs) = (Effect::default(), vec![]);
        self.entries.push(Entry {
            n,
            contrib: c.clone(),
            author: author.to_string(),
            status: Status::Active,
            date: c.date.clone(),
            pending: String::new(),
        });
        // Continuities first, so that later sections may use them whatever their order.
        for s in &c.sections {
            let Section::Continuity { name, parent, merges, line } = s else { continue };
            let why = if self.cont(name).is_some() {
                Some(format!("continuity {name} already exists"))
            } else if self.cont(parent).is_none() {
                Some(format!("parent continuity {parent} does not exist"))
            } else {
                self.merge_problem(name, parent, merges)
            };
            match why {
                Some(m) => probs.push(problem(*line, m)),
                None => {
                    self.conts.push(Cont {
                        name: name.clone(),
                        parent: Some(parent.clone()),
                        owner: n,
                        retired: None,
                        merges: merges.clone(),
                    });
                    eff.created.push((name.clone(), *line));
                }
            }
        }
        // Supersession and retractions act on the canon as it was before this contribution.
        for s in &c.sections {
            match s {
                Section::Supersedes { entry, line } => {
                    if *entry == 0 || *entry >= n {
                        probs.push(problem(*line, format!("entry {entry} does not exist yet")));
                    } else if self.status(*entry) == Status::Superseded {
                        probs.push(problem(*line, format!("entry {entry} is already superseded")));
                    } else {
                        self.supersede(*entry, *line, n, &mut eff);
                    }
                }
                Section::Retract { cont, stmts, .. } => {
                    for src in stmts {
                        self.retract(cont, src, src.line, Route::Retract, n, &mut eff, &mut probs);
                    }
                }
                _ => {}
            }
        }
        let mut new_sets = vec![];
        let mut index = 0;
        let exists = |me: &Canon, cont: &str, line: usize, probs: &mut Vec<Problem>| {
            let ok = me.cont(cont).is_some();
            if !ok {
                probs.push(problem(line, format!("continuity {cont} does not exist")));
            }
            ok
        };
        for s in &c.sections {
            match s {
                Section::In { cont, stmts, excludes, line } => {
                    if !exists(self, cont, *line, &mut probs) {
                        continue;
                    }
                    for src in stmts.iter().filter(|s| placeable(cont, s, &mut probs)) {
                        self.add(n, cont, src.clone(), None, None, &mut eff);
                    }
                    for src in excludes {
                        eff.excluded.push(self.excludes.len());
                        self.excludes.push(Excl { owner: n, cont: cont.clone(), src: src.clone() });
                    }
                }
                Section::Carry { cont, strand, stmts, line } => {
                    if !exists(self, cont, *line, &mut probs) {
                        continue;
                    }
                    let merges = self.cont(cont).map(|x| x.merges.clone()).unwrap_or_default();
                    if merges.is_empty() {
                        probs.push(problem(
                            *line,
                            format!("{cont} is not a merged continuity: only a merged continuity carries facts (spec 4.4)"),
                        ));
                    } else if !merges.contains(strand) {
                        probs
                            .push(problem(*line, format!("{strand} is not one of the continuities {cont} merges ({})", merges.join(", "))));
                    } else {
                        for src in stmts.iter().filter(|s| placeable(cont, s, &mut probs)) {
                            self.add(n, cont, src.clone(), None, Some(strand.clone()), &mut eff);
                        }
                    }
                }
                Section::Proposed { cont, stmts, line } => {
                    if exists(self, cont, *line, &mut probs) {
                        for src in stmts.iter().filter(|s| placeable(cont, s, &mut probs)) {
                            eff.proposed.push(self.proposals.len());
                            self.proposals.push(Proposal { owner: n, cont: cont.clone(), src: src.clone(), adopted: None, retract: false });
                        }
                    }
                }
                Section::ProposedRetract { cont, stmts, line } => {
                    if !exists(self, cont, *line, &mut probs) {
                        continue;
                    }
                    for src in stmts {
                        if !self
                            .stmts
                            .iter()
                            .any(|st| st.cont == *cont && st.src.text == src.text && st.retracted.is_none() && st.owner < n)
                        {
                            probs.push(problem(
                                src.line,
                                format!("nothing to propose retracting: {} is not a statement of {cont}", src.text),
                            ));
                            continue;
                        }
                        eff.proposed.push(self.proposals.len());
                        self.proposals.push(Proposal { owner: n, cont: cont.clone(), src: src.clone(), adopted: None, retract: true });
                    }
                }
                Section::Adopts { entry, line } => {
                    if *entry == 0 || *entry >= n {
                        probs.push(problem(*line, format!("entry {entry} does not exist yet")));
                        continue;
                    }
                    let st = self.status(*entry);
                    let open: Vec<usize> = (0..self.proposals.len())
                        .filter(|&i| self.proposals[i].owner == *entry && self.proposals[i].adopted.is_none())
                        .collect();
                    if !st.in_view() {
                        probs.push(problem(*line, format!("entry {entry} is {}: its proposal no longer stands", st.word())));
                        continue;
                    }
                    if open.is_empty() {
                        probs.push(problem(*line, format!("entry {entry} has no open proposal")));
                        continue;
                    }
                    // The adopted statements are this contribution's own (spec 9): a proposed removal is a retraction.
                    eff.adopted.push((*entry, *line));
                    for i in open {
                        let p = self.proposals[i].clone();
                        if p.retract {
                            let before = probs.len();
                            self.retract(&p.cont, &p.src, *line, Route::Adopt(*entry), n, &mut eff, &mut probs);
                            for x in probs.iter_mut().skip(before) {
                                x.message = format!(
                                    "entry {entry} proposes retracting {}, which is no longer a statement of {}",
                                    p.src.text, p.cont
                                );
                            }
                        } else {
                            self.add(n, &p.cont, p.src, Some(*entry), None, &mut eff);
                        }
                        self.proposals[i].adopted = Some(n);
                    }
                }
                Section::Telling { name, text, forbid, line } => {
                    if self.tellings.iter().any(|t| t.owner == n && &t.name == name) {
                        probs.push(problem(*line, format!("telling rule {name} is declared twice")));
                        continue;
                    }
                    eff.told.push(self.tellings.len());
                    self.tellings.push(Telling { owner: n, name: name.clone(), text: text.clone(), forbid: forbid.clone(), line: *line });
                }
                Section::Claims { set, cont, standing, entities, lines, line } => {
                    if !exists(self, cont, *line, &mut probs) {
                        continue;
                    }
                    if self.claimsets.iter().any(|x| &x.name == set && self.status(x.owner) != Status::Superseded) {
                        probs.push(problem(*line, format!("claim set {set} already exists")));
                        continue;
                    }
                    new_sets.push(set.clone());
                    self.claimsets.push(ClaimSet {
                        owner: n,
                        name: set.clone(),
                        cont: cont.clone(),
                        standing: *standing,
                        entities: entities.clone(),
                        lines: lines.clone(),
                    });
                }
                Section::Expect { cont, items, line } => {
                    if !exists(self, cont, *line, &mut probs) {
                        continue;
                    }
                    for it in items {
                        index += 1;
                        eff.expects.push(self.expects.len());
                        self.expects.push(Exp { owner: n, cont: cont.clone(), index, item: it.clone() });
                    }
                }
                Section::Proof { cont, text, goals, line } => {
                    if exists(self, cont, *line, &mut probs) {
                        self.proofs.push(ProofFile { owner: n, cont: cont.clone(), text: text.clone(), goals: goals.clone() });
                    }
                }
                Section::Witness { cont, line, .. } => {
                    exists(self, cont, *line, &mut probs);
                }
                Section::Artifact { stance: crate::contrib::Stance::InWorld(set), line, .. }
                    if !self.claimsets.iter().any(|x| &x.name == set) && !new_sets.contains(set) =>
                {
                    probs.push(problem(*line, format!("in-world artifact names claim set {set}, which does not exist")));
                }
                _ => {}
            }
        }
        // Exclusions are checked once every addition of this contribution is in, whatever the section order.
        for e in self.excludes.iter().filter(|e| e.owner == n) {
            let chain = self.chain(&e.cont);
            let held = self.stmts.iter().any(|st| st.src.text == e.src.text && st.retracted.is_none() && chain[1..].contains(&st.cont))
                || self.claimsets.iter().any(|cs| format!("claimset({}).", cs.name) == e.src.text && chain[1..].contains(&cs.cont));
            if !held {
                probs.push(problem(e.src.line, format!("{} is not in an ancestor of {}, so it cannot be excluded", e.src.text, e.cont)));
            }
        }
        // A retired continuity cannot be changed by any route (spec 4.3): this is decided on the effect, once, whatever
        // directive made the change. Retirements come last, so that nothing in this contribution can change what it
        // retires either.
        let changed = self.changed_by(&eff, n);
        let mut seen = BTreeSet::new();
        for (c, line, via) in &changed {
            if self.retired(c) && seen.insert(c.clone()) {
                let why = format!("continuity {c} is retired: it accepts no contributions, and a retired continuity cannot be changed by any route (spec 4.3)");
                probs.push(problem(
                    *line,
                    via.map_or(why.clone(), |e| format!("entry {e} has content in {c}, so superseding it would change {c}: {why}")),
                ));
            }
        }
        for s in &c.sections {
            let Section::Retire { cont, line } = s else { continue };
            match self.cont(cont) {
                None => probs.push(problem(*line, format!("continuity {cont} does not exist"))),
                Some(x) if x.parent.is_none() => probs.push(problem(*line, "the trunk cannot be retired")),
                Some(x) if x.retired.is_some() => probs.push(problem(*line, format!("continuity {cont} is already retired"))),
                Some(_) => eff.retired.push((cont.clone(), *line)),
            }
        }
        for (cont, line) in eff.retired.clone() {
            if let Some((k, ..)) = changed.iter().find(|(k, ..)| self.descendants(&cont).contains(k)) {
                probs.push(problem(
                    line,
                    format!(
                        "this contribution also changes {k}, which retiring {cont} retires: a retired continuity accepts no contributions"
                    ),
                ));
            }
            for d in self.descendants(&cont) {
                if let Some(x) = self.conts.iter_mut().find(|x| x.name == d && x.retired.is_none()) {
                    x.retired = Some(n);
                }
            }
        }
        // Entries whose every piece of content is now in a retired continuity are retired with it (spec 4.3).
        if !eff.retired.is_empty() {
            for o in 1..n {
                if matches!(self.status(o), Status::Active | Status::Stale) && self.all_retired(o) {
                    self.entries[o as usize - 1].status = Status::Retired;
                }
            }
        }
        (eff, probs)
    }

    /// Adds a statement of entry `n` to `cont`: written there, adopted from a proposal, or carried from a strand.
    fn add(&mut self, n: u32, cont: &str, src: Src, adopted_from: Option<u32>, carried: Option<String>, eff: &mut Effect) {
        eff.added.push(self.stmts.len());
        self.stmts.push(CStmt { owner: n, cont: cont.to_string(), src, retracted: None, adopted_from, carried });
    }

    /// Retracts the statements of `cont` whose text is `src`'s (spec 3.2), by entry `n` at `line`.
    #[allow(clippy::too_many_arguments)]
    fn retract(&mut self, cont: &str, src: &Src, line: usize, route: Route, n: u32, eff: &mut Effect, probs: &mut Vec<Problem>) {
        if let Stmt::Fact(a) = &src.stmt {
            if SYSTEM_FACTS.contains(&a.pred.as_str()) {
                let m = format!("{} facts belong to the system, which states them in each view; no contribution can retract one", a.pred);
                probs.push(problem(src.line, m));
                return;
            }
        }
        if prelude().iter().any(|l| l.stmt.text() == src.text) {
            probs.push(problem(src.line, "this statement is part of the system prelude, which no contribution can change"));
            return;
        }
        let mut hit = false;
        for i in 0..self.stmts.len() {
            let st = &mut self.stmts[i];
            if st.cont == cont && st.src.text == src.text && st.retracted.is_none() && st.owner < n {
                st.retracted = Some(n);
                eff.retracted.push((i, line, route));
                hit = true;
            }
        }
        if !hit {
            probs.push(problem(src.line, format!("nothing to retract: {} is not a statement of {cont}", src.text)));
        }
    }

    /// Supersedes entry `e` by entry `n` at `line` (spec 3.2): all its statements are retracted, and its exclusions,
    /// proposals and telling rules leave with it.
    fn supersede(&mut self, e: u32, line: usize, n: u32, eff: &mut Effect) {
        eff.superseded.push((e, line));
        for i in 0..self.stmts.len() {
            if self.stmts[i].owner == e && self.stmts[i].retracted.is_none() {
                self.stmts[i].retracted = Some(n);
                eff.retracted.push((i, line, Route::Supersede(e)));
            }
        }
        if self.status(e).in_view() {
            eff.unexcluded.extend(self.excludes.iter().enumerate().filter(|(_, x)| x.owner == e).map(|(i, _)| (i, line)));
            eff.withdrawn
                .extend(self.proposals.iter().enumerate().filter(|(_, p)| p.owner == e && p.adopted.is_none()).map(|(i, _)| (i, line)));
            eff.untold.extend(self.tellings.iter().enumerate().filter(|(_, t)| t.owner == e).map(|(i, _)| (i, line)));
        }
        self.entries[e as usize - 1].status = Status::Superseded;
    }

    /// Every continuity the effect changes (spec 4.3 counts each as a change), with the line that changes it and, for a
    /// piece of a superseded entry, that entry: statements added, retracted, excluded or carried into it; proposals,
    /// claim sets, expectations and proofs declared in it; continuities created below it; and every continuity that holds
    /// a piece of a superseded entry (its statements, exclusions, claim sets, expectations, proofs or proposals).
    fn changed_by(&self, eff: &Effect, n: u32) -> Vec<(String, usize, Option<u32>)> {
        let content = |o: u32| -> Vec<(String, usize)> {
            let mut v: Vec<(String, usize)> = self.stmts.iter().filter(|s| s.owner == o).map(|s| (s.cont.clone(), s.src.line)).collect();
            v.extend(self.excludes.iter().filter(|x| x.owner == o).map(|x| (x.cont.clone(), x.src.line)));
            v.extend(self.claimsets.iter().filter(|x| x.owner == o).map(|x| (x.cont.clone(), 0)));
            v.extend(self.expects.iter().filter(|x| x.owner == o).map(|x| (x.cont.clone(), x.item.line)));
            v.extend(self.proofs.iter().filter(|x| x.owner == o).map(|x| (x.cont.clone(), 0)));
            v.extend(self.proposals.iter().filter(|x| x.owner == o).map(|x| (x.cont.clone(), x.src.line)));
            v
        };
        let mut out: Vec<(String, usize, Option<u32>)> = content(n).into_iter().map(|(c, l)| (c, l, None)).collect();
        out.extend(
            eff.retracted.iter().filter(|r| !matches!(r.2, Route::Supersede(_))).map(|&(i, l, _)| (self.stmts[i].cont.clone(), l, None)),
        );
        out.extend(eff.created.iter().filter_map(|(c, l)| self.cont(c).and_then(|x| x.parent.clone()).map(|p| (p, *l, None))));
        for &(e, line) in &eff.superseded {
            out.extend(content(e).into_iter().map(|(c, _)| (c, line, Some(e))));
        }
        out
    }

    /// Why `@continuity name from parent merges ...` cannot create a merged continuity (spec 4.4), if it cannot. The
    /// strands must exist, be live and distinct, at least two, and each be the base or below it. Every continuity a
    /// merged one refers to exists before it and names are never reused, so the graph of parents and strands has no
    /// cycle: no continuity can merge itself, its descendants or a continuity created after it.
    fn merge_problem(&self, name: &str, parent: &str, merges: &[String]) -> Option<String> {
        if merges.is_empty() {
            return None;
        }
        let mut seen: Vec<&String> = vec![];
        for e in merges {
            if seen.contains(&e) {
                return Some(format!("{e} is listed twice among the continuities {name} merges"));
            }
            seen.push(e);
            if e == name {
                return Some(format!("{name} cannot merge itself"));
            }
            if self.cont(e).is_none() {
                return Some(format!("{e} does not exist: a merged continuity merges continuities that exist already"));
            }
            if self.retired(e) {
                return Some(format!("{e} is retired: a retired continuity cannot be merged"));
            }
            if !self.chain(e).iter().any(|x| x == parent) {
                return Some(format!(
                    "{parent} is not an ancestor of {e}: the base of a merged continuity must be an ancestor of every continuity it merges, or one of them (spec 4.4)"
                ));
            }
        }
        (merges.len() < 2).then(|| {
            format!(
                "{name} merges only {}: a merged continuity merges two or more; one that merges a single continuity is an ordinary branch",
                merges[0]
            )
        })
    }

    /// The statements of strand `e`'s view (indices into `stmts`). A retired strand keeps its facts: it is closed to
    /// contributions and no longer checked, but it remains what happened (spec 4.4).
    fn strand_stmts(&self, e: &str) -> Vec<usize> {
        self.stmts_of(e, self.retired(e))
    }

    /// The carried facts that are no longer the strand's (spec 4.4), with why: each statement index into `stmts` of a
    /// live carried fact (not retracted, of an entry in view, in a continuity that is not retired) that has left its
    /// strand's view, or that would no longer mean in the merged continuity what it means in the strand: an unknown it
    /// mentions is declared differently there (the marking included, so that no carried fact sheds a marking's
    /// protection), or an entity it names is not declared there.
    pub fn broken_carries(&self) -> Vec<(usize, String)> {
        let mut out = vec![];
        let mut views: BTreeMap<String, BTreeSet<&str>> = BTreeMap::new();
        let mut decls: BTreeMap<String, Decls> = BTreeMap::new();
        let mut decls_of = |c: &str, strand: bool| -> Decls {
            let k = format!("{c}{}", if strand { " strand" } else { "" });
            decls.entry(k).or_insert_with(|| self.declarations(&if strand { self.strand_stmts(c) } else { self.stmts_in(c) }, c)).clone()
        };
        for (i, s) in self.stmts.iter().enumerate() {
            let Some(e) = &s.carried else { continue };
            if s.retracted.is_some() || !self.status(s.owner).in_view() || self.retired(&s.cont) {
                continue;
            }
            let Stmt::Fact(a) = &s.src.stmt else { continue };
            let view = views
                .entry(e.clone())
                .or_insert_with(|| self.strand_stmts(e).into_iter().map(|k| self.stmts[k].src.text.as_str()).collect());
            if !view.contains(s.src.text.as_str()) {
                out.push((i, format!("{} is not in the view of {e}: {}", s.src.text, self.why_gone(e, &s.src.text))));
                continue;
            }
            let ((mu, me, mc), (eu, _, ec)) = (decls_of(&s.cont, false), decls_of(e, true));
            for t in &a.args {
                let why = match t {
                    Term::Sym(u) | Term::Off(u, _) => match (mu.get(u), eu.get(u)) {
                        (None, Some(d)) => format!(
                            "it mentions {u}, which the view of {} does not declare; declare it there exactly as {e} does ({d}), marking included, so that the carried fact means there what it means in {e}",
                            s.cont
                        ),
                        (Some(m), Some(d)) if m != d => format!(
                            "it mentions {u}, which {} declares as {m} and {e} as {d}: a carried fact must mean in {} what it means in {e}, so the declaration, marking included, must be the same",
                            s.cont, s.cont
                        ),
                        _ => continue,
                    },
                    Term::Ent(x) if !me.contains(x) => format!(
                        "it names {x}, which the view of {} does not declare; declare it there (entity {x} : ...) before carrying a fact about it",
                        s.cont
                    ),
                    // The names joined with it must be the same in both views, so that it denotes in the merged
                    // continuity what it denotes in the strand.
                    Term::Ent(x) if mc.get(x) != ec.get(x) => {
                        let one = |c: &BTreeMap<String, BTreeSet<String>>| c.get(x).cloned().unwrap_or_else(|| BTreeSet::from([x.clone()]));
                        let (m, e2) = (one(&mc), one(&ec));
                        let add: Vec<String> = e2.difference(&m).map(|y| format!("same {x} = {y}.")).collect();
                        let extra: Vec<&String> = m.difference(&e2).collect();
                        let mut fix = vec![];
                        if !add.is_empty() {
                            fix.push(format!("add {} to {}", add.join(" "), s.cont));
                        }
                        if !extra.is_empty() {
                            fix.push(format!(
                                "{} joins it with {} and {e} does not",
                                s.cont,
                                extra.iter().map(|y| y.as_str()).collect::<Vec<_>>().join(", ")
                            ));
                        }
                        format!(
                            "it names {x}, and the same statements that bear on {x} differ between {e} and {}: {}; a carried fact must denote in {} what it denotes in {e}",
                            s.cont,
                            fix.join("; "),
                            s.cont
                        )
                    }
                    _ => continue,
                };
                out.push((i, format!("{} cannot be carried from {e} into {}: {why}", s.src.text, s.cont)));
                break;
            }
        }
        out
    }

    /// The unknowns and choices declared by some statements of a continuity's view, with their declarations' texts; the
    /// entities they declare (with every continuity and the claim sets of `cont`); and for each name that their `same`
    /// statements join with another, every name of its class.
    fn declarations(&self, stmts: &[usize], cont: &str) -> Decls {
        let (mut us, mut es) = (BTreeMap::new(), BTreeSet::new());
        for &i in stmts {
            match &self.stmts[i].src.stmt {
                Stmt::Symbol(u, ..) => _ = us.insert(u.clone(), self.stmts[i].src.text.clone()),
                Stmt::Entity(x, _) => _ = es.insert(x.clone()),
                _ => {}
            }
        }
        es.extend(self.conts.iter().map(|c| c.name.clone()));
        es.extend(self.claimsets_in(cont).into_iter().map(|i| self.claimsets[i].name.clone()));
        let reps = representatives(stmts.iter().map(|&i| &self.stmts[i].src.stmt));
        let mut classes: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for (n, r) in &reps {
            classes.entry(r.clone()).or_default().insert(n.clone());
        }
        let joined = reps.iter().filter_map(|(n, r)| classes.get(r).map(|c| (n.clone(), c.clone()))).collect();
        (us, es, joined)
    }

    /// Why a statement text is not in strand `e`'s view: the statement retracted or its entry out of view, or an
    /// exclusion.
    fn why_gone(&self, e: &str, text: &str) -> String {
        let chain = self.chain(e);
        let held: Vec<&CStmt> = self.stmts.iter().filter(|s| s.src.text == text && chain.contains(&s.cont)).collect();
        if let Some(s) = held.iter().find(|s| s.retracted.is_none() && !self.status(s.owner).in_view()) {
            return format!("entry {} that states it there is {}", s.owner, self.status(s.owner).word());
        }
        if let Some(k) = held.iter().find_map(|s| s.retracted) {
            return format!("entry {k} retracted it");
        }
        if !held.is_empty() {
            return format!("it is excluded from {e}");
        }
        "it is not stated there".into()
    }

    /// Whether entry `o` has content in some continuity, all of it in retired ones, and no telling rule.
    fn all_retired(&self, o: u32) -> bool {
        let conts: Vec<&str> = self
            .stmts
            .iter()
            .filter(|s| s.owner == o)
            .map(|s| s.cont.as_str())
            .chain(self.excludes.iter().filter(|e| e.owner == o).map(|e| e.cont.as_str()))
            .chain(self.claimsets.iter().filter(|e| e.owner == o).map(|e| e.cont.as_str()))
            .chain(self.expects.iter().filter(|e| e.owner == o).map(|e| e.cont.as_str()))
            .chain(self.proofs.iter().filter(|e| e.owner == o).map(|e| e.cont.as_str()))
            .chain(self.proposals.iter().filter(|e| e.owner == o).map(|e| e.cont.as_str()))
            .chain(self.conts.iter().filter(|e| e.owner == o).map(|e| e.name.as_str()))
            .collect();
        !conts.is_empty() && conts.iter().all(|c| self.retired(c)) && !self.tellings.iter().any(|t| t.owner == o)
    }
}

/// The views of a canon's evaluated continuities (`Canon::index`).
#[derive(Clone, Debug, Default)]
pub struct Index {
    pub views: BTreeMap<String, BTreeSet<usize>>,
}

impl Index {
    /// The statements of a continuity's view (empty for one that is retired or does not exist).
    pub fn view(&self, cont: &str) -> impl Iterator<Item = usize> + '_ {
        self.views.get(cont).into_iter().flatten().copied()
    }
    /// The continuities whose view contains statement `i`.
    pub fn holding(&self, i: usize) -> impl Iterator<Item = &str> + '_ {
        self.views.iter().filter(move |(_, v)| v.contains(&i)).map(|(c, _)| c.as_str())
    }
}

/// What a view declares (`Canon::declarations`): unknowns and choices with their declarations' texts, entities, and
/// the class of every name that `same` joins with another.
type Decls = (BTreeMap<String, String>, BTreeSet<String>, BTreeMap<String, BTreeSet<String>>);

/// Whether a statement may be placed in a continuity (spec 3): global statements only in trunk, and no constraint
/// named like an expectation.
fn placeable(cont: &str, src: &Src, probs: &mut Vec<Problem>) -> bool {
    let global = matches!(src.stmt, Stmt::Sort(_) | Stmt::Pred(..) | Stmt::Rule(..) | Stmt::Constraint(..) | Stmt::Unreachable(..));
    if global && cont != "trunk" {
        probs.push(problem(src.line, "sorts, predicates, rules, constraints and unreachable statements belong in trunk"));
        return false;
    }
    if let Stmt::Fact(a) = &src.stmt {
        if SYSTEM_FACTS.contains(&a.pred.as_str()) {
            probs.push(problem(
                src.line,
                format!("{} facts are the system's: each continuity's view states its own and its ancestors'", a.pred),
            ));
            return false;
        }
    }
    if let Stmt::Constraint(name, ..) | Stmt::Unreachable(name, ..) = &src.stmt {
        if name.starts_with("expect_") {
            probs.push(problem(src.line, "constraint names starting with expect_ are reserved for expectations"));
            return false;
        }
    }
    true
}
