//! The canon: every statement with the entry that owns it, continuities, exclusions, retractions, claim sets,
//! expectations and proofs (system spec 2, 3, 4), and the kernel input files of a continuity's view.
use crate::contrib::{Contribution, Expect, Section, Src, Standing};
use loreproof_kernel::check::{self, View};
use loreproof_kernel::syntax::{self, Atom, Lit, Located, Pos, Stmt, Term};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::{Arc, OnceLock};

/// The system prelude (spec 4).
pub const PRELUDE: [&str; 2] = ["sort claimset.", "pred claimset(claimset)."];

/// A contribution's status (spec 2).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize, PartialOrd, Ord)]
#[serde(rename_all = "lowercase")]
pub enum Status {
    Active,
    Stale,
    Quarantined,
    Superseded,
}

impl Status {
    pub fn word(self) -> &'static str {
        match self {
            Status::Active => "active",
            Status::Stale => "stale",
            Status::Quarantined => "quarantined",
            Status::Superseded => "superseded",
        }
    }
    /// Whether the contribution's statements are in views (spec 4).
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
    pub facts: Vec<Src>,
}

#[derive(Clone, Debug)]
pub struct Exp {
    pub owner: u32,
    pub cont: String,
    pub index: usize,
    pub item: Expect,
}

impl Exp {
    /// The constraint name the expectation compiles to (spec 4).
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
}

#[derive(Clone, Debug)]
pub struct Cont {
    pub name: String,
    pub parent: Option<String>,
    pub owner: u32,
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

#[derive(Clone, Debug, Default)]
pub struct Canon {
    pub entries: Vec<Entry>,
    pub conts: Vec<Cont>,
    pub stmts: Vec<CStmt>,
    pub excludes: Vec<Excl>,
    pub claimsets: Vec<ClaimSet>,
    pub expects: Vec<Exp>,
    pub proofs: Vec<ProofFile>,
    /// Stored witness per continuity: unknown -> value text.
    pub witness: BTreeMap<String, BTreeMap<String, String>>,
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
}

/// The kernel's built-in statements (kernel spec 2.5), parsed once.
pub fn builtin() -> &'static [Located] {
    static B: OnceLock<Vec<Located>> = OnceLock::new();
    B.get_or_init(|| syntax::parse_view("<builtin>", check::PRELUDE.as_bytes()).expect("the kernel prelude parses"))
}

/// Statically checks statements (after the kernel's built-ins) into a view: `loreproof_kernel::load` without parsing.
pub fn kernel_view(stmts: impl IntoIterator<Item = Located>) -> Result<View, loreproof_kernel::Error> {
    let mut all = builtin().to_vec();
    let n = all.len();
    all.extend(stmts);
    check::check(all, n)
}

impl Built {
    /// Appends one statement to a pseudo-file.
    fn add(&mut self, file: &str, stmt: Stmt, o: Origin) {
        let (name, lines) = self.files.entry(file.to_string()).or_insert_with(|| (Arc::from(file), vec![]));
        lines.push(o);
        let at = Pos { file: name.clone(), line: lines.len() };
        if let Stmt::Fact(a) = &stmt {
            self.facts.entry(a.to_string()).or_default().push(o);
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
    /// The kernel view of these statements; they are moved into it, so this is done once (the origins stay).
    pub fn view(&mut self) -> Result<View, loreproof_kernel::Error> {
        kernel_view(std::mem::take(&mut self.stmts))
    }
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
    /// Continuity names, parents before children.
    pub fn cont_names(&self) -> Vec<String> {
        self.conts.iter().map(|c| c.name.clone()).collect()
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

    /// Statements in a continuity's view: indices into `stmts`.
    pub fn stmts_in(&self, cont: &str) -> Vec<usize> {
        let chain = self.chain(cont);
        let ex = self.exclusions(&chain);
        (0..self.stmts.len())
            .filter(|&i| {
                let s = &self.stmts[i];
                let Some(h) = chain.iter().position(|c| *c == s.cont) else { return false };
                s.retracted.is_none()
                    && self.status(s.owner).in_view()
                    && !(matches!(s.src.stmt, Stmt::Fact(_)) && Self::excluded(&ex, h, &s.src.text))
            })
            .collect()
    }

    /// Builds the statements of `cont`'s view; with `expectations`, the expectations of that continuity's active and
    /// stale contributions are compiled in (except those in `skip`).
    pub fn build(&self, cont: &str, expectations: bool, skip: &BTreeSet<usize>) -> Built {
        let mut b = Built::default();
        for p in PRELUDE {
            for l in syntax::parse_view("system", p.as_bytes()).expect("the system prelude parses") {
                b.add("system", l.stmt, Origin::System);
            }
        }
        for i in self.claimsets_in(cont) {
            let n = &self.claimsets[i].name;
            b.add("system", Stmt::Entity(n.clone(), "claimset".into()), Origin::Claim(i));
            b.add("system", Stmt::Fact(Atom { pred: "claimset".into(), args: vec![Term::Ent(n.clone())] }), Origin::Claim(i));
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
            .filter(|s| matches!(s.src.stmt, Stmt::Rule(..) | Stmt::Constraint(..)))
            .map(|s| s.src.text.as_str())
            .collect();
        v.sort();
        v.join("\n")
    }

    /// Applies the structure of contribution `n` (spec 3): continuities, supersession, retractions, additions,
    /// exclusions, claim sets, expectations and proofs. Statuses other than supersession are not touched.
    pub fn apply(&mut self, n: u32, author: &str, c: &Contribution) -> Result<(), Vec<Problem>> {
        let mut probs = vec![];
        self.entries.push(Entry { n, contrib: c.clone(), author: author.to_string(), status: Status::Active });
        // Continuities first, so that later sections may use them whatever their order.
        for s in &c.sections {
            if let Section::Continuity { name, parent, line } = s {
                if self.cont(name).is_some() {
                    probs.push(problem(*line, format!("continuity {name} already exists")));
                } else if self.cont(parent).is_none() {
                    probs.push(problem(*line, format!("parent continuity {parent} does not exist")));
                } else {
                    self.conts.push(Cont { name: name.clone(), parent: Some(parent.clone()), owner: n });
                }
            }
        }
        let known = |me: &Canon, cont: &str, line: usize, probs: &mut Vec<Problem>| {
            let ok = me.cont(cont).is_some();
            if !ok {
                probs.push(problem(line, format!("continuity {cont} does not exist")));
            }
            ok
        };
        // Supersession and retractions act on the canon as it was before this contribution.
        for s in &c.sections {
            match s {
                Section::Supersedes { entry, line } => {
                    if *entry >= n {
                        probs.push(problem(*line, format!("entry {entry} does not exist yet")));
                    } else if self.status(*entry) == Status::Superseded {
                        probs.push(problem(*line, format!("entry {entry} is already superseded")));
                    } else {
                        for st in self.stmts.iter_mut().filter(|st| st.owner == *entry && st.retracted.is_none()) {
                            st.retracted = Some(n);
                        }
                        self.entries[*entry as usize - 1].status = Status::Superseded;
                    }
                }
                Section::Retract { cont, stmts, .. } => {
                    for src in stmts {
                        if PRELUDE.contains(&src.text.as_str()) {
                            probs.push(problem(src.line, "this statement is part of the system prelude, which no contribution can change"));
                            continue;
                        }
                        let mut hit = false;
                        for st in self.stmts.iter_mut() {
                            if st.cont == *cont && st.src.text == src.text && st.retracted.is_none() && st.owner < n {
                                st.retracted = Some(n);
                                hit = true;
                            }
                        }
                        if !hit {
                            probs.push(problem(src.line, format!("nothing to retract: {} is not a statement of {cont}", src.text)));
                        }
                    }
                }
                _ => {}
            }
        }
        let mut new_sets = vec![];
        let mut index = 0;
        for s in &c.sections {
            match s {
                Section::In { cont, stmts, excludes, line } => {
                    if !known(self, cont, *line, &mut probs) {
                        continue;
                    }
                    for src in stmts {
                        let global = matches!(src.stmt, Stmt::Sort(_) | Stmt::Pred(..) | Stmt::Rule(..) | Stmt::Constraint(..));
                        if global && cont != "trunk" {
                            probs.push(problem(src.line, "sorts, predicates, rules and constraints belong in trunk"));
                            continue;
                        }
                        if let Stmt::Constraint(name, ..) = &src.stmt {
                            if name.starts_with("expect_") {
                                probs.push(problem(src.line, "constraint names starting with expect_ are reserved for expectations"));
                                continue;
                            }
                        }
                        self.stmts.push(CStmt { owner: n, cont: cont.clone(), src: src.clone(), retracted: None });
                    }
                    for src in excludes {
                        self.excludes.push(Excl { owner: n, cont: cont.clone(), src: src.clone() });
                    }
                }
                Section::Claims { set, cont, standing, entities, facts, line } => {
                    if !known(self, cont, *line, &mut probs) {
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
                        facts: facts.clone(),
                    });
                }
                Section::Expect { cont, items, line } => {
                    if !known(self, cont, *line, &mut probs) {
                        continue;
                    }
                    for it in items {
                        index += 1;
                        self.expects.push(Exp { owner: n, cont: cont.clone(), index, item: it.clone() });
                    }
                }
                Section::Proof { cont, text, goals, line } => {
                    if known(self, cont, *line, &mut probs) {
                        self.proofs.push(ProofFile { owner: n, cont: cont.clone(), text: text.clone(), goals: goals.clone() });
                    }
                }
                Section::Witness { cont, line, .. } => {
                    known(self, cont, *line, &mut probs);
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
        if probs.is_empty() {
            Ok(())
        } else {
            Err(probs)
        }
    }
}
