//! What canon leaves open (system spec 5, items 3 to 6), in one place: the kinds of open term (kernel 1.3: unknowns,
//! with at most one marking, and universal choices), and what each requires. The users are:
//! - `authority` (spec 7): the class a declaration needs (`Marking::declaration`), which unknowns are protected, and
//!   what settling one requires (`Marking::settling`);
//! - `inspect::unknowns`: the marking's word;
//! - the read commands (`bounds`, `query`, `claims`): every open term, unknown or choice, takes all its values, and
//!   what is left out names the open terms it hangs on (`hangs_text`, which says which are choices);
//! - the witness search, which never looks for a value of a choice (`is_choice`).
use crate::authority::Class;
use loreproof_kernel::check::{Symbol, View};
use loreproof_kernel::syntax::{Kind, Marking as KMarking, Stmt};

/// What a `?name` is (spec 5, items 3 to 5): an unknown and why it is unknown, or a choice.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Marking {
    /// A value nobody recorded.
    Unmarked,
    /// Nobody has decided yet: an invitation; a steward may approve settling it.
    Undecided,
    /// Left open on purpose, for now: only the owner may settle it.
    Sealed,
    /// Canon must never state it: settling it is rejected at every class.
    Unknowable,
    /// Not unknown but chosen: every constraint must hold for every value (kernel spec 3.5).
    Choice,
}

/// What settling an unknown with a marking requires (spec 7).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Settle {
    /// Nothing beyond what the statements need anyway.
    Free,
    /// At least this class.
    Class(Class),
    /// Rejected at every class.
    Never,
}

impl Marking {
    /// The marking of a kind as the kernel records it.
    pub fn of_kind(k: Kind) -> Marking {
        match k {
            Kind::Choice => Marking::Choice,
            Kind::Unknown(None) => Marking::Unmarked,
            Kind::Unknown(Some(KMarking::Undecided)) => Marking::Undecided,
            Kind::Unknown(Some(KMarking::Sealed)) => Marking::Sealed,
            Kind::Unknown(Some(KMarking::Unknowable)) => Marking::Unknowable,
        }
    }
    /// The marking of a resolved symbol.
    pub fn of(u: &Symbol) -> Marking {
        Marking::of_kind(u.kind)
    }
    /// The name and marking of an unknown or choice declaration.
    pub fn of_stmt(s: &Stmt) -> Option<(&str, Marking)> {
        match s {
            Stmt::Symbol(u, _, _, k) => Some((u.as_str(), Marking::of_kind(*k))),
            _ => None,
        }
    }
    /// The word shown after a declaration (empty when unmarked).
    pub fn word(self) -> &'static str {
        match self {
            Marking::Unmarked => "",
            Marking::Undecided => "undecided",
            Marking::Sealed => "sealed",
            Marking::Unknowable => "unknowable",
            Marking::Choice => "choice",
        }
    }
    pub fn is_choice(self) -> bool {
        self == Marking::Choice
    }
    /// Whether a fact that mentions it needs more than class A (spec 7): sealed and unknowable unknowns. They are also
    /// the deliberate mysteries whose candidates the gate tracks and tests exhaustively (spec 5, item 6; spec 8).
    pub fn protected(self) -> bool {
        matches!(self, Marking::Sealed | Marking::Unknowable)
    }
    /// The class a declaration with this marking needs, and why (spec 7).
    pub fn declaration(self, u: &str) -> (Class, String) {
        match self {
            Marking::Unmarked => (Class::A, "unmarked unknown".into()),
            Marking::Choice => (Class::A, format!("choice {u}")),
            m => (Class::B, format!("{} unknown {u}", m.word())),
        }
    }
    /// What settling an unknown with this marking requires (spec 5, item 4; spec 7).
    pub fn settling(self) -> Settle {
        match self {
            Marking::Unmarked | Marking::Choice => Settle::Free,
            Marking::Undecided => Settle::Class(Class::B),
            Marking::Sealed => Settle::Class(Class::C),
            Marking::Unknowable => Settle::Never,
        }
    }
}

/// Whether symbol `k` of a view is a choice.
pub fn is_choice(view: &View, k: usize) -> bool {
    Marking::of(&view.syms[k]).is_choice()
}

/// The unknowns of a view (not its choices), as indices into `View::syms`.
pub fn unknowns(view: &View) -> impl Iterator<Item = usize> + '_ {
    (0..view.syms.len()).filter(|&k| !is_choice(view, k))
}

/// What a read or a report hangs on, in words: the unknowns by name, then the choices, which are said to be choices
/// (`?t and ?c, a choice`); `choice` says which names are choices.
pub fn hangs_words(names: &[String], choice: &dyn Fn(&str) -> bool) -> String {
    let (choices, unknowns): (Vec<&String>, Vec<&String>) = names.iter().partition(|n| choice(n));
    let join = |xs: &[&String]| xs.iter().map(|s| s.as_str()).collect::<Vec<_>>().join(", ");
    let ch = match choices.len() {
        0 => String::new(),
        1 => format!("{}, a choice", choices[0]),
        _ => format!("{}, choices", join(&choices)),
    };
    match (unknowns.is_empty(), ch.is_empty()) {
        (_, true) => join(&unknowns),
        (true, false) => ch,
        (false, false) => format!("{} and {ch}", join(&unknowns)),
    }
}
