//! What canon leaves open (system spec 5, items 3 to 6), in one place: the kinds of open term and their markings, and
//! what each requires. Kernel 1.2 knows unknowns with one marking, `sealed`. Kernel 1.3 adds universal *choices* and the
//! markings `undecided` and `unknowable`; they plug in here: `Marking` gains the two markings (with their words and the
//! class their declaration needs), and an open term's kind gains `Choice`. The users are:
//! - `authority` (spec 7): the class a declaration needs (`Marking::declaration`), and which unknowns are protected;
//! - `inspect::unknowns`: the marking's word;
//! - the read commands (`bounds`, `query`, `claims`): every open term, unknown or choice, takes all its values, and
//!   what is left out names the open terms it hangs on, which a choice will join without further change.
use crate::authority::Class;
use loreproof_kernel::check::Unknown;
use loreproof_kernel::syntax::Stmt;

/// Why an unknown is unknown (spec 5, item 4).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Marking {
    /// A value nobody recorded.
    Unmarked,
    /// Left open on purpose, for now: only the owner may settle it.
    Sealed,
}

impl Marking {
    /// The marking of a resolved unknown.
    pub fn of(u: &Unknown) -> Marking {
        if u.sealed {
            Marking::Sealed
        } else {
            Marking::Unmarked
        }
    }
    /// The name and marking of an unknown declaration.
    pub fn of_stmt(s: &Stmt) -> Option<(&str, Marking)> {
        match s {
            Stmt::Unknown(u, _, _, sealed) => Some((u.as_str(), if *sealed { Marking::Sealed } else { Marking::Unmarked })),
            _ => None,
        }
    }
    /// The word shown after a declaration (empty when unmarked).
    pub fn word(self) -> &'static str {
        match self {
            Marking::Unmarked => "",
            Marking::Sealed => "sealed",
        }
    }
    /// Whether touching an unknown with this marking needs more than class A (spec 7).
    pub fn protected(self) -> bool {
        self != Marking::Unmarked
    }
    /// The class a declaration with this marking needs, and why (spec 7).
    pub fn declaration(self, u: &str) -> (Class, String) {
        match self {
            Marking::Unmarked => (Class::A, "unsealed unknown".into()),
            Marking::Sealed => (Class::B, format!("sealed unknown {u}")),
        }
    }
}
