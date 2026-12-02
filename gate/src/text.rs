//! The canonical text of statements as written (kernel spec 5.1), which the kernel no longer prints: the printer is
//! the explainer's (`loreproof_explain::text`), and this trait lets the gate call it as a method.
use loreproof_kernel::syntax::{Atom, Lit, Stmt, Term};

pub trait Text {
    fn text(&self) -> String;
}

impl Text for Atom {
    fn text(&self) -> String {
        loreproof_explain::text::atom(self)
    }
}

impl Text for Term {
    fn text(&self) -> String {
        loreproof_explain::text::term(self)
    }
}

impl Text for Stmt {
    fn text(&self) -> String {
        loreproof_explain::text::stmt(self)
    }
}

impl Text for Lit {
    fn text(&self) -> String {
        loreproof_explain::text::lit(self)
    }
}
