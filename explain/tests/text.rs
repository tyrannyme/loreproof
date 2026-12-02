//! The text helpers that left the kernel: canonical statement text, alias classes.
use loreproof_explain::text::{aliases, stmt};
use loreproof_kernel::load;
use loreproof_kernel::syntax::parse_view;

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
    let text: Vec<String> = stmts.iter().map(|l| stmt(&l.stmt)).collect();
    assert_eq!(text, want);
    let again = parse_view("t", text.join("\n").as_bytes()).unwrap();
    assert!(stmts.iter().zip(&again).all(|(a, b)| a.stmt == b.stmt));
}

#[test]
fn alias_classes() {
    let src = "sort s. sort t. entity m : s. entity b : s. entity z : s. entity a : s. entity q : t.\n\
               same z = m. same m = b. same a = a. pred p(s).";
    let v = load(&[("t".into(), src.as_bytes().to_vec())]).unwrap();
    assert_eq!(aliases(&v), [["b", "m", "z"]]);
    assert!(aliases(&load(&[("t".into(), b"sort s. entity a : s. same a = a.".to_vec())]).unwrap()).is_empty());
}
