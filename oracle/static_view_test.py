"""Apply kernel §2.7 to declarations assembled without parsing."""

from dataclasses import replace
import unittest

from ref_lpk import Atom, Declaration, Guard, KernelError, Literal, Location, Offset, Rule, build_view, evaluate


HERE = Location("<test>", 1)


def declaration(kind, name, value):
    return Declaration(kind, name, value, HERE)


class StaticViewTests(unittest.TestCase):
    def test_programmatic_declarations(self):
        predicate = declaration("pred", "p", (("int",), False))
        other = declaration("pred", "q", (("int",), False))
        unknown = declaration("unknown", "?u", ("int", (0, 1), None))
        positive = Literal(Atom("p", ("X",)))
        rule = Rule(Atom("q", ("X",)), (positive,), HERE)
        base = [predicate, other, unknown]
        for item, code in (
            (declaration("pred", "not", ((), False)), "parse"),
            (declaration("fact", "p", Atom("p", ("X",))), "parse"),
            (declaration("fact", "p", Atom("p", ("_",))), "parse"),
            (declaration("fact", "p", Atom("p", (2**63,))), "overflow"),
            (declaration("closed", "", Atom("p", (Offset("?u", 0),))), "parse"),
            (declaration("unknown", "?s", ("person", (), None)), "parse"),
            (declaration("unknown", "?a", ("int", (2, 1), None)), "type"),
            (declaration("choice", "?c", ("int", (0, 1), "sealed")), "parse"),
            (declaration("rule", "q", replace(rule, body=())), "parse"),
            (declaration("rule", "q", replace(rule, head=Atom("q", ("_",)))), "parse"),
            (declaration("rule", "q", replace(rule, head=Atom("q", ("?u",)))), "parse"),
            (declaration("rule", "q", replace(rule, body=(Literal(Atom("p", ("?u",))),))), "parse"),
            (declaration("rule", "p", Rule(Atom("p", (1,)), (Literal(Atom("p", (1,)), True),), HERE)),
             "unstratified"),
            (declaration("constraint", "c", replace(rule, head=Atom("c", (1,)))), "parse"),
            (declaration("unreachable", "u", replace(rule, head=Atom("u", ("X", "X")))), "type"),
        ):
            with self.subTest(item=item):
                with self.assertRaises(KernelError) as caught:
                    build_view([*base, item])
                self.assertEqual(caught.exception.code, code)

    def test_programmatic_guard_shape(self):
        for side in ((), ((-1, 1),), ((1, 1), (2, 3)), ((1, 1), (1, -3)), ((1, Offset("?u", 0)),)):
            with self.subTest(side=side):
                rule = Rule(Atom("c", ()), (Guard(side, "=", ((1, 1),)),), HERE)
                with self.assertRaises(KernelError) as caught:
                    build_view([declaration("constraint", "c", rule)])
                self.assertEqual(caught.exception.code, "parse")

    def test_checked_view_is_read_only(self):
        predicate = declaration("pred", "p", (("int",), False))
        atom = Atom("p", (1,))
        view = build_view(iter((predicate, declaration("fact", "p", atom))))
        self.assertEqual(evaluate(view, {}), ({atom}, set(), set()))
        with self.assertRaises(TypeError):
            view.predicates["p"] = ()
        self.assertIsInstance(view.facts, frozenset)


if __name__ == "__main__":
    unittest.main()
