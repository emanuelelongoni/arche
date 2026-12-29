import unittest
from types import SimpleNamespace
from unittest.mock import patch
import sol_work as s
from map_lanes import lane


class Lanes(unittest.TestCase):
    def test_select(self):
        kinds = dict(a="example", b="proof", c="proof", d="solution", e="witness", f="statement")
        tree = SimpleNamespace(atoms=kinds, read=lambda x: "kind: " + x, files=[])
        lib = SimpleNamespace(ours={"atom:b"}, here=["example", "solution", "witness", "claims"], base=tree)
        rows = [((0, False, 0), tree, "main", "atom:" + key, ("T", ""), key, 0) for key in kinds]
        def scan(lib, busy, dealt, everything):
            assert everything
            return [r for r in rows if r[3] not in busy]
        with patch.object(s.w, "uncertified", scan):
            self.assertEqual(s.select("atoms", lib, [])["units"], ["atom:a", "atom:d", "atom:e"])
            self.assertEqual(s.select("proofs", lib, [])["units"], ["atom:b"])
            self.assertIsNone(s.select("claims", lib, []))
            held = dict(name="Other", comment=1, kind="certify", state="done", units=["atom:b"])
            self.assertIsNone(s.select("proofs", lib, [held]))
            self.assertEqual(s.lane_of(lib, (0, tree, "", "file:library/drills/example.yaml")), "claims")
            lib.here = []
            self.assertIsNone(s.select("atoms", lib, []))
            self.assertIsNone(s.lane_of(lib, (0, tree, "", "file:library/drills/example.yaml")))

    def next_with(self, lane, claims):
        tree = SimpleNamespace(atoms={"old": "example", "new": "solution"},
                               read=lambda x: "kind: " + x, files=[])
        lib = SimpleNamespace(ours=set(), here=["example", "solution"], base=tree)
        rows = [((0, False, 0), tree, "main", "atom:" + key, ("T", ""), key, 0) for key in tree.atoms]

        def scan(library, busy, dealt, everything):
            return [r for r in rows if r[3] not in busy]

        def run(args):
            self.assertEqual(args, ["next", "certify"])
            return s.w.choose("certify", claims, lib, {}, None, None)

        with patch("sys.argv", ["sol_work.py", "next", lane]), patch.object(s.w, "uncertified", scan), \
                patch.object(s.w, "main", run), patch.object(s.w.astra, "NAME", "Sol"):
            return s.main()

    def working(self, **fields):
        return dict(name="Old", kind="certify", sol_lane="atoms", state="working", units=["atom:old"],
                    comment=42, at=s.w.now().isoformat()) | fields

    def test_astra_followup_reserves_the_ids_but_leaves_the_lane_open(self):
        for number in (2, 3):
            old = self.working(comment=41, state="done", turn=s.w.ASTRA)
            followup = self.working(round=number, after=41)
            self.assertEqual(self.next_with("atoms", [old, followup])["units"], ["atom:new"])

    def test_first_round_still_excludes_a_second_worker(self):
        for fields in ({}, {"round": 1}):
            with self.assertRaisesRegex(SystemExit, "Busy: Old"):
                self.next_with("atoms", [self.working(**fields)])

    def test_followup_cannot_be_saved_or_finished_by_sol(self):
        for action,args in [("save", []), ("finish", ["--report", "unused"])]:
            with patch("sys.argv", ["sol_work.py", action, "Old", *args]), \
                    patch.object(s.w, "held", return_value=self.working(round=2)), \
                    patch.object(s.w.astra, "NAME", "Sol"), patch.object(s.w, "main") as main:
                with self.assertRaisesRegex(SystemExit, "Not a live first-round"):
                    s.main()
                main.assert_not_called()

    def test_map(self):
        self.assertEqual(lane("a/x.grp.a.yaml"), lane("a/x.grp.a.solution.yaml"))
        self.assertEqual([lane(f"library/atoms/a/{k}.theorem.yaml") for k in ("grp", "ana", "logic")],
                         ["groups", "other", "other"])


if __name__ == "__main__":
    unittest.main()
