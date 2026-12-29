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

    def test_map(self):
        self.assertEqual(lane("a/x.grp.a.yaml"), lane("a/x.grp.a.solution.yaml"))
        self.assertEqual([lane(f"library/atoms/a/{k}.theorem.yaml") for k in ("grp", "ana", "logic")],
                         ["groups", "other", "other"])


if __name__ == "__main__":
    unittest.main()
