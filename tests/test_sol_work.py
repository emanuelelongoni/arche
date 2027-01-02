import unittest
from types import SimpleNamespace
from unittest.mock import patch
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent.parent / "tools"))
import sol_work as s  # noqa: E402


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

        def run(kind, wait, selector):
            self.assertEqual(kind, "certify")
            return selector(lib, claims)

        with patch("sys.argv", ["sol_work.py", "next", lane]), patch.object(s.w, "uncertified", scan), \
                patch.object(s.w, "next_piece", run), patch.object(s.w.astra, "NAME", "Sol"):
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


class ReturnedFile(unittest.TestCase):
    path = "library/developments/dev.ana.pieces.mesh.paper-lantern/mathematics.yaml"
    drills = "library/drills/dev.ana.pieces.mesh.paper-lantern.yaml"
    stem = "ClaimsDevAnaPiecesMeshPaperLantern"
    start = "claude/project-thread-9h6jt5"
    source = "43ad329aafe914ab140e4d14f97e7c1ebc9ff4d5"
    head = "40bd5276a078a92cbb142ade4b7f4460c3647b69"
    discussion = "https://github.com/emanuelelongoni/arche/pull/2753#issuecomment-"

    def setUp(self):
        w = s.w
        unit = "file:" + self.path
        first = dict(name=self.stem + "1", kind="certify", units=[unit], start=self.start, state="back",
                     comment=8135286474, place=2753, turn=w.ASTRA, said=self.discussion + "8143736726",
                     left=[self.path + "#m5"])
        last = dict(first, comment=8143844609, after=first["comment"], round=2, turn=w.CLOSED,
                    left=[], said=self.discussion + "8144047251")
        drills = dict(first, name=self.stem + "2", units=["file:" + self.drills], place=2765,
                      comment=8135886460, state="done", turn=w.CLOSED, left=[],
                      said="https://github.com/emanuelelongoni/arche/pull/2765#issuecomment-8143783199")
        self.claims = w.Claims([first, last, drills])
        self.files = {self.path: "".join(f"- id: m{i}\n  lean:\n    status: {'open' if i == 5 else 'certified'}\n"
                                         for i in range(1, 7)), self.drills: "".join(
                         f"- id: dev.ana.pieces.mesh.paper-lantern/{i}\n  lean:\n    status: certified\n"
                         for i in ("steep-plane", "which-families", "few-points", "price", "why-enough"))}
        tree = SimpleNamespace(sha=self.source, files=self.files, read=self.files.__getitem__, atoms={})
        base = SimpleNamespace(files={}, atoms={})
        self.lib = SimpleNamespace(main=base, base=base, pulls=[(2698, self.start, tree, [])], last=[],
                                   changed={self.start: self.files}, offers=lambda _: True, here=["claims"])
        self.args = SimpleNamespace(comment=last["comment"], source=2698, source_sha=self.source,
                                    head=self.head, rejection=8148556380)
        branch = w.branch_of(first["name"])
        self.heads = {branch: self.head, self.start: self.source}
        repo = dict(full_name=w.astra.REPO)
        self.responses = {
            "pulls/2698": dict(state="open", draft=False, head=dict(repo=repo, ref=self.start, sha=self.source)),
            "pulls/2753": dict(state="closed", merged=False, head=dict(repo=repo, ref=branch, sha=self.head),
                               base=dict(ref=self.start)),
            "issues/comments/8148556380": dict(html_url=self.discussion + "8148556380", author_association="OWNER",
                                              body=f"`{self.path}#m5` declined"),
        }
        self.manifest = "".join(f"{self.path}#m{i} | file | decl | scope\n" for i in range(1, 7))

        def git(*args):
            if args[0] == "for-each-ref":
                return ""
            if args[0] == "ls-remote":
                return "".join(f"{sha}\trefs/heads/{ref}\n" for ref, sha in self.heads.items()
                               if sha)
            self.assertEqual(args, ("rev-parse", "--verify", "origin/" + self.start))
            return self.source

        def get(path):  # Any write, including a claim later withdrawn, fails the test.
            return [] if path.startswith("pulls?state=all") else self.responses[path]

        def shown(ref):
            return None if ref.startswith("origin/") else self.manifest

        for name, func in (("gh", get), ("git", git), ("shown", shown)):
            mock = patch.object(w.astra, name, func)
            mock.start()
            self.addCleanup(mock.stop)

    def reclaim(self):
        claim = s.w.returned_file(self.lib, self.claims, self.args)
        s.w.certificate_identity(claim, self.lib, self.claims)
        return claim

    def test_returned_delivery_and_separate_drills(self):
        self.assertIsNone(s.select("claims", self.lib, self.claims))
        self.assertIsNone(s.w.to_certify(self.lib, self.claims))
        claim = self.reclaim()
        self.assertEqual(claim["only"], ["m5"])
        self.assertEqual(claim["name"], self.stem + "3")
        self.assertEqual(claim["units"], ["file:" + self.path])
        self.assertEqual(claim["rejected"]["comment"], self.args.comment)
        self.assertEqual(claim["rejected"]["said"], self.claims[1]["said"])
        self.assertEqual(claim["rejected"]["head"], self.head)
        self.assertFalse({"after", "place", "said", "sol_lane"} & claim.keys())
        self.assertFalse(s.w.certificate_conflict(claim, self.claims))
        another = "library/pages/z.yaml"
        self.assertEqual(len(s.w.entries(self.files[self.drills], "certified")), 5)
        self.files[another] = "- id: z\n  lean:\n    status: open\n"
        self.assertEqual(s.select("claims", self.lib, self.claims)["units"], ["file:" + another])
        self.assertEqual(s.w.entries(self.files[self.path], "certified"), ["m1", "m2", "m3", "m4", "m6"])

    def test_unstarted_return_and_independent_name_collisions(self):
        old = self.claims[0]
        self.claims[:] = [{k: old[k] for k in ("comment", "name", "state", "kind", "units", "start")}]
        claim = s.select("claims", self.lib, self.claims)
        self.assertEqual(claim["units"], old["units"])
        self.assertEqual(claim["name"], self.stem + "2")
        self.heads[s.w.branch_of(claim["name"])] = self.head
        self.files[f"{s.w.FOLDER}/{self.stem}3/file"] = ""
        closed = s.w.branch_of(self.stem + "4")
        with patch.object(s.w.astra, "gh", lambda p: [dict(head=dict(ref=closed))] if closed in p else []):
            s.w.certificate_identity(claim, self.lib, self.claims)
        self.assertEqual(claim["name"], self.stem + "5")

    def test_ambiguous_evidence_stops_before_post(self):
        for target, change in [(self.heads, {s.w.branch_of(self.stem + "1"): sha}) for sha in ("", "b" * 40)] + [
                (self.heads, {self.start: "b" * 40}), (self.responses["pulls/2753"], {"merged": True}),
                (self.responses["issues/comments/8148556380"], {"body": "unclear"}),
                (self.claims[1], {"pending": {"phase": "report"}}),
                (self.files, {self.path: self.files[self.path] * 2}),
                (self.files, {self.path: self.files[self.path].replace("open", "certified")})]:
            with self.subTest(change=change), patch.dict(target, change), self.assertRaises(SystemExit):
                self.reclaim()
        self.manifest = ""
        with self.assertRaises(SystemExit):
            self.reclaim()

    def test_recheck_ownership_before_post(self):
        claim = self.reclaim()
        with patch.object(s.w, "board", return_value=self.claims):
            with patch.dict(self.claims[1], said="changed"):
                self.assertFalse(s.w.take(claim))
            self.claims.append(dict(claim, state="working", comment=9999999999, at=s.w.now().isoformat()))
            self.assertFalse(s.w.take(claim))

    def test_explicit_route_respects_pause_and_stops_before_claim_if_branch_disappears(self):
        w = s.w
        command = ["reclaim", str(self.args.comment), "--source", "2698", "--source-sha", self.source,
                   "--head", self.head, "--rejection", str(self.args.rejection)]
        with patch.object(w, "refresh"), patch.object(w, "plan", return_value={"skip": []}), \
                patch.object(w, "Library", return_value=self.lib), patch.object(w, "may_push", return_value=""), \
                patch.object(w, "board", return_value=self.claims), patch.object(w, "work") as work, \
                patch.object(w, "take", side_effect=AssertionError("unexpected claim")):
            work.return_value.exists.return_value = False
            self.claims.paused = True
            with self.assertRaisesRegex(SystemExit, "paused"):
                w.main(command)
            self.claims.paused = False
            del self.heads[w.branch_of(self.stem + "1")]
            with self.assertRaisesRegex(SystemExit, "branch missing"):
                w.main(command)
