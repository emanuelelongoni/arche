"""Small, local Git histories. No candidate file is executed."""
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import astra  # noqa: E402
import astra_packet as packets  # noqa: E402
import astra_work as work  # noqa: E402


@pytest.fixture
def save(tmp_path, monkeypatch):
    monkeypatch.setattr(astra, "ROOT", tmp_path)
    monkeypatch.setattr(astra, "blobs", [])
    astra.blob.cache_clear()

    def git(*args):
        return subprocess.check_output(["git", "-C", str(tmp_path), *args], text=True).strip()

    git("init", "-q")

    def snapshot(files):
        for path, data in files.items():
            dest = tmp_path / path
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_text(data)
        git("add", ".")
        git("-c", "user.name=Test", "-c", "user.email=t@example.org", "commit", "-qm", "snapshot")
        return git("rev-parse", "HEAD")

    return snapshot


READ = {"id": "a", "unit": "reading:dev.a"}
BASE = "library/developments/dev.a"
DRILLS = "library/drills/dev.a.yaml"
CHAPTER = "library/inquiries/story"
ASK = {"id": "b", "unit": "inquiry:story"}
SCENE = "web/components/study/hands/demo/"
ASSIGNMENTS = """- {id: first, title: First, question: How, good: [method]}
- {id: last, title: Last, question: Why, good: [reason], why: '![shared]'}
"""
PILES = "piles:\n- name: one\n  note: '![there]'\n  items:\n  - check: dev.a.quiz\n  - family: add\n"


def test_reading(save):
    title = {
        BASE + ".md": ("mathematics: dev.a/mathematics.yaml\n:::atom g.fact | Test\n::problem x.one\n"
                       "::drills one\n::live demo/a\n:::live demo/b\n::check quiz\n![here]\n"
                       "::bench g.fact carry\n[see](/read/dev.b)"),
        BASE + "/checks/quiz.yaml": "answer: 3",
        BASE + "/mathematics.yaml": "lean: {status: open}",
        BASE + "/figures/here.svg": "<svg/>",
        BASE + "/again.yaml": "ask: Why?",
    }
    refs = {
        SCENE + "a.tsx": 'import "./a.css"; import { f } from "./fn"; throw Error()',
        SCENE + "a.css": "a {}",
        SCENE + "fn.ts": 'export { f } from "./b"',
        SCENE + "b.tsx": 'import("./fn"); const n = data![0]',
        "library/developments/dev.b.md": "mathematics: dev.b/mathematics.yaml",
        "library/developments/dev.b/mathematics.yaml": "lean: {status: open}",
        "library/atoms/g/g.fact.yaml": "body: The claim",
        "library/pages/g.fact.bench.yaml": "proof: g.other.proof-one",
        "library/atoms/g/g.other.proof-one.yaml": "proves: g.fact\nrequires:\n- atom: g.reason\nlean: {path: lean/Arche/A.lean}",
        "library/atoms/g/g.reason.yaml": "body: The reason",
        "library/atoms/x/x.one.yaml": "question: How?",
        "library/atoms/x/x.one.solution.yaml": "solves: x.one\nanswer: Thus.",
        "lean/Arche/A.lean": "public import Arche.B",
        "lean/Arche/B.lean": "import Mathlib",
        "library/drills/figures/there.svg": "<svg/>",
        "library/drills/families/add.yaml": "question: What?",
        "library/drills/banks/add.json": "[]",
        "context.md": "See library/evidence/replays/demo.json",
        "library/evidence/replays/demo.json": "{}",
    }
    sha = save(title | refs)
    drills = save({DRILLS: PILES})
    (astra.ROOT / (BASE + ".md")).write_text("edited")
    p = packets.packet(dict(READ, drills_sha=drills, references=["context.md"]), sha)
    assert p["versions"] == {"reading:dev.a": sha, "drills:dev.a": drills}
    assert p["fingerprints"] == {u: astra.Tree(s).fingerprint(u) for u, s in p["versions"].items()}
    assert set(p["assigned"]) == set(title) | {DRILLS}
    assert set(p["references"]) == set(refs)
    assert not p["missing"]
    assert DRILLS in packets.packet(READ, drills)["assigned"]


def test_inquiry(save):
    files = {CHAPTER + "/" + key: text for key, text in {
        "text.md": "[a](A:g.fact)\n:::read R:dev.b | Another reading\n:::\n:::piece show\n:::",
        "notes.md": "[see](R:dev.a)", "math.js": "throw Error()",
        "style.css": "", "pieces.js": 'import "../draw.js"; export const pieces = {show() {}}',
        "check.mjs": 'import "./math.js"',
        "mathematics.yaml": "lean: {status: open}",
    }.items()}
    refs = {"library/inquiries/draw.js": 'export * from "../../web/inquiry/draw.js"',
            "library/developments/dev.b.md": "More", "library/developments/dev.b/mathematics.yaml": "[]",
            "web/inquiry/draw.js": "", BASE + ".md": "", "library/atoms/g/g.fact.yaml": "body: hello"}
    sha = save(files | refs)
    with pytest.raises(ValueError, match="assignment"):
        packets.packet(ASK, sha)
    other = save({CHAPTER + ".yaml": ASSIGNMENTS, "library/drills/figures/shared.svg": "",
                  CHAPTER + "/text.md": "new"})
    p = packets.packet(dict(ASK, assignment_sha=other), sha)
    assert p["assignment_sha"] == other
    view = work.with_assignment(astra.Tree(sha), ASK["unit"], astra.Tree(other))
    assert p["fingerprints"] == {ASK["unit"]: view.fingerprint(ASK["unit"])}
    assert p["assigned"] == {k: view.files[k] for k in set(files) | {CHAPTER + ".yaml"}}
    assert set(p["references"]) == set(refs) | {"library/drills/figures/shared.svg"}
    assert not p["missing"]


def test_missing(save):
    sha = save({CHAPTER + ".yaml": ASSIGNMENTS})
    with pytest.raises(ValueError, match="chapter"):
        packets.packet(ASK, sha)
    sha = save({CHAPTER + "/text.md": ":::read R:dev.b | Missing\n:::\n:::piece gone\n:::",
                CHAPTER + "/pieces.js": "export const pieces = {}"})
    assert {CHAPTER + "/check.mjs", CHAPTER + "/pieces.js#gone",
            "library/developments/dev.b.md"} <= set(packets.packet(ASK, sha)["missing"])
    sha = save({BASE + ".md": "::atom g.missing\n::drills pile\n::live demo/a\n::check quiz\n"
                              "[[g.lost]]\n:::figure hidden",
                SCENE + "a.tsx": 'import "./missing";', BASE + "/mathematics.yaml": "path: lean/Arche/L.lean"})
    assert packets.packet(READ, sha)["missing"] == sorted([
        "atom:g.missing", "atom:g.lost", DRILLS, SCENE + "missing", BASE + "/checks/quiz.yaml",
        "lean/Arche/L.lean", "library/drills/figures/hidden.svg"])
    with pytest.raises(ValueError, match="explicit"):
        packets.packet(dict(READ, references=["absent"]), sha)


def test_dependency_conflict(save):
    sha = save({BASE + ".md": "::atom g.fact", "library/atoms/g/g.fact.yaml": "body: old"})
    other = save({DRILLS: "piles: [{name: one, items: [{about: g.fact}]}]", "library/atoms/g/g.fact.yaml": "body: new"})
    with pytest.raises(ValueError, match="conflicting"):
        packets.packet(dict(READ, drills_sha=other), sha)


def test_missing_linked_claims_and_return_questions(save):
    sha = save({BASE + ".md": "raised: 2026-01-01\n[see](/read/dev.b)",
                "library/developments/dev.b.md": "mathematics: dev.b/mathematics.yaml",
                DRILLS: "piles: [{name: one, items: [{id: one}]}]"})
    assert packets.packet(READ, sha)["missing"] == [
        BASE + "/again.yaml", "library/developments/dev.b/mathematics.yaml"]


def test_pins_and_paths(save, tmp_path, monkeypatch):
    for bad in (".", "../unsafe", "foo/.GIT/bar", "bad\\path", "bad\npath", "/tmp/file", "a//b"):
        with pytest.raises(ValueError):
            packets.safe(bad)
    for bad in ("HEAD", "0" * 40, "a" * 39):
        with pytest.raises(ValueError):
            packets.packet(READ, bad)
    sha = save({BASE + ".md": "intro"})
    assert packets.packet(READ, sha)["source"] == sha
    monkeypatch.setattr(astra, "ROOT", tmp_path.parent / "absent")
    with pytest.raises(ValueError):
        packets.packet(READ, sha)


def test_binary_and_symbolic_link(save):
    image = BASE + "/figures/a.png"
    target = astra.ROOT / image
    target.parent.mkdir(parents=True)
    target.write_bytes(b"\xff\x00")
    (astra.ROOT / "link").symlink_to(image)
    sha = save({BASE + ".md": "![diagram](dev.a/figures/a.png)"})
    assert image in packets.packet(READ, sha)["assigned"]
    with pytest.raises(ValueError, match="missing explicit"):
        packets.packet(dict(READ, references=["link"]), sha)


def test_missing_pile_solution_and_borrowed_drill(save):
    sha = save({BASE + ".md": "::live boxes\n::drills two\n::problem x.one",
                "web/components/study/objects.tsx": "  boxes: {}",
                "library/atoms/x/x.one.yaml": "kind: problem",
                DRILLS: "piles: [{name: one, items: [{use: dev.b/choice}]}]",
                "library/drills/dev.b.yaml": "piles: [{items: [{id: dev.b/choice}]}]"})
    p = packets.packet(READ, sha)
    assert "library/drills/dev.b.yaml" in p["references"]
    assert p["missing"] == [DRILLS + "#two", "solution:x.one"]
    with pytest.raises(ValueError, match="missing drill"):
        packets.packet(READ, save({"library/drills/dev.b.yaml": "piles: []"}))
    with pytest.raises(ValueError, match="incomplete end assignment"):
        packets.packet(ASK, save({CHAPTER + "/text.md": "intro", CHAPTER + ".yaml": "[]"}))
