"""tools/check.py: which Lean modules a change concerns."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import check  # noqa: E402


def library(root, **files):
    for path, text in files.items():
        file = root / path
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(text, encoding="utf-8")
    return root


def example(tmp_path):
    return library(tmp_path, **{
        "lean/Arche.lean": "import Arche.Lessons\n",
        "lean/Arche/Lessons.lean": "/- All of them. -/\nimport Arche.Lessons.A\nimport Arche.Lessons.B -- two\n",
        "lean/Arche/Lessons/A.lean": "module\n\npublic import Mathlib\n\ntheorem Arche.a : True := trivial\n",
        "lean/Arche/Lessons/B.lean": "import Arche.Lessons.A\n\ntheorem Arche.b : True := trivial\n",
        "lean/Arche/Lessons/C.lean": "import Mathlib\n\ntheorem Arche.c : True := trivial\n",
        "library/atoms/x/x.a.yaml": "lean:\n  path: lean/Arche/Lessons/A.lean\n  declaration: Arche.a\n",
        "library/atoms/x/x.b.yaml": "lean:\n  declaration: Arche.b\n  path: lean/Arche/Lessons/B.lean\n",
        "library/drills/x.yaml": "- lean:\n    path: 'lean/Arche/Lessons/C.lean'\n    declaration: 'Arche.c'\n",
    })


def test_a_module_brings_those_that_import_it_but_not_the_lists(tmp_path):
    assert check.lean_scope({"lean/Arche/Lessons/A.lean"}, example(tmp_path)) == (
        ["Arche.Lessons.A", "Arche.Lessons.B"],
        {"Arche.Lessons.A": ["Arche.a"], "Arche.Lessons.B": ["Arche.b"]}, [])


def test_a_changed_atom_or_drill_brings_the_module_that_it_names(tmp_path):
    root = example(tmp_path)
    assert check.lean_scope({"library/atoms/x/x.b.yaml"}, root)[:2] == (
        ["Arche.Lessons.B"], {"Arche.Lessons.B": ["Arche.b"]})
    assert check.lean_scope({"library/drills/x.yaml"}, root)[:2] == (
        ["Arche.Lessons.C"], {"Arche.Lessons.C": ["Arche.c"]})


def test_an_atom_whose_certificate_was_named_before_brings_no_module(tmp_path):
    root = example(tmp_path)
    path, texts = "library/atoms/x/x.b.yaml", dict()
    texts[path] = (root / path).read_text(encoding="utf-8")
    (root / path).write_text("requires: []\n" + texts[path], encoding="utf-8")
    assert check.lean_scope({path}, root, texts.get)[0] == []
    texts[path] = texts[path].replace("Arche.b", "Arche.other")
    assert check.lean_scope({path}, root, texts.get)[0] == ["Arche.Lessons.B"]


def test_a_list_or_a_text_brings_nothing(tmp_path):
    assert check.lean_scope({"lean/Arche/Lessons.lean", "docs/x.md"}, example(tmp_path)) == ([], {}, [])


def test_an_import_of_a_deleted_module_is_reported(tmp_path):
    root = example(tmp_path)
    (root / "lean/Arche/Lessons/A.lean").unlink()
    broken = check.lean_scope({"lean/Arche/Lessons/A.lean"}, root)[2]
    assert len(broken) == 2 and all("Arche.Lessons.A, which does not exist" in line for line in broken)


def test_an_atom_that_names_a_missing_module_keeps_it_so_that_the_build_fails(tmp_path):
    root = library(example(tmp_path), **{
        "library/atoms/x/x.d.yaml": "lean:\n  path: lean/Arche/Lessons/D.lean\n  declaration: Arche.d\n"})
    assert check.lean_scope({"library/atoms/x/x.d.yaml"}, root)[0] == ["Arche.Lessons.D"]


def test_a_changed_module_may_not_leave_a_gap(tmp_path):
    root = library(tmp_path, **{"lean/Arche/A.lean": "theorem a : 1 = 2 := by sorry\n",
                                "lean/Arche/B.lean": "-- no sorry here\ntheorem b : 1 = 1 := rfl\n"})
    assert check.gaps({"lean/Arche/A.lean", "lean/Arche/B.lean", "lean/Arche/Gone.lean"}, root) == [
        "lean/Arche/A.lean: sorry"]


def test_the_result_stands_once_in_the_description_above_the_signature():
    body = "What changed.\n\n🤖 Generated with x\n\nhttps://example.org\n"
    first = check.with_line(body, f"{check.MARK} `a`; failed: atoms.")
    second = check.with_line(first, f"{check.MARK} `b`; passed: content.")
    assert second == f"What changed.\n\n{check.MARK} `b`; passed: content.\n\n🤖 Generated with x\n\nhttps://example.org\n"
    assert check.with_line(None, "x") == "\n\nx\n"


def test_local_evidence_captures_changes_and_failures(tmp_path, monkeypatch):
    import json
    from types import SimpleNamespace
    monkeypatch.setattr(check, "ROOT", tmp_path)
    monkeypatch.setattr(check, "inputs", lambda _: dict(head="later", dirty=True))
    report = check.Report()
    report.add("validator", (False, "output stays local", 1.5))
    check.evidence(report, {"head": "earlier"}, SimpleNamespace(base="main"), "fork", ["content"])
    file, = (tmp_path / "build/checks").glob("*.json")
    result = json.loads(file.read_text())
    assert result["steps"] == [dict(name="validator", passed=False, seconds=1.5)]
    assert result["after"]["dirty"] and not result["passed"]
    assert result["before"]["head"] != result["after"]["head"]
    assert tmp_path / result["artifact"] == file
    assert "output stays local" not in file.read_text()
