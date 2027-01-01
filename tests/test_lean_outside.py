"""tools/lean_outside.py: which certificates lean on an outside library, and how the checkers' report is read."""
import json
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import lean_elsewhere as le  # noqa: E402
import lean_outside as lo  # noqa: E402


@pytest.fixture
def tree(tmp_path):
    files = {
        "lean/Arche/A.lean": "import Mathlib\nimport Arche.B\n",
        "lean/Arche/B.lean": "import Spheres.Packing\nimport HexRCF\n",
        "lean/Arche/C.lean": "import Mathlib.Data.Nat.Basic\nimport Aesop\n",
        "lean/.lake/packages/sphere-packing/Spheres/Packing.lean": "",
        "lean/.lake/packages/HexRCF/HexRCF.lean": "",
        "lean/.lake/packages/aesop/Aesop.lean": "",
        "library/drills/x.yaml": "- id: a\n  lean: {status: certified, path: lean/Arche/A.lean, declaration: Arche.A.t, scope: x}\n"
                                 "- id: b\n  lean:\n    status: open\n",
        "library/atoms/c/y.yaml": "id: y\nlean:\n  path: lean/Arche/C.lean\n  declaration: Arche.C.t\n",
    }
    for name, text in files.items():
        (tmp_path / name).parent.mkdir(parents=True, exist_ok=True)
        (tmp_path / name).write_text(text)
    return tmp_path


def test_a_library_is_found_through_our_own_imports_and_under_any_package_name(tree):
    assert lo.reached(tree / "lean", "Arche.A") == {"sphere-packing", "HexRCF"}
    assert lo.reached(tree / "lean", "Arche.C") == set()


def test_every_certificate_is_found_in_both_forms_of_yaml(tree):
    assert lo.attached(tree) == [("Arche.A", "Arche.A.t"), ("Arche.C", "Arche.C.t")]


def test_a_certificate_on_mathlib_alone_asks_nothing_of_lean(tree, monkeypatch):
    monkeypatch.setattr(lo, "run", lambda *a, **k: pytest.fail("must not run"))
    assert lo.problems(tree / "lean", [("Arche.C", "Arche.C.t")]) == ([], [])


def test_too_many_files_for_one_process_are_asked_in_halves(tree, monkeypatch):
    full = "failed to allocate after mapping it failed: Cannot allocate memory"
    monkeypatch.setattr(lo, "together", lambda lean, some: ([full], []) if len(some) > 2 else ([], [f"{len(some)}"]))
    assert lo.examine(tree / "lean", [("m", str(i)) for i in range(5)]) == ([], ["2", "1", "2"])
    monkeypatch.setattr(lo, "together", lambda lean, some: ([full], []))
    assert lo.examine(tree / "lean", [("m", "a")]) == ([full], [])


def said(judgement="accepted", **kernels):
    return json.dumps({"judgement": judgement, "report": {
        "kernel_reports": {k: {"judgement": v, "output": k} for k, v in kernels.items()},
        "check_axioms": {"judgement": "success"}}})


def test_one_kernel_that_refuses_is_enough():
    assert lo.verdict(said(nanoda="success", lean="success")) == []
    assert "kernel nanoda" in lo.verdict(said("rejected", nanoda="failure", lean="success"))[0]
    assert lo.verdict(said("rejected", nanoda="success", lean="success")) == ["lake check says rejected"]
    assert lo.verdict(said(lean="success")) == ["only 1 kernels ran"]
    assert "no report" in lo.verdict("bwrap: not found")[0]


def compared(statements="success", **kernels):
    whole = json.loads(said("rejected" if set(kernels.values()) != {"success"} else "accepted", **kernels))
    whole["report"]["compare_statements"] = {"judgement": statements}
    return json.dumps(whole)


def test_a_proof_from_elsewhere_needs_the_same_statement_and_every_kernel_that_can_read_it():
    five = dict.fromkeys(["nanoda", "con-ron", "con-leche", "paranoid", "default"], "success")
    assert le.judged(compared(**five)) == ([], list(five))
    assert le.judged(compared("failure", **five))[0]
    refused = json.loads(compared(**five, lean4lean="failure"))
    assert le.judged(json.dumps(refused))[0]
    refused["report"]["kernel_reports"]["lean4lean"]["output"] = f"uncaught exception: {le.TOO_OLD}"
    assert le.judged(json.dumps(refused)) == ([], list(five))
    refused["report"]["kernel_reports"]["nanoda"]["judgement"] = "failure"
    assert len(le.judged(json.dumps(refused))[0]) == 2


def test_the_record_names_the_theorem_as_the_validators_look_for_it():
    config = {"theorem_names": ["A.B.t"], "challenge_module": "Challenge.T", "solution_module": "S.Main"}
    text = le.record(config, "theorem t : True := by\n  sorry\n", "https://example.org/x", "lean4:v4.34.1", ["nanoda"], "2026-12-28")
    assert "namespace A.B" in text and text.endswith("sorry\n") and "module S.Main" in text
