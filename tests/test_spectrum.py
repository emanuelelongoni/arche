"""A Roman definition, an original inquiry and its exact consumers."""

import json

import yaml

from conftest import REPO, run_tool


def read(key):
    result = run_tool("source.py", key)
    assert result.returncode == 0, result.stdout + result.stderr
    return json.loads(result.stdout)


def test_the_prime_definition_is_romans_but_the_open_test_is_original():
    atlas = read("ring.spec.prime")
    assert atlas["appearances"] == ["R.p058-061.spectrum"]
    assert atlas["occurrences"]["R.p058-061.spectrum"]["pdf"] == [58, 58]
    assert atlas["assignment"] == "M038"
    assert read("ring.spec.partition.proof")["appearances"] == ["arche.spec.bells.answer"]
    assert read("ring.spec.open")["occurrences"]["arche.spec.bells"]["role"] == "original-practice"
    proof = yaml.safe_load((REPO / "library/atoms/ring-spectrum/ring.spec.partition.proof.yaml").read_text())
    assert proof["proves"] == "ring.spec.partition"
    uses = {dep["atom"]: dep["capability"] for dep in proof["requires"]}
    for needed in ["ring.spec.prime", "ring.spec.open", "top.sep.closed-set"]:
        assert uses[needed] == "apply"


def test_each_original_problem_keeps_its_own_solution_and_the_lift_targets_the_wrong_claim():
    result = run_tool("work.py", "coverage", "--edition", "R", "--unit", "R.p058-061")
    assert result.returncode == 0, result.stderr + result.stdout
    record = json.loads(result.stdout)["detail"]["passage_maps"]["R.p058-061.spectrum"]
    for part in ["bells", "fifteen", "thickening", "reverse"]:
        assert record["parts"][part]["solutions"] == [f"x.ring.spec.{part}.solution"]
    witness = read("ring.spec.naive.witness")
    assert witness["appearances"] == ["arche.spec.thickening.answer"]
    assert witness["occurrences"]["R.p058-061.powers"]["pdf"] == [59, 59]
    assert witness["occurrences"]["R.p058-061.nilradical"]["pdf"] == [61, 61]
    assert read("ring.spec.readers.proof")["appearances"] == ["arche.spec.fifteen.answer"]
    assert read("ring.spec.realise.proof")["appearances"] == ["arche.spec.reverse.answer"]


def test_public_report_traces_the_eight_proofs_separately_from_the_lift_witness():
    result = run_tool("work.py", "coverage", "--edition", "R", "--passage", "R.p058-061")
    assert result.returncode == 0, result.stderr + result.stdout
    checks = json.loads(result.stdout)["formal"]["checks"]
    for part, declaration in [
        ("partition", "partition"), ("factors", "factors"), ("axes", "ranges"),
        ("readers", "readers"), ("powers", "powerTest"), ("common", "common"),
        ("signal", "sameSignal"), ("realise", "realise"),
    ]:
        proof = checks[f"ring.spec.{part}.proof"]
        assert proof["status"] == "scope-limited"
        assert proof["declaration"] == f"Arche.RingSpectrum.{declaration}"
        assert proof["test"] == "tests/spectrum.lean"
    assert "ring.spec.naive.witness" not in checks
