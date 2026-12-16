"""Roman III. A printed kernel, the proposed repair and the original question."""

import json

import yaml

from conftest import REPO, run_tool


def read(key):
    result = run_tool("source.py", key)
    assert result.returncode == 0, result.stderr + result.stdout
    return json.loads(result.stdout)


def test_printed_kernel_and_identity_witness_keep_distinct_origins():
    book = read("ring.forced.fibre")
    assert book["assignment"] == "M039"
    assert book["appearances"] == ["R.p073-076.fibre"]
    display = book["occurrences"]["R.p073-076.fibre"]
    assert display["pdf"] == [75, 75]
    assert display["printed"] == [65, 65]
    assert display["y"] == 573.7
    repair = read("ring.forced.fibre.witness")
    assert repair["appearances"] == ["arche.forced.correction"]
    assert repair["occurrences"]["arche.forced.correction"]["role"] == "suggested-correction"
    assert read("ring.forced.descent.proof")["appearances"] == ["arche.forced.classes.answer"]
    assert book["occurrences"]["R.p073-076.kernel"]["pdf"] == [74, 74]


def test_fraction_construction_and_extension_occupy_different_passage_batches():
    first = read("ring.forced.arithmetic")
    assert first["passage"] == "R.p105-108"
    assert first["occurrences"]["R.p105-108.names"]["pdf"] == [107, 107]
    assert first["occurrences"]["R.p105-108.operations"]["pdf"] == [108, 108]
    second = read("ring.forced.extension.proof")
    assert second["passage"] == "R.p109-112"
    assert second["occurrences"]["R.p109-112.embedding"]["pdf"] == [109, 110]
    assert second["appearances"] == ["arche.forced.fractions.answer"]
    assert read("ring.forced.unit.witness")["appearances"] == ["arche.forced.prime.answer"]
    for passage, tasks in [("R.p073-076", ["classes"]), ("R.p109-112", ["half", "fractions", "prime"])]:
        result = run_tool("work.py", "coverage", "--edition", "R", "--unit", passage)
        assert result.returncode == 0, result.stderr + result.stdout
        rows = json.loads(result.stdout)["detail"]["passage_maps"]
        for part in tasks:
            assert rows[passage + ".maps"]["parts"][part]["solutions"] == ["x.ring.forced." + part + ".solution"]


def test_coverage_records_each_public_proof_import_without_counting_witnesses():
    for passage, targets in [
        ("R.p073-076", {"descent": "descent", "image": "kernelCase"}),
        ("R.p109-112", {"denominators": "denominatorTest", "extension": "extensionTest",
                        "embedding": "embedding"}),
    ]:
        result = run_tool("work.py", "coverage", "--edition", "R", "--passage", passage)
        assert result.returncode == 0, result.stderr + result.stdout
        checks = json.loads(result.stdout)["formal"]["checks"]
        for target, declaration in targets.items():
            entry = checks[f"ring.forced.{target}.proof"]
            assert entry["status"] == "scope-limited"
            assert entry["declaration"] == f"Arche.ForcedMaps.{declaration}"
            assert entry["test"] == "tests/forced_maps.lean"
        assert {"ring.forced.fibre.witness", "ring.forced.unit.witness"}.isdisjoint(checks)


def test_only_the_prime_quotient_exercise_needs_the_generator_test():
    def prerequisites(key):
        pending = [key]
        seen = set()
        while pending:
            current = pending.pop()
            if current in seen:
                continue
            seen.add(current)
            path, = (REPO / "library/atoms").glob(f"*/{current}.yaml")
            atom = yaml.safe_load(path.read_text())
            pending.extend(edge["atom"] for edge in atom.get("requires", []))
        return seen - {key}

    ideals = "ring.split.ideals"
    generator = "ring.forced.generator"
    for suffix in (".solution", ""):
        for section in ("half", "fractions"):
            route = prerequisites(f"x.ring.forced.{section}{suffix}")
            assert not ({ideals, generator} & route), (section, suffix, {ideals, generator} & route)
        classes = prerequisites("x.ring.forced.classes" + suffix)
        assert ideals in classes and generator not in classes
        prime = prerequisites("x.ring.forced.prime" + suffix)
        assert {ideals, generator, "ring.forced.reduction"} <= prime
    assert "ring.forced.unit.witness" in prerequisites("x.ring.forced.fractions.solution")
    assert "ring.forced.reduction" in prerequisites("ring.forced.unit.witness")
    assert read(generator)["appearances"] == ["arche.forced.prime"]
