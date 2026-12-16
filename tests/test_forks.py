"""Follow the photographer's problems back through the printed Set arguments."""

import json

from conftest import run_tool


def read(key):
    result = run_tool("source.py", key)
    assert result.returncode == 0, result.stderr + result.stdout
    return json.loads(result.stdout)


def test_separate_the_projected_relation_from_the_generated_one():
    record = read("cat.forks.respects.proof")
    assert record["unit"] == "S.p149-152.forks"
    assert record["occurrences"]["S.p149-152.projected"]["pdf"] == [149, 149]
    assert record["occurrences"]["S.p149-152.respects"]["label"] == "Theorem 63"
    assert record["appearances"] == ["S.p149-152.kernel-proof"]
    pairs = read("cat.forks.raw.witness")
    assert pairs["appearances"] == ["arche.forks.filing.answer"]
    assert pairs["atoms"]["cat.forks.raw.witness"]["kind"] == "witness"
    assert pairs["atoms"]["cat.forks.raw"]["kind"] == "refuted-claim"


def coverage(unit):
    result = run_tool("work.py", "coverage", "--edition", "S", "--passage", unit, "--unit", unit)
    assert result.returncode == 0, result.stderr + result.stdout
    return json.loads(result.stdout)


def test_trace_both_directions_and_the_new_print_order():
    fork = read("cat.forks.equaliser.proof")
    assert fork["occurrences"]["S.p153-156.inclusion"]["pdf"] == [155, 155]
    assert fork["occurrences"]["S.p153-156.universal"]["printed"] == [136, 137]
    cofork = read("cat.forks.coequaliser.proof")
    assert cofork["occurrences"]["S.p161-163.exists"]["label"] == "Theorem 73"
    assert cofork["appearances"] == ["arche.forks.maps.answer"]
    assert read("cat.forks.discount.witness")["appearances"] == ["arche.forks.press.answer"]
    for unit, name, tasks in [
        ("S.p149-152", "forks", ["filing"]),
        ("S.p161-163", "labels", ["maps", "press"]),
    ]:
        detail = coverage(unit)["detail"]["passage_maps"][unit + "." + name]
        for task in tasks:
            assert detail["parts"][task]["solutions"] == ["cat.forks." + task + ".solution"]


def test_keep_the_six_proofs_at_their_consuming_passages():
    for unit, names in [
        ("S.p149-152", {"respects": "respectsClosure", "labels": "respectsRows", "folders": "folders"}),
        ("S.p153-156", {"equaliser": "equaliser"}),
        ("S.p161-163", {"coequaliser": "coequaliser", "descent": "descends"}),
    ]:
        checks = coverage(unit)["formal"]["checks"]
        assert {k for k in checks if k.startswith("cat.forks.")} == {
            f"cat.forks.{name}.proof" for name in names
        }
        for name, declaration in names.items():
            entry = checks["cat.forks." + name + ".proof"]
            assert entry["status"] == "scope-limited"
            assert entry["declaration"] == "Arche.Forks." + declaration
            assert entry["test"] == "tests/forks.lean"


def test_smith_kernel_returns_to_aluffi_then_back_to_definition_63():
    key = "S.p149-152.kernel"
    smith = read(key)
    occurrence = smith["occurrences"][key]
    assert occurrence["label"] == "Definition 63"
    assert occurrence["pdf"] == [149, 149]
    part, = occurrence["parts"]
    shared = smith["successors"][part]
    assert shared == "cat.quotients.same"
    owner = read(shared)
    assert owner["unit"] == "A.p037-040.decomposition"
    assert {"A.p037-040.kernel", key} <= set(owner["appearances"])
    linked = {item["unit"]: item for item in owner["other_editions"]}
    assert linked[smith["unit"]]["occurrences"][key] == occurrence
    assert read("cat.forks.respects")["appearances"] == [
        "S.p149-152.respect", "S.p149-152.respects"]
