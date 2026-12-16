"""Trace from the printed proof to the independently supplied steps and back."""

import json
import shutil
import subprocess
import sys

import yaml

from conftest import REPO, run_tool


def read(key):
    result = run_tool("source.py", key)
    assert result.returncode == 0, result.stdout + result.stderr
    return json.loads(result.stdout)


def test_separate_the_printed_argument_from_its_consequence_and_the_shrinking_return():
    record = read("B.p047-050.finite-cover")
    assert record["unit"] == "B.p047-050.separation"
    assert record["occurrences"]["B.p047-050.finite-cover"]["pdf"] == [49, 49]
    assert record["successors"]["compact.proof"] == "top.sep.compact.proof"
    assert read("top.sep.compact.proof")["appearances"] == [
        "B.p047-050.finite-cover", "arche.sep.compact.answer"
    ]
    assert read("top.sep.closed.proof")["appearances"] == ["arche.sep.compact.answer"]
    assert read("top.sep.sensor.proof")["appearances"] == ["arche.sep.sensor.answer"]
    assert read("top.family.shrink")["successors"]["shrink"] == "top.family.shrink"


def test_pair_conventions_and_the_five_encounters_remain_navigable():
    record = read("top.sep.pairs")
    assert record["appearances"][:3] == [
        "B.p047-050.separation", "B.p055-058.pairs", "B.p055-058.disjoint"
    ]
    assert record["occurrences"]["B.p022-025.cofinite"]["printed"] == [21, 21]
    assert read("top.sep.cofinite.witness")["appearances"] == ["arche.sep.alarms.answer"]
    result = run_tool("work.py", "coverage", "--edition", "B", "--unit", "B.p047-050")
    assert result.returncode == 0, result.stderr + result.stdout
    parts = json.loads(result.stdout)["detail"]["passage_maps"]["B.p047-050.separation"]["parts"]
    for part in ["alarms", "shrink", "cover", "zones", "sensor"]:
        assert parts[part]["solutions"] == [f"x.top.sep.{part}.solution"]


def test_public_report_checks_the_cross_cluster_proof_without_recounting_the_statement():
    result = run_tool("work.py", "coverage", "--edition", "B", "--passage", "B.p047-050")
    assert result.returncode == 0, result.stderr + result.stdout
    report = json.loads(result.stdout)
    for part, declaration in [
        ("silence", "silence"), ("forget", "forget"), ("singletons", "closedPoint"),
        ("finite", "finiteRescue"), ("point", "pointCriterion"), ("normal", "regionCriterion"),
        ("reduce", "normalToRegular"), ("points", "regularToT2"), ("compact", "pointCompact"),
        ("closed", "closedCompact"), ("teams", "twoTeams"), ("zones-result", "zones"),
        ("sensor-regular", "sensorProtection"), ("sensor", "sensor")
    ]:
        proof = report["formal"]["checks"][f"top.sep.{part}.proof"]
        assert proof["status"] == "scope-limited"
        assert proof["declaration"] == f"Arche.Separation.{declaration}"
        assert proof["test"] == "tests/separation.lean"


def test_an_external_statement_must_still_match_uniquely_in_the_live_catalogue(tmp_path):
    """Use a disposable public checkout without the second passage in the query."""
    for folder in ("tools", "schema", "commission", "library/clusters",
                   "library/atoms/top-separation"):
        shutil.copytree(REPO / folder, tmp_path / folder)
    statement = "library/atoms/top-family/top.family.shrink.yaml"
    for path in (statement, "library/sources/B.p047-050.separation.json",
                 "tests/separation.lean", "lean/Arche/Lessons/Separation.lean",
                 "lean/Arche.lean", "lean/Arche/Lessons.lean",
                 "lean/lean-toolchain", "lean/lakefile.toml", "lean/lake-manifest.json",
                 "library/migration/crosswalk.json", "library/migration/target-status.json"):
        (tmp_path / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(REPO / path, tmp_path / path)

    def state():
        report = json.loads(subprocess.check_output(
            [sys.executable, "tools/work.py", "coverage", "--edition", "B",
             "--passage", "B.p047-050"], cwd=tmp_path))
        assert "top-family" not in report["blueprint"]
        checks = report["formal"]["checks"]
        assert checks["top.sep.compact.proof"]["status"] == "scope-limited"
        return checks["top.sep.sensor.proof"]["status"]

    assert state() == "scope-limited"
    target = tmp_path / statement
    original = target.read_text()
    target.write_text(original.replace("compact and", "compact or"))
    assert state() == "stale"
    target.write_text(original.replace("top.family.shrink", "top.family.other"))
    assert state() == "stale"
    target.write_text(original.replace("kind: statement", "kind: definition"))
    assert state() == "stale"
    target.write_text(original)
    duplicate = tmp_path / "library/atoms/top-separation" / target.name
    shutil.copy(target, duplicate)
    assert state() == "stale"
    duplicate.unlink()
    target.unlink()
    assert state() == "stale"


def published_atom(key):
    path, = (REPO / "library/atoms").glob(f"*/{key}.yaml")
    return yaml.safe_load(path.read_text())


def test_sensor_application_is_an_illumination_and_never_gates_the_solution():
    answer = published_atom(read("x.top.sep.sensor.solution")["successors"]["sensor.solution"])
    assert "top.family.open" not in {edge["atom"] for edge in answer["requires"]}
    assert ("illuminates", "top.family.open") in {
        (edge["relation"], edge["target"]) for edge in answer["relations"]
    }


def test_closed_complements_reach_the_proof_steps_alongside_the_open_axioms():
    part = read("top.sep.regions")["successors"]
    convention = part["closed-set"]
    assert published_atom(convention)["kind"] == "definition"
    for consumer in ("regions", "singletons", "point.proof", "normal.proof",
                     "closed.proof", "singletons.proof", "finite.proof", "sensor.proof"):
        required = {edge["atom"]: edge["capability"]
                    for edge in published_atom(part[consumer])["requires"]}
        assert required[convention] == ("apply" if consumer.endswith(".proof") else "read")
        if consumer in ("finite.proof", "sensor.proof"):
            assert required["top.limits.continuity"] == "apply"
