"""Rehearse the two gluing lessons through the public work command."""
import json
import shutil
import subprocess
import sys

from conftest import REPO, run_tool


def test_rebuild_both_contributions_twice_with_the_same_work_and_coverage():
    first = run_tool("work.py", "rehearse")
    assert first.returncode == 0, first.stderr
    report = json.loads(first.stdout)
    assert report["inventory"]["proof"] == 14
    assert sum(report["inventory"].values()) == 58
    assert report["assignment"] == {
        "M030/L.p105-108/glue/basis": "lin.maps.glue",
        "M063/B.p079-082/glue/quotient": "top.limits.pushout.factor",
    }
    for edition, count, proofs in [("L", 24, 6), ("B", 34, 8)]:
        row = report["coverage"][edition]
        assert row["atoms"] == {"draft": count, "of": count}
        assert row["proofs"] == {"linked": proofs, "import_checked": proofs, "of": proofs}
        assert row["practice"] == {"with_solution": 2, "missing": 0, "of": 2}
        assert row["release"]["completed"] == 0
        assert row["release"]["owner_acceptance"] == "unassessed"
    assert first.stdout == run_tool("work.py", "rehearse").stdout


def test_loss_of_either_assignment_does_not_pass_on_the_strength_of_catalogue_totals(tmp_path):
    rows = (REPO / "tests/fixtures/work/merge-simulation.jsonl").read_text().splitlines()
    journal = tmp_path / "interrupted.jsonl"
    for missing in ("basis", "quotient"):
        journal.write_text("\n".join(line for line in rows if json.loads(line)["id"] != missing))
        result = run_tool("work.py", "rehearse", str(journal))
        assert result.returncode == 2
        assert f"/glue/{missing}" in result.stderr and "assignment" in result.stderr


def test_one_proposed_identity_for_distinct_settings_retains_both_for_independent_review(tmp_path):
    rows = (REPO / "tests/fixtures/work/merge-simulation.jsonl").read_text().splitlines()
    journal = tmp_path / "common.jsonl"
    proposal = json.loads(rows[-1])
    proposal["ids"] = ["lin.maps.glue"]
    journal.write_text("\n".join([*rows[:-1], json.dumps(proposal)]))
    result = run_tool("work.py", "rehearse", str(journal))
    assert result.returncode == 2
    assert "duplicate" in result.stderr and "independent" in result.stderr
    assert "lin.maps.glue" in result.stderr and "top.limits.pushout.factor" in result.stderr
    assert "M030/L.p105-108/glue/basis" in result.stderr and "M063/B.p079-082/glue/quotient" in result.stderr
    assert "continuous" in result.stderr and "linear" in result.stderr


def disposable(root):
    """Plant defects only in copies of the input lessons and work tool."""
    for folder in ("tools", "schema", "commission", "tests/fixtures/work",
                   "library/study", "library/clusters", "library/sources", "library/evidence",
                   "library/atoms/linear-maps", "library/atoms/top-limits"):
        shutil.copytree(REPO / folder, root / folder)
    for path in ("lean/Arche/Lessons/Linear/BasisExtension.lean", "lean/Arche/Lessons/TopologyTests.lean",
                 "tests/basis_extension.lean", "tests/topology.lean",
                 "lean/Arche.lean", "lean/Arche/Lessons.lean", "lean/lean-toolchain",
                 "lean/lakefile.toml", "lean/lake-manifest.json", "library/migration/crosswalk.json",
                 "library/migration/target-status.json", "library/atoms/techniques/tech.carry-over-by-analogy.yaml"):
        (root / path).parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(REPO / path, root / path)

    def rehearse():
        return subprocess.run([sys.executable, "tools/work.py", "rehearse"], cwd=root,
                              text=True, capture_output=True)
    return rehearse


def test_a_stale_proof_map_requires_a_fresh_import_for_the_specific_argument(tmp_path):
    rehearse = disposable(tmp_path)
    path = tmp_path / "commission/coverage/B.p079-082.squares.json"
    changed = json.loads(path.read_text())
    changed["imports"]["top.limits.pushout.factor.proof"]["declaration"] = "Arche.TopologyTests.pullLift"
    path.write_text(json.dumps(changed))
    result = rehearse()
    assert result.returncode == 2
    assert "stale" in result.stderr and "top.limits.pushout.factor.proof" in result.stderr


def test_a_lost_solution_in_either_lesson_reopens_the_exact_part_despite_intact_claims(tmp_path):
    rehearse = disposable(tmp_path)
    for cluster, task, part in (
        ("linear-maps", "x.lin.maps.survey", "L.p113-116.directions/survey"),
        ("top-limits", "x.top.limits.gluing", "B.p079-082.squares/gluing"),
    ):
        path = tmp_path / "library/atoms" / cluster / (task + ".solution.yaml")
        contents = path.read_bytes()
        path.unlink()
        result = rehearse()
        assert result.returncode == 2
        assert part in result.stderr and "missing" in result.stderr
        path.write_bytes(contents)


def test_regenerate_conflicting_counts_and_preserve_both_incoming_files(tmp_path):
    rehearse = disposable(tmp_path)
    incoming = {}
    for cluster, count in (("linear-maps", 99), ("top-limits", 1)):
        path = tmp_path / "library/clusters" / (cluster + ".json")
        data = json.loads(path.read_text())
        data["inventory"]["proof"] = count
        incoming[path] = json.dumps(data)
        path.write_text(incoming[path])
    result = rehearse()
    assert result.returncode == 0, result.stderr
    report = json.loads(result.stdout)
    assert report["recomputed"]["linear-maps"]["proof"] == 6
    assert report["recomputed"]["top-limits"]["proof"] == 8
    assert report["inventory"]["proof"] == 14
    assert all(path.read_text() == data for path, data in incoming.items())


def test_a_changed_lesson_loses_its_historical_reading_even_if_the_proof_still_imports(tmp_path):
    rehearse = disposable(tmp_path)
    page = tmp_path / "library/study/basis-extension.html"
    page.write_text(page.read_text().replace("U ∩ W = {0}", "U ∩ W = V"))
    result = rehearse()
    assert result.returncode == 2
    assert "3ff5bfaa" in result.stderr and "review" in result.stderr


def test_one_analogy_links_the_exact_uniqueness_steps_and_leaves_both_routes_open():
    result = run_tool("work.py", "rehearse")
    assert result.returncode == 0, result.stderr
    route = json.loads(result.stdout)["reading"]
    assert route["page"] == "library/study/gluing.html"
    assert route["technique"] == "tech.carry-over-by-analogy"
    assert route["citation"]["from"] == {"proof": "lin.maps.glue.proof", "step": "glue"}
    assert route["citation"]["to"] == {"proof": "top.limits.pushout.factor.proof", "step": "unique"}
    assert route["citation"]["kind"] == "analogy"
    assert route["review"] == "unassessed"


def test_swapping_in_another_valid_proof_step_breaks_the_comparison(tmp_path):
    rehearse = disposable(tmp_path)
    page = tmp_path / "library/study/gluing.html"
    page.write_text(page.read_text().replace('data-step="unique"', 'data-step="test"'))
    result = rehearse()
    assert result.returncode == 2
    assert "top.limits.pushout.factor.proof" in result.stderr and "unique" in result.stderr


def test_preserve_the_old_set_detour_and_check_the_new_return_target(tmp_path):
    rehearse = disposable(tmp_path)
    old = tmp_path / "library/study/pair-codes.html"
    content = old.read_bytes()
    old.unlink()
    result = rehearse()
    assert result.returncode == 2 and "pair-codes.html" in result.stderr
    old.write_bytes(content)
    join = tmp_path / "library/study/gluing.html"
    join.write_text(join.read_text().replace("topology.html#glue", "topology.html#missing"))
    result = rehearse()
    assert result.returncode == 2 and "topology.html#missing" in result.stderr


def test_losing_one_route_from_the_shared_index_blocks_assembly_even_with_two_live_claims(tmp_path):
    rows = (REPO / "tests/fixtures/work/merge-simulation.jsonl").read_text().splitlines()
    journal = tmp_path / "forgotten-index.jsonl"
    proposal = json.loads(rows[-1])
    del proposal["indexes"]
    journal.write_text("\n".join([*rows[:-1], json.dumps(proposal)]))
    result = run_tool("work.py", "rehearse", str(journal))
    assert result.returncode == 2
    assert "library/study/gluing.html" in result.stderr and "both" in result.stderr
