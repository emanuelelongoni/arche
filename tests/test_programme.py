"""Reproduce the completion decision from the public offline work entry."""
import json
import shutil
import subprocess
import sys

import yaml

from conftest import REPO, run_tool


def programme(*args, expected=0):
    result = run_tool("work.py", "programme", *args)
    assert result.returncode == expected, result.stderr
    return json.loads(result.stdout)


def test_opening_issues_cannot_consume_the_continuing_assignments():
    report = programme("--assume-openings-closed", "--require-complete", expected=1)
    assert report["openings"] == "all-closed-simulation"
    assert report["complete"] is False
    assert report["owner_acceptance"] == "unassessed"
    assert report["original"] == dict(passage=611, exercise=1846, investigation=205, **{"return": 1471})
    assert report["units"] == {"of": 4133, "complete": 0, "unfinished": 4133}
    assert len(report["rows"]) == 4133
    for name, row in report["rows"].items():
        assert row["complete"] is False
        key, = row["tasks"]
        assert key.startswith(f"{row['assignment']}/{name}/")
        assert row["tasks"][key]["role"] == "writer"
        assert row["tasks"][key]["next"]
    assert report["rows"]["M066.q01"]["issue"] == 229
    assert report["rows"]["M066.q01"]["tasks"]["M066/M066.q01/survey/investigation"]["state"] == "open"
    assert report["rows"]["B.p047-050"]["tasks"]["M061/B.p047-050/survey/source"]["state"] == "missing-source"
    assert report["allocation"]["next"][0] == "M083/G.actions.030/survey/return"


def test_recovery_keeps_the_blocked_witness_and_reopens_a_changed_proof(tmp_path):
    events = (REPO / "tests/fixtures/work/recovery-simulation.jsonl").read_text().splitlines(True)
    journal = tmp_path / "work.jsonl"
    options = (str(journal), "--sources", "F", "--unit", "F.x11.19", "--unit", "F.x11.18")
    journal.write_text("".join(events[:11]))
    stopped = programme(*options)
    field = "M047/F.x11.19/field/together"
    live = stopped["rows"]["F.x11.19"]["tasks"][field]
    assert live["actor"] == "Cal"
    assert live["checkpoint"]["remaining"] == live["next"]
    assert field not in stopped["allocation"]["next"]

    journal.write_text("".join(events))
    resumed = programme(*options)
    assert programme(*options) == resumed
    locate = "M047/F.x11.18/locate/degree"
    assert resumed["allocation"]["next"][:2] == [locate, field]
    sub = resumed["rows"]["F.x11.18"]["tasks"][locate]
    assert sub["role"] == "reviewer" and sub["writer_briefed"]["actor"] == "Dee"
    assert sub["independent_review"] == "pending" and "sim-draft" in sub["next"]
    assert "Dee" in sub["contributors"]
    tasks = resumed["rows"]["F.x11.19"]["tasks"]
    assert tasks[field]["role"] == "verifier" and "sim-repair" in tasks[field]["next"]
    assert {e["id"] for e in tasks[field]["stale"]} == {"pair-check", "changes"}
    assert tasks[field]["recoveries"][0]["id"] == "recover"
    held = tasks["M047/F.x11.19/closure/cubic"]
    assert held["state"] == "blocked" and "primitive" in held["next"]
    assert resumed["units"] == stopped["units"]


def test_multipart_exercise_distinguishes_the_dispute_from_the_missing_step():
    report = programme("--unit", "F.x11.19", "--unit", "F.x11.18", "--unit", "S.p132-135",
                       "--assume-openings-closed")
    exercise = report["rows"]["F.x11.19"]
    assert exercise["assignment"] == "M047"
    assert exercise["source"] == "mapped"
    assert exercise["answers"] == ["F.x11.19.answer"]
    assert exercise["parts"]["field"] == "draft"
    assert exercise["parts"]["closure"] == "disputed"
    assert "cubic" in exercise["demands"]["closure"]["next"]
    assert exercise["demands"]["closure"]["argument"] == "fld.finite.directed-exhaustion.witness"
    assert exercise["assumptions"]["fld.finite.quoted-primitive"]["state"] == "conditional"
    assert exercise["assumptions"]["fld.finite.quoted-primitive"]["next"]
    assert "witness" in exercise["residuals"]
    assert exercise["release"] == "unassessed"
    missing = report["rows"]["F.x11.18"]["demands"]["splitting-field"]
    assert missing["state"] == "missing" and "every irreducible" in missing["next"]
    assert report["rows"]["S.p132-135"]["parts"]["S.p132-135.q01/intact"] == "draft"
    field = report["editions"]["F"]
    assert field["source"]["pages"] == 236 and field["source"]["starts"]["of"] == 151
    assert field["formal"]["checks"]["fld.finite.union-field.proof"]["status"] == "scope-limited"
    assert field["review"]["readings"]["fld.finite.fixed-field"]["status"] == "scope-limited"
    assert field["mathematics"]["parts"]["disputed"] >= 1
    assert report["units"]["of"] == 4133  # --unit never shrinks the denominator


def test_lost_solution_answer_implicit_prerequisite_and_stale_import_in_disposable_map(tmp_path):
    for folder in ("tools", "schema", "commission", "library/clusters", "library/atoms/finite-fields"):
        shutil.copytree(REPO / folder, tmp_path / folder)
    for path in ("lean/Arche.lean", "lean/Arche/Lessons.lean",
                 "lean/lean-toolchain", "lean/lakefile.toml", "lean/lake-manifest.json",
                 "tests/finite_towers.lean", "lean/Arche/Lessons/FiniteTowers.lean",
                 "library/migration/target-status.json", "library/migration/crosswalk.json",
                 "library/sources/F.x11.19.json"):
        (tmp_path / path).parent.mkdir(exist_ok=True, parents=True)
        shutil.copy(REPO / path, tmp_path / path)

    def report():
        return json.loads(subprocess.check_output(
            [sys.executable, "tools/work.py", "programme", "--unit", "F.x11.19"], cwd=tmp_path))

    initial = report()
    atoms = tmp_path / "library/atoms/finite-fields"
    (atoms / "x.fld.finite.directed-union.closure.solution.yaml").unlink()
    source = tmp_path / "library/sources/F.x11.19.json"
    changed = json.loads(source.read_text())
    del changed["occurrences"]["F.x11.19.answer"]
    source.write_text(json.dumps(changed))
    proof = "fld.finite.union-field.proof"
    file = atoms / f"{proof}.yaml"
    body = yaml.safe_load(file.read_text())
    del body["requires"]
    file.write_text(yaml.safe_dump(body))
    result = report()
    field = result["editions"]["F"]
    assert field["practice"]["missing"] == initial["editions"]["F"]["practice"]["missing"] + 1
    assert field["source"]["answers"]["with_printed_answer"] == 0
    exercise = result["rows"]["F.x11.19"]
    assert exercise["demands"]["closure"]["state"] == "missing"
    assert "solution" in exercise["demands"]["closure"]["next"]
    assert exercise["evidence"][proof]["state"] == "stale"
    assert exercise["evidence"][proof]["next"]
    assert exercise["assumptions"][proof]["state"] == "unassessed"
    assert exercise["assumptions"][proof]["next"]
    assert exercise["answers"] == []
    assert exercise["unmatched"]["F.x11.19.answer"]["next"]
    assert result["complete"] is False


def test_group_hold_covers_the_batch_and_a_later_addition_keeps_its_own_owner():
    report = programme("tests/fixtures/work/simulation.jsonl", "--sources", "R",
                       "--unit", "G.actions.030", "--unit", "R.x1.6")
    actions = report["rows"]["G.actions.030"]
    assert "grp.actions.orbit-stabiliser-bijection" in actions["ids"]
    key = "M083/G.actions.030/survey/return"
    assert key not in report["allocation"]["next"]
    assert actions["tasks"][key]["blocked_by"] == ["prior"]
    assert report["allocation"]["holds"]["prior"]["issue"] == 120
    assert "prior" in actions["tasks"][key]["next"]
    assert report["groups"]["original_ids"] == 17557
    added = report["groups"]["changes"]["grp.actions.two-point-action"]
    assert added["assignment"] == "M083" and added["issue"] == 245
    assert added["added"] == ["actions"] and added["next"]
    identity = report["rows"]["R.x1.6"]
    assert identity["tasks"]["M037/R.x1.6/identity/direct"]["state"] == "finished"
    assert identity["tasks"]["M037/R.x1.6/pairing/source"]["state"] == "open"
    assert not identity["complete"]


def test_census_names_a_lost_page_and_duplicate_heading_even_when_totals_agree(tmp_path):
    base = json.loads(run_tool("work.py", "inventory", "--all").stdout)
    starts = [dict(unit=k, page=v["page"], y=v["y"]) for k, v in base["units"].items()
              if k.startswith("F.x")]
    pages = list(range(1, 237))
    pages[214] = 214
    repeated = next(r for r in starts if r["unit"] == "F.x11.19")
    starts.remove(next(r for r in starts if r["unit"] == "F.x11.18"))
    starts.append(repeated)
    candidate = tmp_path / "census.json"
    candidate.write_text(json.dumps(dict(code="F", sha256=base["editions"]["F"]["sha256"],
                                         pages=236, observed_pages=pages, starts=starts)))
    report = programme("--compare", str(candidate), "--unit", "F.p212-215")
    findings = report["census"]["findings"]
    assert {(f["kind"], f["unit"]) for f in findings} == {
        ("missing-page", "F.p212-215"), ("duplicate-page", "F.p212-215"),
        ("missing-heading", "F.x11.18"), ("duplicate-heading", "F.x11.19")}
    assert all(f["next"] and f["assignment"] == "M047" for f in findings)
    assert report["editions"]["F"]["source"]["starts"]["of"] == 151
    assert not report["complete"]


def test_miniature_can_close_then_reopen_without_changing_the_commission(tmp_path):
    journal = REPO / "tests/fixtures/work/gluing-verdicts-simulation.jsonl"
    options = ("--unit", "F.x11.19", "--assume-openings-closed", "--miniature")
    result = programme(*options, str(journal))
    mini = result["miniature"]
    assert mini["simulation"] and mini["complete"] and mini["remaining"] == {}
    assert mini["units"] == {"of": 1, "complete": 1, "unfinished": 0}
    assert mini["reading"]["page"] == "library/study/gluing.html"
    assert mini["reading"]["review"] == "unassessed"  # the real join
    assert result["rows"]["F.x11.19"]["parts"]["closure"] == "disputed"
    assert not result["complete"] and result["units"]["complete"] == 0

    events = [json.loads(line) for line in journal.read_text().splitlines()]
    damaged = tmp_path / "withheld.jsonl"

    def rehearse(events):
        damaged.write_text("".join(json.dumps(e) + "\n" for e in events))
        report = programme(*options, str(damaged))
        assert not report["miniature"]["complete"] and report["units"] == result["units"]
        return report["miniature"]["remaining"]

    pending = rehearse(events[:-1])
    assert pending["join"]["role"] == "reviewer" and pending["join"]["next"]
    proofs = next(e for e in events if e["id"] == "proof-review")
    del proofs["checks"]["top.limits.pushout.factor.proof#unique"]
    proofs["checks"]["prerequisites"] = "conditional"
    remaining = rehearse(events)
    assert remaining["top.limits.pushout.factor.proof#unique"]["state"] == "missing"
    assert remaining["prerequisites"]["state"] == "conditional"
    assert all(v["next"] and v["role"] for v in remaining.values())


def test_summary_counts_evidence_and_offers_work_without_losing_owners_or_roles():
    report = programme("tests/fixtures/work/recovery-simulation.jsonl", "--sources", "F", "--summary")
    assert "rows" not in report
    first = report["offers"][0]
    assert first["key"] == "M047/F.x11.18/locate/degree"
    assert first["assignment"] == "M047" and first["issue"] == 210
    assert first["role"] == "reviewer" and "sim-draft" in first["next"]
    assert report["editions"]["F"]["source"]["starts"]["of"] == 151
    assert report["allocation"]["counts"]["blocked"] >= 1
    assert report["allocation"]["counts"]["split"] == 2
    assert report["allocation"]["stale_verdicts"] == 2
    assert report["obligations"]["release"]["unassessed"] == report["units"]["of"]
    assert report["obligations"]["assumptions"]["conditional"] >= 1
    assert report["obligations"]["evidence"]["scope-limited"] >= 1
    assert report["obligations"]["demands"]["disputed"] >= 1
    assert report["obligations"]["demands"]["missing"] >= 1


def test_reviewer_overlap_and_a_relabelled_stale_build_block_the_comparison(tmp_path):
    fixture = REPO / "tests/fixtures/work/gluing-verdicts-simulation.jsonl"
    events = [json.loads(line) for line in fixture.read_text().splitlines()]
    for event in events:
        if event["actor"] == "Rae":
            event["actor"] = " Quinn "
        if "/proof/" in event["key"]:
            event["revision"] = "simulated-earlier-revision"
    journal = tmp_path / "conflict.jsonl"
    journal.write_text("".join(json.dumps(e) + "\n" for e in events))
    result = programme("--summary", "--miniature", str(journal))["miniature"]
    assert not result["complete"]
    assert result["remaining"]["join"]["state"] == "disputed"
    assert result["remaining"]["join"]["role"] == "reviewer"
    assert result["remaining"]["pinned-import"]["state"] == "stale"


def test_p_cluster_names_are_returns_and_can_be_claimed_without_a_private_pdf(tmp_path):
    journal = tmp_path / "returns.jsonl"
    report = programme()
    assert report["allocation"]["counts"] == {"open": 1676, "missing-source": 2457}
    for clock, cluster in enumerate(("products", "permutations", "pgroups"), 1):
        unit = f"G.{cluster}.001"
        row = report["rows"][unit]
        key = f"{row['assignment']}/{unit}/survey/return"
        assert row["tasks"][key]["state"] == "open"
        event = dict(id=cluster, type="claim", at=clock, key=key, issue=row["issue"],
                     role="writer", revision="simulation", actor="Pat", ids=row["ids"],
                     overlap="Simulation only", branch=f"codex/sim-{cluster}")
        result = run_tool("work.py", "record", str(journal), json.dumps(event), "--unit", unit)
        assert result.returncode == 0, result.stderr
        assert json.loads(result.stdout)["assigned"] == {"Pat": [key]}
    counts = programme(str(journal), "--summary")["allocation"]["counts"]
    assert counts == {"claimed": 3, "open": 1673, "missing-source": 2457}


def test_wrong_targets_do_not_supply_a_review_of_the_gluing_steps(tmp_path):
    fixture = REPO / "tests/fixtures/work/gluing-verdicts-simulation.jsonl"
    events = [json.loads(line) for line in fixture.read_text().splitlines()]
    for event in events:
        if "/proof/" in event["key"] and "ids" in event:
            event["ids"] = ["lin.maps.glue.proof"]
    journal = tmp_path / "other.jsonl"
    journal.write_text("".join(json.dumps(e) + "\n" for e in events))
    result = programme("--summary", "--miniature", str(journal))["miniature"]
    assert not result["complete"]
    assert result["remaining"]["proof"]["state"] == "disputed"
    assert "top.limits.pushout.factor.proof" in result["remaining"]["proof"]["next"]


def test_excluded_survey_needs_a_reason_and_does_not_close_the_larger_inquiry(tmp_path):
    key = "M066/M066.q01/survey/investigation"
    claim = dict(type="claim", id="q", at=1, key=key, actor="Pat", role="writer", issue=229,
                 revision="simulation", ids=["sim.bases"], branch="codex/sim-bases", overlap="Simulation")
    finish = dict(type="finish", id="f", at=2, key=key, actor="Pat", claim="q",
                  evidence="Simulated comparison", exclusion="Duplicate proposal under another name")
    path = tmp_path / "disposition.jsonl"
    path.write_text(json.dumps(claim) + "\n" + json.dumps(finish))
    result = programme(str(path), "--unit", "M066.q01")
    assert result["allocation"]["excluded"] == {key: finish["exclusion"]}
    assert result["rows"]["M066.q01"]["complete"] is False
    finish["exclusion"] = " "
    path.write_text(json.dumps(claim) + "\n" + json.dumps(finish))
    refused = run_tool("work.py", "programme", str(path))
    assert refused.returncode == 2 and "exclusion" in refused.stderr


def test_newly_discovered_unresolved_obligation_blocks_an_otherwise_complete_inquiry(tmp_path):
    fixture = REPO / "tests/fixtures/work/gluing-verdicts-simulation.jsonl"
    events = [json.loads(line) for line in fixture.read_text().splitlines()]
    events[-1]["checks"]["agreement-at-the-identified-points"] = "blocked"
    journal = tmp_path / "additional-check.jsonl"
    journal.write_text("".join(json.dumps(e) + "\n" for e in events))
    mini = programme("--summary", "--miniature", str(journal))["miniature"]
    assert mini["complete"] is False
    remaining, = mini["remaining"].values()
    assert remaining["state"] == "blocked" and "identified-points" in remaining["next"]
