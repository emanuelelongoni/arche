"""Navigate the public commission report without a private edition."""
import json
import shutil
import subprocess
import sys

from conftest import REPO, run_tool


def coverage(*args):
    result = run_tool("work.py", "coverage", *args)
    assert result.returncode == 0, result.stderr
    return json.loads(result.stdout)


RANGE = ("--edition", "F", "--passage", "F.p212-215", "--sources", "F")


def test_find_printed_answers_without_counting_them_as_more_exercises():
    edition = coverage("--edition", "F")
    assert edition["source"]["starts"] == {"of": 151, "mapped": 8, "missing": 143}
    assert edition["source"]["pages"] == 236
    assert "F.x11.19.answer" not in edition["rows"]
    region = coverage(*RANGE)
    assert region["source"]["starts"] == {"of": 20, "mapped": 4, "missing": 16}
    assert region["source"]["answers"] == {"of": 20, "with_printed_answer": 3}
    assert region["allocation"]["states"] == {"of": 21, "open": 21}
    assert region["rows"]["F.x11.19"]["assignment"] == "M047"
    assert region["rows"]["F.x11.1"]["source"] == "mapped"
    assert region["rows"]["F.x11.1"]["answers"] == []
    assert region["rows"]["F.x11.2"]["source"] == "missing"


def test_follow_the_disputed_step_and_return_to_the_same_filtered_list():
    exercise = coverage(*RANGE, "--unit", "F.x11.19")
    parts = exercise["detail"]["parts"]
    assert parts["closure"]["status"] == "disputed"
    assert parts["field"]["occurrences"] == ["F.x11.19", "F.x11.19.answer"]
    assert parts["repair"]["occurrences"] == ["arche.finite.cofinality"]
    detail = coverage(*RANGE, "--unit", "F.x11.19", "--part", "closure")
    assert detail["detail"]["problem"] == "x.fld.finite.directed-union.closure"
    assert detail["detail"]["solutions"] == ["x.fld.finite.directed-union.closure.solution"]
    step = detail["detail"]["step"]
    assert step["argument"] == "fld.finite.directed-exhaustion.witness"
    assert step["id"] == "generator"
    assert step["requires"] == "fld.finite.quoted-primitive"
    assert "primitive" in step["remaining"]
    assert detail["rows"] == coverage(*detail["return_to"])["rows"]
    assert "F.x11.1" in detail["rows"] and "F.x1.1" not in detail["rows"]
    drafted = coverage(*RANGE, "--unit", "F.x11.18", "--part", "splitting-field")
    assert drafted["detail"]["status"] == "draft"
    step = drafted["detail"]["step"]
    record = json.loads((REPO / "library/sources/F.x11.18.json").read_text())
    assert step["drafts"] and set(step["drafts"]) <= set(record["successors"].values())
    assert "every irreducible" in step["remaining"] and "n = 1" in step["remaining"]
    assert "2.24" not in step["remaining"]
    assert "11.17" in step["cross_reference"] and "2.24" in step["cross_reference"]
    assert "already" in step["cross_reference"]


def isolated_report(root):
    """Fault injection in a disposable copy of the public field material."""
    # Keep this fault fixture on the original tower exercises so unrelated
    # mapped units cannot create artificial missing atoms.
    (root / "library/sources").mkdir(parents=True)
    for exercise in (18, 19, 20):
        shutil.copy(REPO / f"library/sources/F.x11.{exercise}.json", root / "library/sources")
    for folder in ("tools", "schema", "commission", "library/clusters",
                   "library/atoms/finite-fields"):
        shutil.copytree(REPO / folder, root / folder)
    for path in ("tests/finite_towers.lean", "lean/Arche/Lessons/FiniteTowers.lean",
                 "lean/Arche.lean", "lean/Arche/Lessons.lean", "lean/lean-toolchain",
                 "lean/lakefile.toml", "lean/lake-manifest.json", "library/migration/crosswalk.json",
                 "library/migration/target-status.json"):
        (root / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(REPO / path, root / path)

    def report(*args):
        return json.loads(subprocess.check_output(
            [sys.executable, "tools/work.py", "coverage", "--edition", "F", *args], cwd=root))
    return report


def test_removing_a_solution_reopens_the_split_part_at_the_edition_total(tmp_path):
    report = isolated_report(tmp_path)
    before = report()
    assert before["practice"] == {"of": 7, "with_solution": 7, "missing": 0}
    assert before["release"]["completed"] == 0
    assert before["release"]["of"] == 212  # 61 restarted passage blocks and 151 exercise starts
    (tmp_path / "library/atoms/finite-fields/x.fld.finite.directed-union.closure.solution.yaml").unlink()
    after = report("--unit", "F.x11.19", "--part", "closure")
    assert after["practice"] == {"of": 7, "with_solution": 6, "missing": 1}
    assert after["mathematics"]["atoms"] == {"of": 52, "draft": 51, "missing": 1}
    assert after["rows"]["F.x11.19"]["unsolved"] == ["closure"]
    assert after["detail"]["solutions"] == []
    assert after["source"] == before["source"]
    assert after["release"]["completed"] == 0


def test_an_alias_and_new_group_ids_do_not_fill_a_blocked_return_batch():
    report = coverage("tests/fixtures/work/simulation.jsonl", "--cluster", "actions",
                      "--unit", "G.actions.030")
    assert report["source"]["baseline_ids"] == {"of": 891, "present": 891}
    assert "grp.actions.two-point-action" in report["source"]["added"]
    assert report["release"]["of"] == 75
    assert report["release"]["completed"] == 0
    assert report["allocation"]["states"] == {"of": 75, "open": 74, "blocked": 1}
    assert report["detail"]["allocation"]["M083/G.actions.030/survey/return"] == "blocked"
    assert "grp.actions.orbit-stabiliser-bijection" in report["detail"]["parts"]
    assert report["blueprint"]["actions"]["anchors"] == {"of": 14, "direct": 13, "alias": 1}
    assert report["blueprint"]["actions"]["aliases"]["grp.actions.orbit-stabiliser"] == [
        "grp.actions.orbit-stabiliser-bijection", "grp.actions.orbit-stabiliser-index",
        "grp.actions.orbit-stabiliser-finite-count"]


def test_one_pinned_import_can_serve_two_printed_occurrences_once():
    report = coverage(*RANGE, "--unit", "F.x11.19", "--part", "field")
    proof = report["detail"]["step"]["argument"]
    assert proof == "fld.finite.union-field.proof"
    assert report["formal"]["proofs"] == {"of": 14, "linked": 14, "import_checked": 5}
    assert report["formal"]["matched_occurrences"] == {"of": 3, "import_checked": 3}
    assert set(report["detail"]["matches"]) == {"F.x11.19", "F.x11.19.answer"}
    check = report["formal"]["checks"][proof]
    assert check["status"] == "scope-limited"
    assert check["declaration"] == "Arche.FiniteTowers.unionField"
    assert check["revision"].startswith("f2df63e5")
    assert report["release"]["completed"] == 0


def test_changed_statement_and_pin_invalidate_only_the_relevant_reading_or_import(tmp_path):
    report = isolated_report(tmp_path)
    before = report()
    problem = "x.fld.finite.directed-union.field"
    review = before["review"]
    assert review["atoms"] == {"of": 52, "scope-limited": 2, "unassessed": 50}
    assert review["readings"][problem]["revision"].startswith("c19d10d7")
    assert review["readings"][problem]["integration"].startswith("e66d5a7b")
    assert review["readings"][problem]["role"] == "independent"
    changed = tmp_path / "library/atoms/finite-fields" / (problem + ".yaml")
    changed.write_text(changed.read_text().replace("aⱼ ∣ aₖ", "aₖ ∣ aⱼ"))
    repaired = report()
    assert repaired["review"]["readings"][problem]["status"] == "stale"
    assert repaired["review"]["readings"]["fld.finite.fixed-field"]["status"] == "scope-limited"
    assert repaired["formal"]["proofs"]["import_checked"] == 1
    assert repaired["formal"]["matched_occurrences"]["import_checked"] == 0
    (tmp_path / "lean/lean-toolchain").write_text("changed pin")
    stale = report()
    assert stale["formal"]["proofs"]["import_checked"] == 0
    assert stale["formal"]["checks"]["fld.finite.union-field.proof"]["status"] == "stale"
    assert stale["review"] == repaired["review"]


def test_a_missing_argument_is_named_even_while_the_solution_file_exists(tmp_path):
    report = isolated_report(tmp_path)
    (tmp_path / "library/atoms/finite-fields/fld.finite.union-field.proof.yaml").unlink()
    result = report("--unit", "F.x11.19", "--part", "field")
    assert result["rows"]["F.x11.19"]["parts"]["field"] == "missing"
    assert result["detail"]["step"]["argument"] == "fld.finite.union-field.proof"
    assert result["detail"]["step"]["id"] == "together"
    assert result["formal"]["checks"]["fld.finite.union-field.proof"]["status"] == "stale"
    assert result["formal"]["matched_occurrences"]["import_checked"] == 0
    assert result["practice"]["with_solution"] == 7
    assert result["mathematics"]["parts"] == {"of": 8, "missing": 1, "draft": 6, "disputed": 1}


def test_smiths_two_challenges_share_a_passage_without_a_numbered_start():
    report = coverage("--edition", "S", "--passage", "S.p132-135", "--unit", "S.p132-135")
    assert report["source"]["starts"] == {"of": 0}
    assert report["source"]["informal"] == ["S.p132-135.q01", "S.p132-135.q02"]
    assert report["release"]["of"] == 1
    assert report["mathematics"]["atoms"] == {"of": 23, "draft": 23}
    assert report["formal"]["proofs"]["linked"] == 2
    assert report["detail"]["informal"]["S.p132-135.q01"]["parts"]["intact"]["solutions"] == [
        "cat.products.readings.solution"]
    swap = report["detail"]["informal"]["S.p132-135.q02"]["parts"]
    assert report["formal"]["checks"]["cat.products.crossed.proof"]["status"] == "scope-limited"
    assert swap["intact"]["step"]["id"] == "inverse"
    assert swap["intact"]["match_status"] == "matched"
    assert swap["intact"]["solutions"] == ["cat.products.swap.solution"]
    assert swap["rehearsal"]["solutions"] == ["cat.products.rehearsal.solution"]
    assert swap["desks"]["solutions"] == ["cat.products.desks.solution"]


def test_journal_disposition_is_separate_from_release_and_lost_source_access(tmp_path):
    journal = tmp_path / "private-work-log"
    shutil.copy(REPO / "tests/fixtures/work/simulation.jsonl", journal)
    region = ("--edition", "R", "--passage", "R.p037-040")
    focused = coverage(str(journal), *region, "--unit", "R.x1.6")
    allocation = focused["rows"]["R.x1.6"]["allocation"]
    assert allocation["M037/R.x1.6/identity/direct"] == "finished"
    assert allocation["M037/R.x1.6/pairing/source"] == "missing-source"
    assert focused["allocation"]["next"] == []
    assert focused["release"]["completed"] == 0
    assert "private-work-log" not in json.dumps(focused)
    accessible = coverage(str(journal), *focused["return_to"], "--sources", "R")
    assert "M037/R.x1.6/pairing/source" in accessible["allocation"]["next"]
    assert accessible["release"] == focused["release"]


def test_unfinished_source_reconstruction_is_visible_from_the_short_edition_report(tmp_path):
    report = coverage("--edition", "F", "--summary")
    assert "rows" not in report
    assert report["unsolved"] == {}
    assert report["mathematics"]["parts"] == {"of": 32, "disputed": 1, "draft": 31}
    assert report["source"]["passages"] == {"of": 61, "partial": 15, "missing": 46}
    assert report["release"]["unassessed"] == 212
    # Reopen the step in a disposable copy. The summary has to name it again.
    reopened = isolated_report(tmp_path)
    path = tmp_path / "commission/coverage/F.x11.18.json"
    notes = json.loads(path.read_text())
    notes["parts"]["splitting-field"]["status"] = "missing"
    path.write_text(json.dumps(notes))
    report = reopened("--summary")
    assert "rows" not in report
    assert report["unsolved"] == {"F.x11.18": ["splitting-field"]}
    assert report["mathematics"]["parts"]["missing"] == 1


def test_a_legacy_id_can_be_inspected_without_changing_the_list():
    atom = "grp.actions.orbit-counting.proof-count-pairs-two-ways"
    focused = coverage("--cluster", "actions", "--unit", "G.actions.030", "--part", atom)
    assert focused["detail"]["id"] == atom
    assert focused["detail"]["kind"] == "proof"
    assert focused["detail"]["proves"] == "grp.actions.orbit-counting"
    assert focused["rows"] == coverage(*focused["return_to"])["rows"]


def test_a_failed_import_and_a_writer_briefed_reading_keep_their_own_scope(tmp_path):
    report = isolated_report(tmp_path)
    path = tmp_path / "commission/coverage/F.x11.19.json"
    fixture = json.loads(path.read_text())
    proof = "fld.finite.union-field.proof"
    task = "x.fld.finite.directed-union.field"
    fixture["imports"][proof]["result"] = "failed"
    fixture["readings"][task]["role"] = "writer-briefed"
    path.write_text(json.dumps(fixture))
    outcome = report()
    assert outcome["formal"]["checks"][proof]["status"] == "failed"
    assert outcome["formal"]["proofs"]["import_checked"] == 0
    assert outcome["formal"]["matched_occurrences"]["import_checked"] == 0
    assert outcome["review"]["atoms"]["writer-briefed"] == 1
    assert outcome["review"]["atoms"]["scope-limited"] == 1
    assert outcome["release"]["completed"] == 0


def test_moving_a_printed_match_to_another_step_loses_both_uses(tmp_path):
    report = isolated_report(tmp_path)
    path = tmp_path / "commission/coverage/F.x11.19.json"
    fixture = json.loads(path.read_text())
    fixture["parts"]["field"]["step"]["id"] = "field"
    path.write_text(json.dumps(fixture))
    outcome = report("--unit", "F.x11.19", "--part", "field")
    assert outcome["detail"]["match_status"] == "stale"
    assert outcome["formal"]["matched_occurrences"] == {"of": 2, "import_checked": 0}
    assert outcome["formal"]["proofs"]["import_checked"] == 1


def test_a_changed_step_output_invalidates_the_occurrence_match_itself(tmp_path):
    report = isolated_report(tmp_path)
    proof = "fld.finite.union-field.proof"
    path = tmp_path / "library/atoms/finite-fields" / (proof + ".yaml")
    path.write_text(path.read_text().replace("admits both inputs", "admits only one input"))
    outcome = report("--unit", "F.x11.19", "--part", "field")
    assert outcome["detail"]["step"]["output"] == "The common multiple admits only one input."
    assert outcome["detail"]["match_status"] == "stale"
    assert outcome["formal"]["checks"][proof]["status"] == "stale"
    assert outcome["formal"]["matched_occurrences"]["import_checked"] == 0


def test_topology_passage_keeps_original_practice_separate_from_numbered_starts():
    region = ("--edition", "B", "--passage", "B.p079-082", "--unit", "B.p079-082")
    report = coverage(*region)
    assert report["source"]["starts"] == {"of": 0}
    assert report["source"]["informal"] == []
    assert report["source"]["passage_maps"] == ["B.p079-082.squares"]
    rows = report["detail"]["passage_maps"]["B.p079-082.squares"]["occurrences"]
    assert rows["arche.topology.practice"]["role"] == "original-practice"
    assert "pdf" not in rows["arche.topology.practice"]
    assert report["rows"]["B.p079-082"]["source"] == "partial"
    assert report["practice"] == {"of": 2, "with_solution": 2, "missing": 0}
    part = coverage(*region, "--part", "B.p079-082.squares/gluing")
    assert part["detail"]["problem"] == "x.top.limits.gluing"
    assert part["detail"]["solutions"] == ["x.top.limits.gluing.solution"]
    assert coverage("--edition", "B")["source"]["starts"]["of"] == 82


def test_topology_public_imports_remain_separate_from_independent_review():
    report = coverage("--edition", "B", "--passage", "B.p079-082")
    checks = report["formal"]["checks"]
    for proof, declaration in [
        ("pullback.test", "pullTest"), ("pushout.test", "pushTest"),
        ("pullback.factor", "pullLift"), ("pushout.factor", "pushDesc"),
        ("pullback.coarsest", "coarsest"), ("pushout.finest", "finest"),
        ("gluing.points", "threePoints"), ("records", "elementaryRecord"),
    ]:
        check = checks[f"top.limits.{proof}.proof"]
        assert check["status"] == "scope-limited"
        assert check["declaration"] == "Arche.TopologyTests." + declaration
    assert report["release"]["completed"] == 0


def test_later_square_pages_refer_back_without_recounting_the_owner():
    owner, later = "B.p079-082", "B.p083-086"
    unit = owner + ".squares"
    child = coverage("--edition", "B", "--passage", later)
    link = child["rows"][later]["backlinks"][unit]
    assert link == {"owner": owner, "occurrences": [later + ".pushout", later + ".general"]}
    # Only the later, independent attachment map contributes here.
    assert child["source"]["passage_maps"] == [later + ".attachment"]
    assert child["source"]["starts"]["of"] == 0
    assert child["practice"] == {"of": 2, "with_solution": 2, "missing": 0}
    assert child["mathematics"]["atoms"] == {"draft": 7, "of": 7}
    assert child["formal"]["proofs"] == {"of": 1, "linked": 1, "import_checked": 1}
    check = child["formal"]["checks"]["top.limits.attachment.transfer.proof"]
    assert check["status"] == "scope-limited"
    assert check["declaration"] == "Arche.TopologyTests.carryReading"
    result = coverage("--edition", "B", "--passage", link["owner"], "--unit", link["owner"])
    printed = result["detail"]["passage_maps"][unit]["occurrences"]
    assert [printed[key]["pdf"] for key in link["occurrences"]] == [[83, 83], [86, 86]]
    edition = coverage("--edition", "B")
    assert edition["rows"][later]["backlinks"][unit] == link
    assert edition["source"]["passage_maps"].count(unit) == 1
    assert edition["source"]["starts"]["of"] == 82


def test_finite_generator_quote_keeps_the_printed_argument_open():
    unit = "F.p208-211.frobenius"
    report = coverage("--edition", "F", "--unit", "F.p208-211", "--passage", "F.p208-211")
    passage = report["detail"]["passage_maps"][unit]
    theorem = passage["occurrences"][unit]
    assert (theorem["pdf"], theorem["printed"], theorem["label"]) == (
        [208, 209], [215, 216], "Theorem 11.13")
    assert "proof" in passage["gaps"]
    assert passage["guide"] == "library/evidence/frobenius.md"
    assert report["formal"]["proofs"]["of"] == 0
    assert report["release"]["completed"] == 0


def test_smith_earlier_comparison_stays_with_its_own_source_passage():
    report = coverage("--edition", "S", "--passage", "S.p120-123", "--unit", "S.p120-123")
    assert "S.p120-123.order" in report["source"]["passage_maps"]
    assert report["rows"]["S.p120-123"]["source"] == "partial"
    earlier = report["detail"]["passage_maps"]["S.p120-123.order"]["occurrences"]
    assert earlier["S.p120-123.order"]["parts"] == ["order", "reversal"]
    assert earlier["S.p120-123.order"]["pdf"] == [123, 123]
    assert report["formal"]["proofs"]["linked"] == 1
    assert report["formal"]["checks"]["cat.products.order.proof"]["status"] == "scope-limited"


def test_numbered_continuations_and_distant_answers_link_to_the_owner_without_credit():
    for passage, unit, owner, occurrence, practice, proofs in (
        ("A.p522-522", "A.xVIII.1.19", "A.p518-521", "A.xVIII.1.19", 4, 2),
        ("L.p475-478", "L.x7.23", "L.p301-304", "L.x7.23.answer", 0, 0),
    ):
        later = coverage("--edition", passage[0], "--passage", passage, "--unit", passage)
        assert later["detail"]["backlinks"][unit] == {"owner": owner, "occurrences": [occurrence]}
        assert unit not in later["rows"]
        assert later["practice"]["of"] == practice
        assert later["formal"]["proofs"]["of"] == proofs
        original = coverage("--edition", passage[0], "--passage", owner, "--unit", unit)
        first, last = original["detail"]["occurrences"][occurrence]["pdf"]
        assert first <= int(passage[3:6]) <= last
        assert original["practice"]["of"] > 0


def test_import_follows_local_certificates_and_retains_historical_results(tmp_path):
    report = isolated_report(tmp_path)
    for path in ("library/sources/F.x11.1.json", "lean/Arche/Lessons/Subfields.lean",
                 "tests/subfields.lean"):
        shutil.copy(REPO / path, tmp_path / path)
    proof = "fld.finite.divisors.proof"
    before = report()["formal"]["checks"][proof]
    assert before["status"] == "scope-limited"
    dependency = tmp_path / "lean/Arche/Lessons/FiniteTowers.lean"
    dependency.write_text(dependency.read_text() + "\n-- Test mutation\n")
    stale = report()["formal"]["checks"][proof]
    assert stale["status"] == "stale"
    assert stale["result"] == "passed" and stale["revision"] == before["revision"]
    assert stale["scope"] == before["scope"]
    dependency.unlink()
    assert report()["formal"]["checks"][proof]["status"] == "stale"


def test_transitive_import_change_or_absent_snapshot_cannot_inherit_a_pass(tmp_path):
    isolated_report(tmp_path)
    for path in ("library/sources/B.p094-097.infinity.json", "tests/infinity.lean",
                 "lean/Arche/Lessons/Infinity.lean", "lean/Arche/Lessons/Windows.lean",
                 "lean/Arche/Lessons/SineCurve.lean"):
        shutil.copy(REPO / path, tmp_path / path)
    shutil.copytree(REPO / "library/atoms/top-infinity", tmp_path / "library/atoms/top-infinity")

    def evidence():
        result = subprocess.check_output([sys.executable, "tools/work.py", "coverage",
                                          "--edition", "B", "--passage", "B.p094-097"], cwd=tmp_path)
        return json.loads(result)["formal"]["checks"]["top.infinity.old-limits.proof"]

    before = evidence()
    assert before["status"] == "scope-limited"
    dependency = tmp_path / "lean/Arche/Lessons/SineCurve.lean"
    source = dependency.read_text()
    dependency.write_text(source + "\n-- Test-only dependency change\n")
    stale = evidence()
    assert stale["status"] == "stale"
    assert stale["current_inputs"]["sha256"] == before["sha256"]
    assert stale["current_inputs"]["local_imports"] != stale["local_imports"]
    dependency.write_text(source)
    journal = tmp_path / "commission/coverage/B.p094-097.infinity.json"
    old = json.loads(journal.read_text())
    del old["imports"]["top.infinity.old-limits.proof"]["local_imports"]
    journal.write_text(json.dumps(old))
    assert evidence()["status"] == "stale"


def test_unknown_local_import_format_cannot_be_compared_as_version_one(tmp_path):
    report = isolated_report(tmp_path)
    for path in ("library/sources/F.x11.1.json", "lean/Arche/Lessons/Subfields.lean",
                 "tests/subfields.lean"):
        shutil.copy(REPO / path, tmp_path / path)
    proof = "fld.finite.divisors.proof"
    journal = tmp_path / "commission/coverage/F.x11.1.json"
    changed = json.loads(journal.read_text())
    changed["imports"][proof]["local_imports"]["version"] = True
    journal.write_text(json.dumps(changed))
    assert report()["formal"]["checks"][proof]["status"] == "stale"


def test_public_import_needs_a_route_to_the_certificate_not_an_unchanged_index(tmp_path):
    report = isolated_report(tmp_path)
    proof = "fld.finite.union-field.proof"

    def status():
        return report()["formal"]["checks"][proof]["status"]

    assert status() == "scope-limited"
    index = tmp_path / "lean/Arche/Lessons.lean"
    index.write_text("import Arche.Lessons.FiniteTowers\n")
    assert status() == "scope-limited"
    public = tmp_path / "lean/Arche.lean"
    public.write_text("import Arche.Anchors\n-- import Arche.Lessons\n")
    assert status() == "stale"
    public.write_text("import Arche.Lessons\n")
    index.write_text("/-\nimport Arche.Lessons.FiniteTowers\n-/\n")
    assert status() == "stale"
