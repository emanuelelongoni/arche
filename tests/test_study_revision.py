"""Exercise the local reassembly command against editable copies of real readings."""
import json
import shutil
import subprocess
import sys

import pytest

from conftest import REPO, run_tool


@pytest.fixture
def checkout(tmp_path):
    for folder in ("tools", "library/study", "library/evidence/revisions",
                   "library/evidence/routes", "library/atoms/actions"):
        shutil.copytree(REPO / folder, tmp_path / folder)
    for cluster in ("cosets", "foundations", "techniques", "linear", "extensions", "linear-maps"):
        (tmp_path / "library/atoms" / cluster).symlink_to(REPO / "library/atoms" / cluster)
    (tmp_path / "lean").mkdir()
    (tmp_path / "lean/Arche").mkdir()
    for path in ("lean/Arche/Lessons", "tests"):
        (tmp_path / path).symlink_to(REPO / path)
    for pin in ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "Arche.lean", "Arche/Lessons.lean"):
        shutil.copyfile(REPO / "lean" / pin, tmp_path / "lean" / pin)
    return tmp_path


def build(root, *args):
    return subprocess.run([sys.executable, "tools/study_revision.py", *args],
                          cwd=root, capture_output=True, text=True)


def read(root, *args):
    result = build(root, *args)
    assert result.returncode == 0, result.stderr
    page = root / result.stdout.strip()
    data = page.with_suffix(".json")
    return page.read_text(), data, json.loads(data.read_text())["checks"]


def test_replacing_one_inspected_argument_cannot_inherit_its_reading(checkout):
    a = "grp.actions.orbit-counting.proof-count-pairs-two-ways"
    b = "grp.actions.orbit-counting.proof-reduce-to-one-orbit"
    route = ("--route", "orbit-counting")
    _, before, prior = read(checkout, *route)
    # Test-only note on the old reading, never a catalogue verdict.
    previous = json.loads(before.read_text())
    previous["checks"][a]["review"] = "previous-example-verdict"
    before.write_text(json.dumps(previous))
    proof = checkout / "library/atoms/actions" / (a + ".yaml")
    proof.write_text(proof.read_text().replace("Count the pairs", "Sort the pairs"))
    html, _, after = read(checkout, *route, "--since", before)
    assert after[a]["state"] == "recheck"
    assert after[a]["basis"] != prior[a]["basis"]
    assert "previous-example-verdict" not in html + json.dumps(after)
    assert after[a + ".lesson"]["state"] == "recheck"
    assert after[b + ".lesson"]["state"] == "unchanged"
    assert after[b]["state"] == "unchanged"
    assert after[b]["basis"] == prior[b]["basis"]
    assert "Independent reading" in html and "recheck" in html
    assert prior[a]["basis"][:16] in html
    assert "Arche.OrbitCounting.countFirst" in html and "Arche.OrbitCounting.splitFirst" in html


@pytest.mark.parametrize("route,work,formal", [
    ((), "proof", "proof.lean"),
    (("--route", "orbit-counting"), "grp.actions.orbit-counting.proof-count-pairs-two-ways",
     "grp.actions.orbit-counting.proof-count-pairs-two-ways.lean"),
])
def test_pin_change_reopens_formal_evidence_but_keeps_the_mathematical_inputs(checkout, route, work, formal):
    _, before, prior = read(checkout, *route)
    pin = checkout / "lean/lakefile.toml"
    pin.write_text(pin.read_text().replace("6ebcce37", "01234567"))
    html, _, after = read(checkout, *route, "--since", before)
    assert after[formal]["state"] == "recheck"
    assert after[formal]["basis"] != prior[formal]["basis"]
    assert after[work]["state"] == "unchanged"
    assert "lakefile.toml" in html
    assert "build passed" not in html


def test_a_wording_edit_reopens_the_transition_but_keeps_the_proof(checkout):
    _, before, prior = read(checkout)
    page = checkout / "library/study/conjugators.html"
    page.write_text(page.read_text().replace("Fill in the missing inclusion", "Supply the missing inclusion"))
    _, _, after = read(checkout, "--since", before)
    for check in ("join", "lesson"):
        assert after[check]["state"] == "recheck"
        assert "Exercise" in " ".join(after[check]["causes"])
    for check in ("hypothesis", "witness", "proof", "proof.lean", "finite"):
        assert after[check]["state"] == "unchanged"
        assert after[check]["basis"] == prior[check]["basis"]


def test_a_misplaced_hypothesis_cannot_publish_the_old_solution_as_a_repair(checkout):
    page = checkout / "library/study/conjugators.html"
    page.write_text(page.read_text().replace("for every x ∈ G", "for one x ∈ G"))
    result = build(checkout)
    assert result.returncode != 0
    assert "hypothesis" in result.stderr
    assert not (checkout / "build/study").exists()


def test_a_retired_target_resolves_to_each_named_successor_or_stops_reassembly(checkout):
    _, before, _ = read(checkout, "--scope", "one")
    _, after, _ = read(checkout, "--scope", "every", "--since", before)
    old = json.loads(before.read_text())
    current = json.loads(after.read_text())
    assert old["target"] == current["retired"]
    assert current["successors"] == {
        "one": "grp.cosets.false-one-sided-containment",
        "every": "x.grp.cosets.normal-subgroups.04",
    }
    assert current["target"] == "x.grp.cosets.normal-subgroups.04"
    ledger = checkout / "library/evidence/revisions/conjugators.json"
    ledger.write_text(ledger.read_text().replace("x.grp.cosets.normal-subgroups.04", "M009.which-marks", 1))
    result = build(checkout, "--since", before)
    assert result.returncode != 0 and "successor" in result.stderr
    assert old == json.loads(before.read_text())


def test_a_swapped_certificate_is_refused_before_rendering_an_inspector(checkout):
    page = checkout / "library/study/orbit-counting.html"
    page.write_text(page.read_text().replace("Arche.OrbitCounting.countFirst", "Arche.OrbitCounting.splitFirst"))
    result = build(checkout, "--route", "orbit-counting")
    assert result.returncode != 0
    assert "countFirst" in result.stderr
    assert not (checkout / "build/study").exists()


def test_catalogue_rejects_an_exercise_linked_to_the_other_answer(tmp_path):
    page = tmp_path / "conjugators.html"
    source = (REPO / "library/study" / page.name).read_text()
    page.write_text(source.replace("x.grp.cosets.normal-subgroups.04.solution.yaml",
                                   "grp.cosets.false-one-sided-containment.witness.yaml"))
    result = run_tool("validate_atoms.py", "--study", str(page))
    assert result.returncode != 0
    assert "x.grp.cosets.normal-subgroups.04.solution" in result.stderr


def test_an_old_report_cannot_inject_notes_into_a_shared_rebuild(checkout):
    _, before, _ = read(checkout, "--route", "orbit-counting")
    old = json.loads(before.read_text())
    old["checks"]["grp.actions.orbit-counting.proof-reduce-to-one-orbit"]["basis"] = "private-note"
    before.write_text(json.dumps(old))
    result = build(checkout, "--route", "orbit-counting", "--since", before)
    assert result.returncode != 0
    assert "private-note" not in result.stderr


@pytest.mark.parametrize("edit", ["swapped", "duplicate", "ambiguous", "misplaced", "wrong-help", "default"])
def test_a_rebuild_refuses_help_that_the_browser_would_show_for_the_wrong_question(checkout, edit):
    _, before, _ = read(checkout, "--scope", "every")
    page = checkout / "library/study/conjugators.html"
    source = page.read_text()
    one, every = '<div data-scope="one">', '<div data-scope="every">'
    if edit == "swapped":
        altered = source.replace(one, "TEMP").replace(every, one).replace("TEMP", every)
    elif edit == "duplicate":
        altered = source.replace(one, one + "</div>" + one)
    elif edit == "ambiguous":
        altered = source.replace(every, '<div data-scope="one" data-scope="every">')
    elif edit == "misplaced":
        altered = source.replace("<!-- reading:every-solution -->",
                                 "</div><!-- reading:every-solution -->").replace(
                                     "<!-- /reading:every-solution -->", "<!-- /reading:every-solution --><div>")
    elif edit == "default":
        altered = source.replace('data-default="every"', 'data-default="one"')
    else:
        altered = source.replace('data-help="first"', 'data-help="second"', 1)
    page.write_text(altered)
    result = build(checkout, "--scope", "every", "--since", before)
    assert result.returncode != 0 and "scope" in result.stderr
    assert list((checkout / "build/study").glob("*.html")) == [before.with_suffix(".html")]


@pytest.mark.parametrize("route,importer,missing", [
    ((), "Arche.lean", "Arche.Lessons"),
    (("--route", "orbit-counting"), "Arche.lean", "Arche.Lessons"),
    (("--route", "orbit-trace"), "Arche/Lessons.lean", "Arche.Lessons.Actions.OrbitTrace"),
])
def test_a_disconnected_project_import_stops_the_preview(checkout, route, importer, missing):
    _, before, _ = read(checkout, *route)
    path = checkout / "lean" / importer
    path.write_text(path.read_text().replace(f"import {missing}\n", ""))
    result = build(checkout, *route, "--since", before)
    assert result.returncode != 0
    assert "import" in result.stderr and missing in result.stderr
    assert list((checkout / "build/study").glob("*.html")) == [before.with_suffix(".html")]


def test_attachment_rechecks_both_identities_but_preserves_the_printed_construction(checkout):
    shutil.copytree(REPO / "library/atoms/top-limits", checkout / "library/atoms/top-limits")
    route = ("--route", "attachment")
    html, before, checks = read(checkout, *route)
    assert "refuted" in html and "recheck" in html
    assert checks["construction"]["state"] == "unchanged"
    for key in ("pushout", "pullback", "transfer", "practice"):
        assert checks[key]["state"] == "recheck"
    # A subsequent change on only one side must follow the actual dependency.
    old = checkout / "library/atoms/top-limits/top.limits.pullback.coarsest.yaml"
    old.write_text(old.read_text().replace("coarsest topology", "coarsest admissible topology"))
    _, _, changed = read(checkout, *route, "--since", before)
    for key in ("pullback", "transfer", "transfer.lean", "practice", "practice.lean"):
        assert changed[key]["state"] == "recheck"
    for key in ("construction", "pushout", "lamp"):
        assert changed[key]["state"] == "unchanged"


def test_catalogue_rejects_reversing_the_extremum_in_the_repaired_answer(tmp_path):
    page = tmp_path / "attachment.html"
    source = (REPO / "library/study" / page.name).read_text()
    page.write_text(source.replace(">finest</strong>", ">coarsest</strong>", 1))
    result = run_tool("validate_atoms.py", "--study", str(page))
    assert result.returncode != 0 and "top.limits.pushout.finest" in result.stderr


def test_a_refuted_claim_cannot_be_a_live_input_to_the_transfer(checkout):
    folder = checkout / "library/atoms/top-limits"
    shutil.copytree(REPO / "library/atoms/top-limits", folder)
    proof = folder / "top.limits.attachment.transfer.proof.yaml"
    proof.write_text(proof.read_text().replace("pullback.coarsest", "pullback.finest"))
    result = build(checkout, "--route", "attachment")
    assert result.returncode != 0 and "pullback.coarsest" in result.stderr
    assert not (checkout / "build/study").exists()


def test_swapped_rule_labels_cannot_leave_the_wrong_identities_in_place(checkout):
    shutil.copytree(REPO / "library/atoms/top-limits", checkout / "library/atoms/top-limits")
    page = checkout / "library/study/attachment.html"
    into = '<strong data-rule="top.limits.pullback.coarsest">coarsest</strong>'
    out = '<strong data-rule="top.limits.pushout.finest">finest</strong>'
    source = page.read_text().replace(into, "SWAP", 1).replace(out, into, 1)
    page.write_text(source.replace("SWAP", out))
    result = build(checkout, "--route", "attachment")
    assert result.returncode != 0 and "attachment" in result.stderr
    assert not (checkout / "build/study").exists()


def test_a_changed_open_set_reminder_reopens_the_reading_without_invalidating_lean(checkout):
    shutil.copytree(REPO / "library/atoms/top-limits", checkout / "library/atoms/top-limits")
    route = ("--route", "attachment")
    _, before, _ = read(checkout, *route)
    page = checkout / "library/study/attachment.html"
    page.write_text(page.read_text().replace("Gather <em>all</em>", "Collect <em>all</em>"))
    _, _, checks = read(checkout, *route, "--since", before)
    assert checks["return"]["state"] == "recheck"
    assert checks["transfer.lean"]["state"] == "unchanged"


def test_one_way_unit_test_cannot_be_substituted_for_the_generator_proof(tmp_path):
    page = tmp_path / "one-way.html"
    source = (REPO / "library/study" / page.name).read_text()
    page.write_text(source.replace("OneWay.symmetricTest", "OneWay.reversible"))
    result = run_tool("validate_atoms.py", "--study", str(page))
    assert result.returncode != 0
    assert "OneWay.symmetricTest" in result.stderr


def test_changed_inverse_exercise_reopens_the_return_but_not_the_unit_group(checkout):
    route = ("--route", "one-way")
    _, before, prior = read(checkout, *route)
    source = checkout / "library/study/conjugators.html"
    source.write_text(source.read_text().replace("Fill in the missing inclusion", "Supply the missing inclusion"))
    _, _, after = read(checkout, *route, "--since", before)
    assert after["repairs"]["state"] == "recheck"
    assert after["repairs"]["basis"] != prior["repairs"]["basis"]
    assert after["grp.cosets.one-way-units.proof"]["state"] == "unchanged"
    assert after["grp.cosets.one-way-units.proof.lean"]["state"] == "unchanged"


@pytest.mark.parametrize("command,lesson,part", [
    ("product_reading.py", "pair-codes", "dial"),
    ("function_reading.py", "family", "rectangle"),
    ("study_revision.py", "conjugators", "every-exercise"),
])
def test_an_empty_marked_question_cannot_be_published_as_a_complete_reading(checkout, command, lesson, part):
    path = checkout / "library/study" / (lesson + ".html")
    start, stop = f"<!-- reading:{part} -->", f"<!-- /reading:{part} -->"
    before, rest = path.read_text().split(start)
    _, after = rest.split(stop)
    path.write_text(before + start + "\n  " + stop + after)
    result = subprocess.run([sys.executable, "tools/" + command], cwd=checkout,
                            capture_output=True, text=True)
    assert result.returncode
    assert not list((checkout / "build/study").glob("*.html"))
