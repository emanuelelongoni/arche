"""Public work route for locating a claim. No private edition is needed."""
import json
from pathlib import Path

import pytest
import yaml

from conftest import REPO, run_tool


UNIT = "F.x11.19"
ANSWER = UNIT + ".answer"
REPAIR = "arche.finite.cofinality"
TASK = "x.fld.finite.directed-union"
SHA = "3430442f020d6384413eaf9d63de56a938bca5e6fc94f37db7b18245eb151e68"


def trace(key, *args, status=0):
    result = run_tool("source.py", key, *args)
    assert result.returncode == status, result.stdout + result.stderr
    return json.loads(result.stdout)


@pytest.mark.parametrize("claim, examples", [
    ("fld.fixing.shortcut", {
        "cat.polarity.lost": ("cat.polarity.rectangle", "Arche.Polarity.counterexample"),
        "fld.fixing.shortcut.witness": ("grp.order.galois-connection", "Arche.Fixing.wrongReturn"),
    }),
    ("fld.cube.short", {
        "fld.cube.short.witness": ("fld.cube.recover", "Arche.CubeRoutes.missing"),
    }),
    ("fld.cube.commute", {
        "fld.cube.commute.witness": ("fld.cube.series", "Arche.CubeRoutes.nonabelian"),
    }),
])
def test_follow_a_proposal_to_each_witness_and_back_across_editions(claim, examples):
    proposal = trace(claim)["atoms"][claim]
    assert proposal["kind"] == "refuted-claim"
    assert proposal["refuted_by"] == sorted(examples)
    for key in proposal["refuted_by"]:
        witness = trace(key)["atoms"][key]
        assert witness["refutes"] == claim
        premise, declaration = examples[key]
        required = {edge["atom"] for edge in witness["requires"]}
        assert premise in required and claim not in required
        assert witness["lean"]["declaration"] == declaration
        assert witness["status"] == "draft"


def test_trace_disputed_prompt_through_split_to_all_appearances():
    report = trace(UNIT)
    assert report["edition"]["code"] == "F"
    assert report["edition"]["version"] == "2.0.0"
    assert report["edition"]["sha256"] == SHA
    prompt = report["occurrences"][UNIT]
    assert (prompt["pdf"], prompt["printed"], prompt["y"]) == ([215, 215], [222, 222], 158.4)
    assert prompt["role"] == "prompt"
    assert report["occurrences"][ANSWER]["y"] == 206.9
    assert report["occurrences"][ANSWER]["role"] == "supplied-answer"
    assert report["occurrences"][REPAIR]["role"] == "suggested-correction"
    assert "pdf" not in report["occurrences"][REPAIR]
    assert report["private"] == "not-requested"
    assert report["assignment"] == "M047"
    assert "witness" in report["gaps"]
    assert {TASK, TASK + ".field", TASK + ".repair"} <= set(report["atoms"])
    assert report["atoms"][TASK]["status"] == "draft"
    assert report["atoms"][TASK]["kind"] == "problem"
    assert report["atoms"][TASK]["body"]
    back = trace(TASK + ".field")
    assert set(back["appearances"]) == {UNIT, ANSWER}
    assert back["occurrences"] == report["occurrences"]
    assert trace(TASK + ".repair")["appearances"] == [REPAIR]


def test_private_copy_failure_preserves_the_public_route_without_echoing_input(tmp_path):
    copy = tmp_path / "secret-edition.pdf"
    absent = trace(UNIT, "--copy", str(copy), status=1)
    assert absent["private"] == "unavailable"
    copy.write_bytes(b"private edition text")
    changed = trace(UNIT, "--copy", str(copy), status=1)
    assert changed["private"] == "changed-edition"
    for report in absent, changed:
        assert report["occurrences"][UNIT]["pdf"] == [215, 215]
        assert "locator" not in report
        assert "private edition text" not in str(report)
        assert "secret-edition" not in str(report)


HEADING = "tests/fixtures/source/heading.json"
READING = "tests/fixtures/source/reading.json"


def test_reconcile_independent_imports_in_either_order_without_counting_twice():
    result = trace(UNIT, "--import", HEADING, "--import", READING)
    assert result["aliases"]["roman-iv.11.19.task"] == UNIT
    assert result["aliases"]["roman-iv.11.19.reply"] == ANSWER
    assert result["missing"] == {}
    assert result == trace(UNIT, "--import", READING, "--import", HEADING, "--import", READING)
    assert result["gaps"]["witness"]


def test_import_exposes_the_missing_part_separately_from_mathematical_gaps():
    result = trace(UNIT, "--import", READING, status=1)
    assert result["missing"] == {UNIT: ["intact"]}
    assert "witness" in result["gaps"]


def test_changed_edition_cannot_keep_a_locator_even_if_every_heading_matches(tmp_path):
    other = tmp_path / "other.json"
    reading = json.loads(Path(READING).read_text())
    reading["sha256"] = "1" * 64
    other.write_text(json.dumps(reading))
    result = trace(UNIT, "--import", HEADING, "--import", str(other), status=1)
    assert result["error"] == "changed-edition"
    assert "aliases" not in result


@pytest.mark.parametrize("change, error", [
    ({"y": 206.9}, "unmatched-heading"),
    ({"pdf": [215, 216]}, "unmatched-heading"),
    ({"id": UNIT}, "conflicting-alias"),
    ({"parts": {"field": TASK + ".repair"}}, "conflicting-target"),
    ({"id": "/secret/example.pdf"}, "invalid-import"),
])
def test_conflicting_import_cannot_redirect_a_source(tmp_path, change, error):
    reading = json.loads(Path(READING).read_text())
    row = reading["occurrences"][1 if "id" in change else 0]
    row.update(change)
    candidate = tmp_path / "import.json"
    candidate.write_text(json.dumps(reading))
    result = trace(UNIT, "--import", HEADING, "--import", str(candidate), status=1)
    assert result["error"] == error
    assert "secret" not in str(result)
    assert "aliases" not in result


def test_malformed_import_never_echoes_a_path_or_text(tmp_path):
    path = tmp_path / "secret.json"
    for data in (None, "secret text", '{"occurrences":[]}', '{"code":"F", "code":"F"}'):
        if data:
            path.write_text(data)
        result = run_tool("source.py", UNIT, "--import", str(path))
        assert result.returncode == 1
        assert "secret" not in result.stdout + result.stderr
        assert json.loads(result.stdout)["error"] == "invalid-import"


def test_follow_an_archived_group_label_and_its_live_successor():
    document = "lesson.grp.actions.orbit-stabiliser"
    marker = "grp.actions.orbit-stabiliser"
    atom = "grp.actions.orbit-stabiliser-bijection"
    for key in document, marker, atom:
        report = trace(key)
        assert report["archive"][document]["successors"][marker] == [
            atom, "grp.actions.orbit-stabiliser-index", "grp.actions.orbit-stabiliser-finite-count"
        ]
        assert report["revision"] == "376511c977fee306c899b705f2258dd47a11c44e"


def test_roman_tower_questions_have_separate_answer_and_independent_routes():
    for key, start, answer in [
        ("F.x11.18", [214, 214], 73.9),
        ("F.x11.19", [215, 215], 206.9),
        ("F.x11.20", [215, 215], 322.5),
    ]:
        report = trace(key)
        assert report["edition"]["sha256"] == SHA
        rows = report["occurrences"]
        assert rows[key]["pdf"] == start
        assert rows[key + ".answer"]["y"] == answer
        assert rows[key + ".answer"]["role"] == "supplied-answer"
        # The intact exercise has one independent route. Original practice
        # on the same page can have a separate worked answer.
        route, = [name for name, row in rows.items() if "solution" in row["parts"]]
        assert rows[route]["role"] == "independent-solution"
        assert "pdf" not in rows[route]
        solution = report["successors"]["solution"]
        assert report["atoms"][solution]["kind"] == "solution"
        assert trace(solution)["appearances"] == [route]


def test_roman_iii_one_challenge_two_printed_labels_and_an_independent_solution():
    task = "x.ring.unique-left-identity"
    report = trace("R.x1.6")
    assert report["passage"] == "R.p037-040"
    assert report["assignment"] == "M037"
    assert report["edition"]["sha256"] == "88fedae5ee9db96f74ed52d280ed35f6ed1c667918df2a357b4453b7e55b997f"
    rows = report["occurrences"]
    assert [(row["role"], row["label"], row["pdf"], row["printed"], row["y"])
            for row in rows.values() if "pdf" in row] == [
        ("prompt", "6", [37, 37], [26, 26], 191.3),
        ("supplied-answer", "7", [37, 37], [26, 26], 215.3),
    ]
    assert rows["R.x1.6"]["parts"] == ["intact"]
    assert report["successors"]["intact"] == task
    answer = trace("R.x1.6.answer")
    assert answer["occurrences"] == rows
    assert rows["R.x1.6.answer"]["pairing"]["prompt"] == "R.x1.6"
    for part in rows["R.x1.6.answer"]["parts"]:
        atom = report["successors"][part]
        assert report["atoms"][atom]["kind"] == "refuted-claim"
        assert trace(atom)["appearances"] == ["R.x1.6.answer"]
    assert trace(task)["appearances"] == ["R.x1.6"]
    solution, = trace(task + ".solution")["appearances"]
    assert rows[solution]["role"] == "independent-solution"
    assert "pdf" not in rows[solution]
    assert trace("R.x1.7", status=1)["error"] == "unknown-source"


def test_field_question_from_search_gives_both_divisibilities_at_one_stage():
    key = TASK + ".field"
    report = trace(key)
    assert set(report["appearances"]) == {UNIT, ANSWER}
    # Read only this prompt. The context defines directedness but cannot assume it.
    prompt = "".join(report["atoms"][key]["body"].split())
    assert "aᵢ∣aₖ" in prompt and "aⱼ∣aₖ" in prompt


def test_inclusion_criterion_can_use_the_fixed_point_characterisation_backwards():
    key = "fld.finite.fixed-field"
    statement = "".join(trace(key)["atoms"][key]["body"].split())
    assert "x∈Ω" in statement
    assert "x∈K(d)↔x^(qᵈ)=x" in statement


def test_smith_why_keeps_the_chosen_bit_group_and_integer_retest_in_the_reconstruction():
    key = "S.p116-119.q01"
    report = trace(key)
    prompt = report["occurrences"][key]
    assert (prompt["section"], prompt["pdf"], prompt["printed"], prompt["y"]) == (
        "12.1(b)", [116, 116], [98, 98], 118.0
    )
    assert report["successors"]["intact"] == "x.grp.products.point-requests"
    assert report["atoms"][report["successors"]["solution"]]["kind"] == "solution"
    back = trace("grp.products.terminal-probe.witness")
    # The witness also cites the two definitions it compares, on the same pages.
    assert back["appearances"] == [
        "S.p116-119.first-shot", "S.p116-119.product", "arche.products.point-retest"]
    assert back["occurrences"]["arche.products.point-retest"]["role"] == "independent-solution"


def test_topology_passage_preserves_the_dispute_without_attributing_the_repair():
    square = trace("B.p079-082.pullback")
    assert square["assignment"] == "M063"
    assert square["edition"]["code"] == "B"
    assert square["occurrences"]["B.p079-082.pullback"]["role"] == "passage"
    assert square["occurrences"]["B.p083-086.pushout"]["pdf"] == [83, 83]
    for part, page in (("pullback.finest", "B.p079-082.pullback"),
                       ("pushout.coarsest", "B.p083-086.pushout")):
        atom = square["successors"][part]
        assert square["atoms"][atom]["kind"] == "refuted-claim"
        assert trace(atom)["appearances"] == [page]
        assert square["atoms"][atom + ".witness"]["kind"] == "witness"
    for repair in ("pullback.coarsest", "pushout.finest"):
        atom = square["successors"][repair]
        assert set(trace(atom)["appearances"]) == {"B.p083-086.general", "arche.topology.repair"}
        assert trace(atom + ".proof")["appearances"] == ["arche.topology.proofs"]


def test_attachment_keeps_the_diagram_separate_from_the_added_transfer():
    page = trace("B.p083-086.attachment")
    attachment = page["occurrences"]["B.p083-086.attachment"]
    assert attachment["pdf"] == attachment["printed"] == [83, 83]
    assert attachment["role"] == "passage" and attachment["y"] == 290.2
    assert attachment["parts"] == ["attachment"]
    assert trace("top.limits.attachment")["appearances"] == ["B.p083-086.attachment"]
    for part in ["transfer", "transfer.proof", "switches", "switches.solution"]:
        origin, = trace(page["successors"][part])["appearances"]
        assert origin.startswith("arche.") and "pdf" not in page["occurrences"][origin]


def test_smiths_three_arrow_laws_each_have_their_own_proof_and_a_joint_conclusion():
    unit = "S.p029-032.arrows"
    report = trace(unit)
    successors = report["successors"]
    for part in ("composite", "regroup", "idle", "laws"):
        statement = successors[part]
        proof = successors[part + ".proof"]
        assert report["atoms"][statement]["kind"] == "statement"
        assert part + ".proof" in report["occurrences"]["S.p029-032.sketch"]["parts"]
        record = yaml.safe_load((REPO / f"library/atoms/cat-arrows/{proof}.yaml").read_text())
        assert record["proves"] == statement
        assert record["lean"]["declaration"] == "Arche.RoundTrips." + part


def test_another_directed_family_is_original_practice_separate_from_its_solution():
    question = trace("x.fld.finite.another-family")
    answer = trace("x.fld.finite.another-family.solution")
    prompt, = question["appearances"]
    solution, = answer["appearances"]
    assert (prompt, solution) == ("arche.finite.another-family", "arche.finite.another-family.answer")
    assert question["unit"] == answer["unit"] == UNIT
    for name in (prompt, solution):
        row = question["occurrences"][name]
        assert row["origin"] == "Archē M047, library/evidence/finite-towers.md"
        assert "pdf" not in row
    assert question["occurrences"][prompt]["role"] == "original-practice"
    assert answer["occurrences"][solution]["role"] == "independent-solution"
    assert answer["atoms"]["x.fld.finite.another-family.solution"]["kind"] == "solution"
    assert question["occurrences"][prompt]["order"] < answer["occurrences"][solution]["order"]
