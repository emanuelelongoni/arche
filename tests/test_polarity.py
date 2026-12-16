"""Traverse the printed and original stops in the public catalogue."""
import json

from conftest import run_tool


def read(tool, *args):
    result = run_tool(tool, *args)
    assert result.returncode == 0, result.stderr + result.stdout
    return json.loads(result.stdout)


def test_trace_the_relation_back_to_smith_and_the_key_witness_to_arche():
    record = read("source.py", "cat.polarity.rectangle.proof")
    assert record["assignment"] == "M027"
    assert record["appearances"] == ["S.p396-399.exchange"]
    source = record["occurrences"]["S.p396-399.exchange"]
    assert source["section"] == "41.7(a)" and source["y"] == 416.5
    assert source["pdf"] == [398, 398] and source["printed"] == [380, 380]
    assert record["successors"]["rectangle"] == "cat.polarity.rectangle"
    witness = "cat.polarity.lost"
    turn = read("source.py", witness)
    assert turn["occurrences"]["arche.polarity.receipts"]["role"] == "independent-solution"
    assert turn["atoms"][witness]["kind"] == "witness"


def test_all_three_questions_have_their_own_solution_without_closing_the_survey():
    data = read("work.py", "coverage", "--edition", "S", "--passage", "S.p396-399",
                "--unit", "S.p396-399")
    parts = data["detail"]["passage_maps"]["S.p396-399.rectangle"]["parts"]
    for task in ("keys", "relation", "books"):
        assert parts[task]["solutions"] == [f"x.cat.polarity.{task}.solution"]
        assert parts[task]["status"] == "draft"
    assert data["release"]["completed"] == 0


def test_distinguish_the_source_convention_from_the_group_route():
    triple = read("source.py", "cat.polarity.halfway.proof")
    assert triple["appearances"] == ["arche.polarity.triple"]
    assert triple["occurrences"]["S.p388-391.halfway"]["printed"] == [373, 373]
    assertion = read("source.py", "cat.polarity.bounds")
    assert assertion["occurrences"]["S.p392-395.inequalities"]["pdf"] == [395, 395]
    arrows = read("source.py", "cat.polarity.adjunction")
    assert arrows["occurrences"]["S.p400-403.arrows"]["printed"] == [383, 383]
    assert arrows["occurrences"]["S.p400-403.arrows"]["label"].startswith("Poset")


def test_the_poset_proofs_are_distinct_from_the_general_arguments():
    for part, block, print_page, arch in [
        ("triangles", "S.p416-419", 398, "paths"),
        ("monad", "S.p428-431", 413, "multiply"),
    ]:
        source = read("source.py", f"cat.polarity.{part}.proof")
        assert source["occurrences"][block + "." + part]["printed"][0] == print_page
        assert source["appearances"] == ["arche.polarity." + arch]
    interlude = read("source.py", "cat.polarity.interlude")
    assert interlude["occurrences"]["S.p436-437.pause"]["pdf"] == [436, 436]


def test_public_imports_cover_each_relation_argument_by_its_own_scope():
    for block, claims in [
        ("S.p388-391", {"halfway": "halfway", "dual": "covariant"}),
        ("S.p392-395", {"bounds": "bounds", "reversing": "reversing", "interior": "interior"}),
        ("S.p396-399", {"chart": "chart", "lists": "closedLists", "rectangle": "rectangle",
                        "closures": "closures", "images": "images", "reflect": "reflectClosed",
                        "complement": "books"}),
        ("S.p400-403", {"adjunction": "toAdjunction"}),
        ("S.p416-419", {"triangles": "triangles"}),
        ("S.p428-431", {"monad": "tripMonad"}),
    ]:
        report = read("work.py", "coverage", "--edition", "S", "--passage", block, "--unit", block)
        checks = report["formal"]["checks"]
        for claim, declaration in claims.items():
            entry = checks[f"cat.polarity.{claim}.proof"]
            assert entry["declaration"] == "Arche.Polarity." + declaration
            assert entry["test"] == "tests/polarity.lean"
            assert entry["status"] == "scope-limited"
        assert report["release"]["completed"] == 0


def test_standalone_book_club_supplies_the_closed_set_test_on_both_lists():
    club = read("source.py", "x.cat.polarity.books")["atoms"]
    for entry in ("x.cat.polarity.books", "x.cat.polarity.books.solution"):
        body = club[entry]["body"]
        assert "closed" in body
        assert "starting set" in body
        assert "two steps" in body


def test_key_exercise_asks_for_both_returns_before_giving_the_counterexample():
    questions = read("source.py", "x.cat.polarity.keys")["atoms"]
    trial = questions["x.cat.polarity.keys"]["body"]
    assert "both round trips" in trial and "Master" not in trial
    solution = questions["x.cat.polarity.keys.solution"]["body"]
    assert "every key" in solution and "Master" in solution
