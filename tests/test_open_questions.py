"""The finder of sentences that call a question open (tools/open_questions.py)."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools"))
import open_questions

ROW = "<tbody><tr>\n<td>\n\n<a name=\"family-1\"></a>**{}. {}.** {} ([Lean](lean/docs/1.md))\n\n</td>\n</tr></tbody>\n"
PAPER = "<tbody><tr>\n<td>\n\n&emsp;[A paper](preprints/paper.pdf)\n\n{}\n\n</td>\n</tr></tbody>\n"
PAGE = (ROW.format("157", "Graph coloring", "Disproves Hadwiger&#39;s conjecture for large graphs.")
        + PAPER.format("A graph without a large clique minor.")
        + ROW.format("384", "The Riemann hypothesis", "Every zero in the strip lies on the critical line.")
        + ROW.format("029", "Primitive roots", "Proves the infinitude in Artin's conjecture."))


def test_the_catalogue_is_read_with_its_papers():
    found = open_questions.results(PAGE)
    assert [number for number, _, _ in found] == ["157", "384", "029"]
    assert {"hadwiger", "minor"} <= found[0][2] and "preprint" not in found[0][2]


def test_a_sentence_finds_its_result():
    text = "Every graph has a colouring.\n\nThis was conjectured by Hadwiger, and for large graphs it is not known."
    (line, sentence, around), = open_questions.sentences(text)
    assert line == 3 and sentence.startswith("This was")
    assert open_questions.nearest(around, open_questions.results(PAGE))[0][0] == "157"


def test_what_calls_a_question_open():
    calls = ["Nobody knows.", "For rational numbers in place of whole numbers the question is open.", "It is not known whether $e+\\pi$ is irrational.",
             "This is a case of Artin's conjecture on primitive roots.", "In 2026 it was still called open.", "This is an open problem."]
    not_calls = ["The set $U$ is open.", "The answer is well known.", "Is this set open?"]
    assert all(open_questions.sentences(s) for s in calls)
    assert not any(open_questions.sentences(s) for s in not_calls)
