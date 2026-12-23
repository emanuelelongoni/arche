"""The search over Lean sources and the list of repeated proofs, on small files."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import lean_repeats  # noqa: E402
import lean_search  # noqa: E402

SOURCE = """import Mathlib
namespace Arche.Demo
section
/-- Every doubly stochastic matrix
is a mean of permutations. -/
@[simp] theorem birkhoffMean {n : Nat} (h : 0 < n) :
    n = n := by
  rfl
private lemma hidden : True := trivial
end
lemma _root_.Nat.demo : True := trivial
end Arche.Demo
def outside (n : Nat) : Nat := n
"""


def test_declarations_have_names_docs_and_places(tmp_path):
    f = tmp_path / "Demo.lean"
    f.write_text(SOURCE)
    rows = lean_search.declarations(f, "Arche.Demo", "Arche")
    assert [r[3] for r in rows] == ["Arche.Demo.birkhoffMean", "Nat.demo", "outside"]
    assert rows[0][1].startswith("Every doubly stochastic matrix") and rows[0][5] == "Arche.Demo:6"
    assert rows[0][0].endswith("birkhoff Mean") and "n = n" in rows[0][2] and "rfl" not in rows[0][2]
    assert rows[1][1] == ""


def test_terms_drop_formulas_links_and_common_words():
    assert lean_search.terms("Part (a) holds. The trace of $A_kB_l$ by [[lin.x.y]] is bounded") == ["trace", "bounded"]


def test_repeats_need_the_same_statement_and_proof(tmp_path):
    long = "by\n  " + "\n  ".join(f"have h{i} : {i} = {i} := rfl" for i in range(12))
    a, b, c = (tmp_path / f"{x}.lean" for x in "abc")
    a.write_text(f"lemma one (n : Nat) : True := {long}\n  trivial\n")
    b.write_text(f"theorem two (n : Nat) :\n    True := {long}\n  trivial\nend X\n")
    c.write_text(f"theorem three (m : Nat) : True := {long}\n  trivial\n")
    (lines, places), = lean_repeats.repeats([a, b, c])
    assert [n for _, n in places] == ["one", "two"] and lines > 10


def test_scouting_keeps_only_close_hits():
    query = ["singular", "values", "trace", "matrices"]
    assert lean_search.close(("Matrix.trace_singularValues", "theorem", ""), query)
    assert not lean_search.close(("Finset.trace", "def Finset.trace", ""), query)
