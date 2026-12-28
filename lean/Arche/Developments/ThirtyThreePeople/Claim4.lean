import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.ThirtyThreePeople.Claim4

/-!
Certificate for the claim `m4` of `dev.phil.absent.gap.thirty-three-people`: the percentages in the
table and the drawing of the section "Three buttons".
-/

/-- One line of the table: the percentages of the answers "true", "can't say" and "false". -/
structure Line where
  /-- Percent of the answers "true". -/
  yes : ℚ
  /-- Percent of the answers "can't say". -/
  cantSay : ℚ
  /-- Percent of the answers "false". -/
  no : ℚ

/-- "… is bald." -/
def bald : Line := ⟨3.1, 19.1, 77.8⟩

/-- "… isn't bald." -/
def notBald : Line := ⟨21.3, 33.9, 44.9⟩

/-- "… is not on a state visit to Australia this week." -/
def notOnVisit : Line := ⟨45.6, 28.0, 26.4⟩

/-- "… is not married to Carla Bruni." -/
def notMarried : Line := ⟨71.8, 9.7, 18.5⟩

/-- The sum of the three percentages of a line. -/
def Line.sum (l : Line) : ℚ := l.yes + l.cantSay + l.no

/-- The claim `m4`. The four sums differ from `100` by at most `0.1`; in the first line "false" is more
than three quarters; in the second "can't say" is more than a third minus one percent, in fact more than
a third, and less than `34` percent. Beyond the claim, for the prose around the table: in the first line
"can't say" is between `19` and `20` percent, "true" rises from line to line, and in no line is "can't
say" the most frequent answer. -/
theorem certificate :
    (∀ l ∈ [bald, notBald, notOnVisit, notMarried], |l.sum - 100| ≤ 0.1) ∧
    bald.no > 3 / 4 * 100 ∧
    (notBald.cantSay > 1 / 3 * 100 - 1 ∧ notBald.cantSay > 1 / 3 * 100 ∧ notBald.cantSay < 34) ∧
    (19 < bald.cantSay ∧ bald.cantSay < 20) ∧
    (bald.yes < notBald.yes ∧ notBald.yes < notOnVisit.yes ∧ notOnVisit.yes < notMarried.yes) ∧
    ∀ l ∈ [bald, notBald, notOnVisit, notMarried], l.cantSay < max l.yes l.no := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [Line.sum, bald, notBald, notOnVisit, notMarried, abs_le]

end Arche.Developments.ThirtyThreePeople.Claim4
