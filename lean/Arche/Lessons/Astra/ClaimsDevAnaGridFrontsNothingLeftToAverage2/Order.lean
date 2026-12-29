import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaGridFrontsNothingLeftToAverage2.Order
open MeasureTheory Set Real
noncomputable section

def update (a b c : ℝ) (u : ℤ → ℝ) (j : ℤ) :=
  a*u (j-1) + b*u j + c*u (j+1)

def orderly (a b c : ℝ) := ∀ u, Antitone u → Antitone (update a b c u)

private lemma yes {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    orderly a b c := by
  intro u h i j hij
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (h (by omega)) ha)
    (mul_le_mul_of_nonneg_left (h hij) hb))
    (mul_le_mul_of_nonneg_left (h (by omega)) hc)

theorem certificate : orderly (1/4) (1/2) (1/4) ∧ ¬ orderly (3/2) (-1/2) 0 ∧
    orderly (1/2) 0 (1/2) ∧ ¬ orderly (1/4) 1 (-1/4) := by
  let u : ℤ → ℝ := fun j => if j ≤ 0 then 1 else 0
  have h : Antitone u := by
    intro i j hij
    unfold u
    split_ifs <;> norm_num1
    omega
  refine ⟨yes (by norm_num) (by norm_num) (by norm_num), ?_,
    yes (by norm_num) (by norm_num) (by norm_num), ?_⟩
  · intro b
    have bad := b u h (show (0:ℤ) ≤ 1 by decide)
    norm_num [update,u] at bad
  · intro b
    have bad := b u h (show (-1:ℤ) ≤ 0 by decide)
    norm_num [update,u] at bad

end
end Arche.Lessons.Astra.ClaimsDevAnaGridFrontsNothingLeftToAverage2.Order
