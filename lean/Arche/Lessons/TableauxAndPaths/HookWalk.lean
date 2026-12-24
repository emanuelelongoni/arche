import Mathlib

namespace Arche.Lessons.TableauxAndPaths.HookWalk

open Finset
-- At the corner (a,b), row length b and column length a.
lemma splitHook (a b i j r c : ℕ) (hi : i ≤ a) (hj : j ≤ b)
    (hr : b ≤ r) (hc : a ≤ c) :
    r-j + (c-i) = (r-b + (a-i)) + (b-j + (c-a)) := by omega

-- R and C count possible jumps at the projections onto the corner column and row.
variable (R C : ℕ → ℚ)
def walk (I J : Finset ℕ) : ℚ :=
  if hi : I.Nonempty then
    if hj : J.Nonempty then
      (walk (I.erase (I.min' hi)) J + walk I (J.erase (J.min' hj))) /
        (R (I.min' hi) + C (J.min' hj))
    else walk (I.erase (I.min' hi)) J / R (I.min' hi)
  else if hj : J.Nonempty then walk I (J.erase (J.min' hj)) / C (J.min' hj)
  else 1
termination_by I.card + J.card
decreasing_by all_goals
  first | have := card_erase_lt_of_mem (min'_mem I hi); omega
        | have := card_erase_lt_of_mem (min'_mem J hj); omega

def wt (f : ℕ → ℚ) (S : Finset ℕ) := ∏ i ∈ S, (f i)⁻¹

lemma drop (f : ℕ → ℚ) (S : Finset ℕ) (h : S.Nonempty)
    (pos : ∀ i, 0 < f i) :
    wt f (S.erase (S.min' h)) = f (S.min' h) * wt f S := by
  unfold wt
  conv => rhs; rw [← mul_prod_erase _ _ (min'_mem S h), ← mul_assoc,
    mul_inv_cancel₀ (pos _).ne', one_mul]

lemma visits (hr : ∀ i, 0 < R i) (hc : ∀ j, 0 < C j) (I J : Finset ℕ) :
    walk R C I J = wt R I * wt C J := by
  rw [walk]
  by_cases hi : I.Nonempty
  · rw [dite_eq_left hi]
    have di := card_erase_lt_of_mem (min'_mem I hi)
    by_cases hj : J.Nonempty
    · have dj := card_erase_lt_of_mem (min'_mem J hj)
      rw [dite_eq_left hj, visits hr hc _ J, visits hr hc I _, drop R I hi hr, drop C J hj hc]
      apply (div_eq_iff (add_pos (hr _) (hc _)).ne').mpr
      ring
    · rw [dite_eq_right hj, visits hr hc _ J, drop R I hi hr]
      apply (div_eq_iff (hr _).ne').mpr
      ring
  · rw [dite_eq_right hi]
    by_cases hj : J.Nonempty
    · have dj := card_erase_lt_of_mem (min'_mem J hj)
      rw [dite_eq_left hj, visits hr hc I _, drop C J hj hc]
      apply (div_eq_iff (hc _).ne').mpr
      ring
    · simp [ not_nonempty_iff_eq_empty.mp hi, not_nonempty_iff_eq_empty.mp hj, wt]
termination_by I.card + J.card
decreasing_by all_goals omega

lemma sumWeights (f : ℕ → ℚ) (pos : ∀ i, 0 < f i) (S : Finset ℕ) :
    ∑ I ∈ S.powerset, wt f I = ∏ i ∈ S, (f i + 1) / f i := by
  unfold wt
  rw [← prod_one_add]
  apply prod_congr rfl
  intro i _
  rw [add_div, div_self (pos i).ne', one_div]

/-- comb.tableaux.hook.proof-by-a-random-walk. Sum the first-jump recursion over all visited sets for a fixed corner. -/
theorem certificate (hr : ∀ i, 0 < R i) (hc : ∀ j, 0 < C j)
    (A B : Finset ℕ) (n : ℕ) :
    (∑ I ∈ A.powerset, ∑ J ∈ B.powerset, walk R C I J / n) =
    ((∏ i ∈ A, (R i + 1) / R i) * ∏ j ∈ B, (C j + 1) / C j) / n := by
  rw [← sumWeights R hr, ← sumWeights C hc, sum_mul, sum_div]
  simp only [visits R C hr hc, mul_sum, sum_div]

end Arche.Lessons.TableauxAndPaths.HookWalk
