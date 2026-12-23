import Arche.Lessons.YesNoFunctions.Expansion

/-! Parts (a) and (b) of `comb.boolean.influence`: the coefficients of `D_i f`, and the
inequality between the variance and the total influence (steps 1 and 2 of
`comb.boolean.influence.proof`). -/
namespace Arche.Lessons.YesNoFunctions.InfluenceCoefficients
open Finset hiding inf
open Shared Expansion

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- `D_i χ_S` is `χ_S` if `i ∈ S`, and `0` otherwise. -/
lemma diff_chi (i : ι) (S : Finset ι) (x : Cube ι) :
    diff i (chi S) x = if i ∈ S then chi S x else 0 := by
  unfold diff
  split_ifs with h
  · rw [chi_flip_mem h]; ring
  · rw [chi_flip_notMem h]; ring

/-- `D_i` applied to the expansion of `f`. -/
lemma diff_expansion (i : ι) (f : Cube ι → ℝ) (x : Cube ι) :
    diff i f x = ∑ S, (if i ∈ S then coeff f S else 0) * chi S x := by
  have h : diff i f x = ∑ S, coeff f S * diff i (chi S) x := by
    unfold diff
    rw [expansion f x, expansion f (flip i x), ← sum_sub_distrib, sum_div]
    exact sum_congr rfl fun S _ => by ring
  rw [h]
  refine sum_congr rfl fun S _ => ?_
  rw [diff_chi]
  split_ifs <;> ring

/-- Part (a): the coefficient of `D_i f` at `S`. -/
lemma coeff_diff (i : ι) (f : Cube ι → ℝ) (S : Finset ι) :
    coeff (diff i f) S = if i ∈ S then coeff f S else 0 :=
  (coeff_unique (diff_expansion i f) S).symm

/-- Part (a): the influence of `i` is the sum of the squares of the coefficients at `S ∋ i`. -/
lemma inf_eq (i : ι) (f : Cube ι → ℝ) : inf i f = ∑ S with i ∈ S, coeff f S ^ 2 := by
  rw [inf, mean_sq, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  rw [coeff_diff]
  split_ifs <;> simp

/-- Part (a): in the sum over `i` the set `S` occurs `|S|` times. -/
lemma totalInf_eq (f : Cube ι → ℝ) : totalInf f = ∑ S : Finset ι, (#S : ℝ) * coeff f S ^ 2 := by
  simp only [totalInf, inf_eq, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [← sum_filter]
  simp

/-- The difference `I(f) - Var(f)` as a sum over the nonempty sets. -/
lemma totalInf_sub_var (f : Cube ι → ℝ) :
    totalInf f - var f = ∑ S : Finset ι with S ≠ ∅, ((#S : ℝ) - 1) * coeff f S ^ 2 := by
  have h : totalInf f = ∑ S : Finset ι with S ≠ ∅, (#S : ℝ) * coeff f S ^ 2 := by
    rw [totalInf_eq, sum_filter]
    refine sum_congr rfl fun S _ => ?_
    split_ifs with h
    · rfl
    · simp [not_not.1 h]
  rw [h, var_eq, ← sum_sub_distrib]
  exact sum_congr rfl fun S _ => by ring

lemma term_nonneg (f : Cube ι → ℝ) {S : Finset ι} (hS : S ≠ ∅) :
    0 ≤ ((#S : ℝ) - 1) * coeff f S ^ 2 := by
  have : (1 : ℝ) ≤ #S := by exact_mod_cast card_pos.2 (ne_empty_iff_nonempty.1 hS)
  exact mul_nonneg (by linarith) (sq_nonneg _)

/-- Part (b): the variance is at most the total influence. -/
lemma var_le_totalInf (f : Cube ι → ℝ) : var f ≤ totalInf f := by
  have h := totalInf_sub_var f
  have : 0 ≤ ∑ S : Finset ι with S ≠ ∅, ((#S : ℝ) - 1) * coeff f S ^ 2 :=
    sum_nonneg fun S hS => term_nonneg f (mem_filter.1 hS).2
  linarith

/-- Part (b): equality holds if and only if all coefficients at sets with at least two elements
are `0`. -/
lemma var_eq_totalInf_iff (f : Cube ι → ℝ) :
    var f = totalInf f ↔ ∀ S : Finset ι, 2 ≤ #S → coeff f S = 0 := by
  have h := totalInf_sub_var f
  have h1 : var f = totalInf f ↔
      ∑ S : Finset ι with S ≠ ∅, ((#S : ℝ) - 1) * coeff f S ^ 2 = 0 := by
    rw [← h, sub_eq_zero, eq_comm]
  rw [h1, sum_eq_zero_iff_of_nonneg fun S hS => term_nonneg f (mem_filter.1 hS).2]
  constructor
  · intro h2 S hS
    have h3 := h2 S (mem_filter.2 ⟨mem_univ _, fun h => by simp [h] at hS⟩)
    have h4 : (2 : ℝ) ≤ #S := by exact_mod_cast hS
    rcases mul_eq_zero.1 h3 with h5 | h5
    · linarith
    · exact pow_eq_zero_iff (two_ne_zero) |>.1 h5
  · intro h2 S hS
    have h3 := card_pos.2 (ne_empty_iff_nonempty.1 (mem_filter.1 hS).2)
    rcases Nat.lt_or_ge (#S) 2 with h4 | h4
    · have : #S = 1 := by omega
      simp [this]
    · simp [h2 S h4]

end Arche.Lessons.YesNoFunctions.InfluenceCoefficients
