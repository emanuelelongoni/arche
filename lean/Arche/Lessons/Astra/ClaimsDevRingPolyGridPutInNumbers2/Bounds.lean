import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevRingPolyGridPutInNumbers2.Bounds

open MvPolynomial Finset Fintype

/-- The rational numbers 1 through s. -/
def choices (s : ℕ) : Finset ℚ := (range s).image fun i : ℕ => (i : ℚ) + 1

private theorem size (s : ℕ) : (choices s).card = s := by
  rw [choices, card_image_of_injective, card_range]
  intro i j h
  exact_mod_cast add_right_cancel h

noncomputable def zeroCount {n : ℕ} (p : MvPolynomial (Fin n) ℚ) :=
  #{f ∈ piFinset (fun _ => choices 10) | eval f p = 0}

/-- The bound on a grid with ten choices in each of n+1 coordinates. -/
private theorem bound {n d : ℕ} (p : MvPolynomial (Fin (n+1)) ℚ)
    (hp : p ≠ 0) (hd : p.totalDegree = d) : zeroCount p ≤ d * 10^n := by
  have h := schwartz_zippel_totalDegree hp (choices 10)
  rw [size, hd, div_le_iff₀ (by positivity), pow_succ, ← mul_assoc,
    mul_right_comm, div_mul_cancel₀ _ (by positivity)] at h
  unfold zeroCount
  exact_mod_cast h

theorem largestNumberOfZeros :
    (∀ p : MvPolynomial (Fin 1) ℚ, p ≠ 0 → p.totalDegree = 3 → zeroCount p ≤ 3) ∧
    (∀ p : MvPolynomial (Fin 2) ℚ, p ≠ 0 → p.totalDegree = 3 → zeroCount p ≤ 30) ∧
    (∀ p : MvPolynomial (Fin 3) ℚ, p ≠ 0 → p.totalDegree = 2 → zeroCount p ≤ 200) :=
  ⟨fun p hp hd => bound (n := 0) p hp hd, fun p hp hd => bound (n := 1) p hp hd,
    fun p hp hd => bound (n := 2) p hp hd⟩

/-- The error probability is the fraction of all s^n assignments giving equal values. -/
theorem howLargeARange :
    (∀ (n s : ℕ), 0 < s → ∀ p q : MvPolynomial (Fin n) ℚ, p ≠ q →
      p.totalDegree ≤ 20 → q.totalDegree ≤ 20 →
      #{f ∈ piFinset (fun _ => choices s) | eval f p = eval f q} / ((s : ℚ≥0)^n) ≤ 20 / s) ∧
    (∀ s : ℕ, 0 < s →
      ((20 : ℚ)/s = 1/10 ↔ s = 200) ∧
      ((20 : ℚ)/s = 1/100 ↔ s = 2000) ∧
      ((20 : ℚ)/s = 1/2 ↔ s = 40)) := by
  constructor
  · intro n s _ p q h hp hq
    have e := schwartz_zippel_totalDegree (sub_ne_zero.mpr h) (choices s)
    simp only [map_sub, sub_eq_zero, size] at e
    refine e.trans ?_
    have hd := (totalDegree_sub p q).trans (max_le hp hq)
    gcongr
    exact_mod_cast hd
  · intro s hs
    have h : (0 : ℚ) < s := by positivity
    simp only [div_eq_div_iff h.ne' (by norm_num : (10 : ℚ) ≠ 0),
      div_eq_div_iff h.ne' (by norm_num : (100 : ℚ) ≠ 0),
      div_eq_div_iff h.ne' (by norm_num : (2 : ℚ) ≠ 0)]
    norm_num [eq_comm]
    norm_cast

end Arche.Lessons.Astra.ClaimsDevRingPolyGridPutInNumbers2.Bounds
