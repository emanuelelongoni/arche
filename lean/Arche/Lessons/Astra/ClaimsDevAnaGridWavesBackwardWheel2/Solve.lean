import Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel2.Alias

namespace Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel2.Solve

open Alias (wave)
open Complex
open scoped Real
noncomputable section

def point (l : ℕ) : ℝ := 2*π*l/5

def rhs (x : ℝ) := 10 * Real.cos (3*x)

def mode (C : ℝ) (x : ℝ) := C * Real.cos (3*x)

private lemma operator (C x : ℝ) :
    -deriv (deriv (mode C)) x + mode C x = 10*C*Real.cos (3*x) := by
  have h (t : ℝ) : HasDerivAt (fun y : ℝ => 3*y) 3 t := by
    simpa using (hasDerivAt_id' t).const_mul (3:ℝ)
  have first : deriv (mode C) = fun t => C * (-Real.sin (3*t) * 3) := by
    funext t
    exact ((h t).cos.const_mul C).deriv
  rw [first]
  erw [((((h x).sin.neg).mul_const 3).const_mul C).deriv]
  unfold mode
  ring1

private lemma orthogonal (j : ℤ) :
    ∑ l ∈ Finset.range 5, wave j (point l) = if 5 ∣ j then 5 else 0 := by
  let z := cexp (2 * π * I / (5:ℂ))
  have hz : IsPrimitiveRoot z 5 := by
    simpa [z] using Complex.isPrimitiveRoot_exp 5 (by decide)
  have he (l : ℕ) : wave j (point l) = (z^j)^l := by
    unfold wave point z
    rw [← Complex.exp_intCast_mul, ← Complex.exp_natCast_mul]
    push_cast
    congr 1
    ring1
  have hiff : z^j = 1 ↔ 5 ∣ j := by simpa using hz.zpow_eq_one_iff_dvd j
  simp only [he]
  split_ifs with h
  · simp [hiff.mpr h]
  · have hp : (z^j)^5 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, hz.zpow_eq_one_iff_dvd]
      exact dvd_mul_left _ _
    have hm := geom_sum_mul (z^j) 5
    rw [hp, sub_self] at hm
    exact (mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr (mt hiff.mp h))

def gamma (j : ℤ) : ℂ :=
  (∑ l ∈ Finset.range 5, (rhs (point l) : ℂ) * wave (-j) (point l)) / 5

private lemma product (j : ℤ) (x : ℝ) :
    (rhs x : ℂ) * wave (-j) x = 5*(wave (3-j) x + wave (-3-j) x) := by
  have h (k : ℤ) : wave (k-j) x = wave k x * wave (-j) x := by
    unfold wave
    rw [← Complex.exp_add]
    push_cast
    congr 1
    ring1
  rw [h, h]
  unfold rhs wave
  push_cast
  simp only [Complex.cos, neg_mul]
  ring1

private lemma transform (j : ℤ) :
    gamma j = (if 5 ∣ 3-j then 5 else 0) + (if 5 ∣ -3-j then 5 else 0) := by
  simp only [gamma, product, ← Finset.mul_sum, Finset.sum_add_distrib, orthogonal]
  ring1

/-- Solve by dividing all five discrete coefficients by their eigenvalues. -/
def grid (x : ℝ) := ∑ j ∈ Finset.Icc (-2:ℤ) 2,
    gamma j / (1 + (j:ℂ)^2) * wave j x

theorem three_seen_as_two :
    (∀ C, (Function.Periodic (mode C) (2*π) ∧
      ∀ x, -deriv (deriv (mode C)) x + mode C x = rhs x) ↔ C = 1) ∧
    (∀ l, Real.cos (3*point l) = Real.cos (2*point l)) ∧
    (∀ x, grid x = ↑(2*Real.cos (2*x) : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro C
    constructor
    · intro h
      have hh := h.2 0
      rw [operator] at hh
      norm_num [rhs] at hh
      linarith
    · rintro rfl
      constructor
      · intro x
        unfold mode
        rw [show 3*(x+2*π) = 3*x + (3:ℕ)*(2*π) by push_cast; ring1,
          Real.cos_add_nat_mul_two_pi]
      · intro x
        simp [operator, rhs]
  · intro l
    rw [show 3*point l = -(2*point l) + l*(2*π) by unfold point; ring1,
      Real.cos_add_nat_mul_two_pi, Real.cos_neg]
  · intro x
    have e : Finset.Icc (-2:ℤ) 2 = {-2,-1,0,1,2} := by decide
    rw [grid, e]
    norm_num [transform, wave, Complex.cos]
    ring1

end
end Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel2.Solve
