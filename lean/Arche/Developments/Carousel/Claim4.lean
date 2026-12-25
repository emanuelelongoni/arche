import Arche.Lessons.First.W5Operators.Exponential

set_option autoImplicit false

/-!
Certificate for the claim `m4` of `dev.ana.operators.exponential.carousel`: the second and the third
part of the exercise "Three tools".

`exp A` is the sum of the series `∑ Aᵏ/k!`. The scalars `𝕜` are the real or the complex numbers, the
time `t` is real, and `(t : 𝕜) • A` is `tA`. That one may differentiate term by term, and the product
rule, are proved in the certificate of the atom `ana.operators.exponential`.
-/

namespace Arche.Developments.Carousel.Claim4

open Finset
open scoped Nat
open Arche.Lessons.First.W5Operators.Exponential

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V]

/-- The term `t^k A^k/k!`. -/
theorem smul_pow_eq (A : V →L[𝕜] V) (t : ℝ) (k : ℕ) : (t ^ k / k !) • A ^ k = t ^ k • term A k := by
  ext v
  simp only [term, _root_.smul_apply]
  rw [div_eq_mul_inv, mul_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜) ((k ! : ℝ)⁻¹)]
  simp

/-- The slope `t^k A^(k+1)/k!` of the next term. -/
theorem smul_pow_succ_eq (A : V →L[𝕜] V) (t : ℝ) (k : ℕ) :
    (t ^ k / k !) • A ^ (k + 1) = t ^ k • (A * term A k) := by
  ext v
  simp only [term, _root_.smul_apply, mul_apply_eq_comp, map_smul, pow_succ']
  rw [div_eq_mul_inv, mul_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜) ((k ! : ℝ)⁻¹)]
  simp

variable [CompleteSpace V]

/-- The claim `m4`. -/
theorem certificate (A : V →L[𝕜] V) :
    -- the series of `e^(tA)`
    (∀ t : ℝ, HasSum (fun k : ℕ => (t ^ k / k !) • A ^ k) (exp ((t : 𝕜) • A))) ∧
    -- the slopes of its terms: `0` for the first, `t^k A^(k+1)/k!` for the one with the number `k+1`
    (∀ t : ℝ, HasDerivAt (fun s : ℝ => (s ^ 0 / 0 !) • A ^ 0) 0 t ∧ ∀ k : ℕ,
      HasDerivAt (fun s : ℝ => (s ^ (k + 1) / (k + 1)!) • A ^ (k + 1))
        ((t ^ k / k !) • A ^ (k + 1)) t) ∧
    -- for `|t| ≤ R` their lengths are at most numbers with a finite sum
    (∀ R : ℝ, 0 ≤ R → (∀ t : ℝ, |t| ≤ R → ∀ k : ℕ,
        ‖(t ^ k / k !) • A ^ (k + 1)‖ ≤ R ^ k * ‖A‖ ^ (k + 1) / k !) ∧
      Summable fun k : ℕ => R ^ k * ‖A‖ ^ (k + 1) / k !) ∧
    -- the slope of `e^(tA)` is the sum of the slopes, and this is `A e^(tA) = e^(tA) A`
    (∀ t : ℝ, HasSum (fun k : ℕ => (t ^ k / k !) • A ^ (k + 1)) (A * exp ((t : 𝕜) • A)) ∧
      HasDerivAt (fun s : ℝ => exp ((s : 𝕜) • A)) (A * exp ((t : 𝕜) • A)) t ∧
      A * exp ((t : 𝕜) • A) = exp ((t : 𝕜) • A) * A) ∧
    ∀ p : V,
      -- `x(t) = e^(tA) p` is a solution
      ((∀ t : ℝ, HasDerivAt (fun s : ℝ => exp ((s : 𝕜) • A) p) (A (exp ((t : 𝕜) • A) p)) t) ∧
        exp (((0 : ℝ) : 𝕜) • A) p = p) ∧
      -- for any solution `y` the function `e^(-tA) y(t)` has the slope `0`, it is always `p`, and
      -- so `y(t) = e^(tA) p`
      ∀ y : ℝ → V, (∀ t, HasDerivAt y (A (y t)) t) → y 0 = p →
        (∀ t : ℝ, HasDerivAt (fun s : ℝ => exp (-((s : 𝕜) • A)) (y s)) 0 t) ∧
        (∀ t : ℝ, exp (-((t : 𝕜) • A)) (y t) = p) ∧ ∀ t : ℝ, y t = exp ((t : 𝕜) • A) p := by
  refine ⟨fun t => ?_, fun t => ⟨?_, fun k => ?_⟩, fun R hR => ⟨fun t ht k => ?_, ?_⟩,
    fun t => ⟨?_, hasDerivAt_exp A t, mul_exp_comm A _ ((Commute.refl A).smul_right _)⟩,
    fun p => ⟨⟨solves A p, by simp [exp_zero]⟩, fun y hy h0 =>
      ⟨hasDerivAt_zero A hy, fun t => ?_, unique A p hy h0⟩⟩⟩
  · simp only [smul_pow_eq, ← term_smul]
    exact hasSum_exp _
  · simpa using hasDerivAt_const t ((1 : ℝ) • (1 : V →L[𝕜] V))
  · have h := ((hasDerivAt_pow (k + 1) t).div_const ((k + 1)! : ℝ)).smul_const (A ^ (k + 1))
    convert h using 2
    rw [Nat.factorial_succ, Nat.add_sub_cancel]
    push_cast
    field_simp
  · rw [smul_pow_succ_eq]
    refine (norm_deriv_term_le A ht k).trans_eq ?_
    rw [mul_pow]; ring
  · refine ((hasSum_real (R * ‖A‖)).summable.mul_left ‖A‖).congr fun k => ?_
    rw [mul_pow]; ring
  · have h := (hasSum_exp ((t : 𝕜) • A)).mul_left A
    refine h.congr_fun fun k => ?_
    rw [term_smul, smul_pow_succ_eq]
    ext v
    simp only [_root_.smul_apply, mul_apply_eq_comp]
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul]
  · rw [unique A p hy h0 t, ← mul_apply_eq_comp, exp_neg_mul_exp, one_apply_eq_self]

end Arche.Developments.Carousel.Claim4
