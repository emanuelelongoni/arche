import Arche.Developments.HowMany.Claim4
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Basic.Real.Basic

set_option autoImplicit false

namespace Arche.Developments.HowMany.Claim7

/-!
Certificate for the claim `m7` of `dev.mod.free.rank.how-many`, stated in the problem "Undone on one side only".
In `Module.End K V` the product `f * g` means first `g`, then `f`.
-/

open Module Function Polynomial
open Claim4

/-- For square matrices over a commutative ring `AB = 1` implies `BA = 1`, by "onto implies one-to-one". -/
theorem matrices {R : Type*} [CommRing R] {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) (h : A * B = 1) : B * A = 1 := by
  have onto : Surjective A.mulVecLin := fun x =>
    ⟨B.mulVec x, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]⟩
  have inj := Arche.Lessons.First.W6Modules.Rank.injective_of_onto _ onto
  refine Matrix.mulVec_injective (funext fun x => inj ?_)
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, h, Matrix.one_mul,
    Matrix.one_mulVec]

section Integral

variable {K : Type*} [Field K] [CharZero K]

/-- The linear map that sends `X^n` to `X^(n+1)/(n+1)`. -/
noncomputable def integral : K[X] →ₗ[K] K[X] := lsum fun n => ((n : K) + 1)⁻¹ • monomial (n + 1)

omit [CharZero K] in
theorem integral_monomial (n : ℕ) (a : K) : integral (monomial n a) = monomial (n + 1) (((n : K) + 1)⁻¹ * a) := by
  rw [integral, lsum_apply, sum_monomial_index _ _ (by simp)]
  simp [smul_monomial]

theorem derivative_integral (f : K[X]) : derivative (integral f) = f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | monomial n a =>
    have : (n : K) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
    rw [integral_monomial, derivative_monomial]
    congr 1
    push_cast
    field_simp

omit [CharZero K] in
theorem integral_zero (f : K[X]) : (integral f).eval 0 = 0 := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, eval_add, hf, hg, add_zero]
  | monomial n a => rw [integral_monomial, eval_monomial, zero_pow n.succ_ne_zero, mul_zero]

/-- Over a field of characteristic `0`, polynomials with the same derivative and the same value at `0` are equal. -/
theorem same {f g : K[X]} (h : derivative f = derivative g) (h0 : f.eval 0 = g.eval 0) : f = g := by
  have := derivative_eq_zero (p := f - g) |>.1 (by rw [derivative_sub, h, sub_self])
  rw [natDegree_eq_zero] at this
  obtain ⟨c, hc⟩ := this
  have c0 : c = 0 := by
    have := congrArg (Polynomial.eval 0) hc
    rwa [eval_C, eval_sub, h0, sub_self] at this
  rw [c0, C_0] at hc
  exact sub_eq_zero.1 hc.symm

end Integral

/-- The claim `m7`. -/
theorem certificate :
    (∀ (R : Type*) [CommRing R] (n : ℕ) (A B : Matrix (Fin n) (Fin n) R), A * B = 1 → B * A = 1) ∧
    -- the derivative `a` and the integral `b`: for each `f` there is exactly one such `F`, and `b` is linear
    ((∀ f : ℝ[X], ∃! F : ℝ[X], derivative F = f ∧ F.eval 0 = 0) ∧
      (∃ b : Module.End ℝ ℝ[X], ∀ f, derivative (b f) = f ∧ (b f).eval 0 = 0) ∧
      ∀ a b : Module.End ℝ ℝ[X], (∀ f, a f = derivative f) → (∀ f, derivative (b f) = f ∧ (b f).eval 0 = 0) →
        a * b = 1 ∧ (∀ f, (b * a) f = f - C (f.eval 0)) ∧ ∀ f, (1 - b * a) f = C (f.eval 0)) ∧
    (∀ (S : Type*) [Ring S] (a b : S), a * b = 1 →
      (1 - b * a) * (1 - b * a) = 1 - b * a ∧ a * (1 - b * a) = 0 ∧ (1 - b * a) * b = 0) ∧
    ∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (e : Basis ℕ K V) (s t p q : Module.End K V),
      Moves e s t p q → 1 - s * p = t * q ∧ s * p ≠ 1 := by
  refine ⟨fun R _ n A B h => matrices A B h, ⟨fun f => ⟨integral f, ⟨derivative_integral f, integral_zero f⟩,
    fun F hF => same (hF.1.trans (derivative_integral f).symm) (hF.2.trans (integral_zero f).symm)⟩,
    ⟨integral, fun f => ⟨derivative_integral f, integral_zero f⟩⟩, fun a b ha hb => ?_⟩, fun S _ a b h => ?_,
    fun K V _ _ _ e s t p q h => ?_⟩
  · have ba : ∀ f, (b * a) f = f - C (f.eval 0) := fun f => by
      refine same ?_ ?_
      · rw [mul_apply_eq_comp, (hb _).1, ha, derivative_sub, derivative_C, sub_zero]
      · rw [mul_apply_eq_comp, (hb _).2, eval_sub, eval_C, sub_self]
    refine ⟨LinearMap.ext fun f => ?_, ba, fun f => ?_⟩
    · rw [mul_apply_eq_comp, ha, (hb f).1, one_apply_eq_self]
    · rw [LinearMap.sub_apply, ba, one_apply_eq_self, sub_sub_cancel]
  · have h1 : a * (1 - b * a) = 0 := by rw [mul_sub, ← mul_assoc, h, one_mul, mul_one, sub_self]
    refine ⟨?_, h1, by rw [sub_mul, mul_assoc, h, one_mul, mul_one, sub_self]⟩
    rw [sub_mul, one_mul, mul_assoc, h1, mul_zero, sub_zero]
  · obtain ⟨-, -, -, -, sum⟩ := relations h
    refine ⟨by rw [← sum, add_sub_cancel_left], fun h1 => e.ne_zero 1 ?_⟩
    have := LinearMap.congr_fun h1 (e 1)
    rw [mul_apply_eq_comp, show p (e 1) = 0 from h.p_odd 0, map_zero] at this
    exact this.symm

end Arche.Developments.HowMany.Claim7
