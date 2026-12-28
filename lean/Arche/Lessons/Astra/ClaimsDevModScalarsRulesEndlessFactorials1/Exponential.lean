import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevModScalarsRulesEndlessFactorials1.Exponential
open Polynomial NormedSpace
open scoped Real

lemma exists_poly {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [FiniteDimensional ℂ A]
    (T : A) : ∃ p : ℂ[X], exp T = aeval T p := by
  let : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hclosed : IsClosed (Algebra.adjoin ℂ {T} : Set A) :=
    (Algebra.adjoin ℂ {T}).toSubmodule.isClosed_of_finiteDimensional
  have h := exp_mem (R := ℂ) (s := Algebra.adjoin ℂ {T}) hclosed
    (Algebra.subset_adjoin (Set.mem_singleton T))
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h
  obtain ⟨p,hp⟩ := h
  exact ⟨p,hp.symm⟩

lemma impossible : ¬ ∃ p : ℂ[X], ∀ z : ℂ, Complex.exp z = p.eval z := by
  rintro ⟨p,hp⟩
  let w : ℂ := 2 * π * Complex.I
  have hw : w ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hinj : Function.Injective (fun k : ℤ => (k:ℂ) * w) :=
    fun _ _ h => Int.cast_injective (mul_right_cancel₀ hw h)
  have he : p = 1 := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨k,rfl⟩
    change p.eval _ = (1 : ℂ[X]).eval _
    rw [← hp, eval_one]
    exact Complex.exp_int_mul_two_pi_mul_I k
  have h := congrArg Complex.re (hp 1)
  rw [he, eval_one, ← Complex.ofReal_one, ← Complex.ofReal_exp, Complex.ofReal_re,
    Complex.ofReal_re] at h
  exact (Real.one_lt_exp_iff.mpr zero_lt_one).ne' h

theorem certificate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] :
    (∀ T : E →L[ℂ] E, ∃ p : ℂ[X], exp T = aeval T p) ∧
    ¬ ∃ p : ℂ[X], ∀ T : ℂ →L[ℂ] ℂ, exp T = aeval T p := by
  refine ⟨fun T => exists_poly T, ?_⟩
  rintro ⟨p,hp⟩
  apply impossible
  refine ⟨p, fun z => ?_⟩
  have h := hp (algebraMap ℂ (ℂ →L[ℂ] ℂ) z)
  rw [aeval_algebraMap_apply_eq_algebraMap_eval, ← algebraMap_exp_comm,
    ← Complex.exp_eq_exp_ℂ] at h
  exact (FaithfulSMul.algebraMap_injective ℂ (ℂ →L[ℂ] ℂ)) h

end Arche.Lessons.Astra.ClaimsDevModScalarsRulesEndlessFactorials1.Exponential
