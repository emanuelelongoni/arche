import Arche.Lessons.Astra.NtUnitsNumbers1.Small
import Arche.Lessons.NumberFieldUnits.Minkowski

namespace Arche.Lessons.Astra.NtUnitsNumbers1.Principal
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtUnitsNumbers1.Shared
open NumberField NumberField.InfinitePlace Module
open scoped IntermediateField nonZeroDivisors
open Arche.Lessons.Astra.NtUnitsNumbers1.Whole
open Arche.Lessons.Frobenius.Factorisation
open Arche.Lessons.Astra.NtUnitsNumbers1.Factors
open Arche.Lessons.Astra.NtUnitsNumbers1.Small
open Arche.Lessons.NumberFieldUnits.Integers Arche.Lessons.NumberFieldUnits.Minkowski

/-! Step 3. Use the small-factor computation in every ideal class. -/

theorem boundSmall : M K < 9 := by
  rw [M, Shared.signature.2, degree, discriminant]
  have r : √|((-972:ℤ):ℝ)| < 31.2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have p := Real.pi_gt_d2
  have q : 4/Real.pi < 1.28 := by rw [div_lt_iff₀ Real.pi_pos]; linarith
  have q0 : 0 < 4/Real.pi := by positivity
  have F : ((Nat.factorial 3 : ℕ):ℝ)/((3:ℕ):ℝ)^3 = 6/27 := by norm_num [Nat.factorial]
  rw [F, pow_one]
  have r0 := Real.sqrt_nonneg |((-972:ℤ):ℝ)|
  nlinarith


theorem smallIdealPrincipal (I : Ideal (𝓞 K)) (h : Ideal.absNorm I ≤ 8) :
    I.IsPrincipal := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact inferInstanceAs (⊥ : Ideal (𝓞 K)).IsPrincipal
  | h₂ I hi =>
    rw [Ideal.isUnit_iff.mp hi]
    infer_instance
  | h₃ I P hi hp ih =>
    have pos : 0 < Ideal.absNorm (P*I) := Nat.pos_of_ne_zero
      (Ideal.absNorm_eq_zero_iff.not.mpr (mul_ne_zero hp.ne_zero hi))
    have L := (Nat.le_of_dvd pos (Ideal.absNorm_dvd_absNorm_of_le (Ideal.mul_le_left :
      P*I ≤ P))).trans h
    have R := (Nat.le_of_dvd pos (Ideal.absNorm_dvd_absNorm_of_le (Ideal.mul_le_right :
      P*I ≤ I))).trans h
    obtain ⟨⟨x, e⟩⟩ := smallPrime (Ideal.isPrime_of_prime hp) hp.ne_zero L
    obtain ⟨⟨y, f⟩⟩ := ih R
    refine ⟨⟨x*y, ?_⟩⟩
    change P * I = Ideal.span {x*y}
    rw [e, f]
    exact Ideal.span_singleton_mul_span_singleton _ _

theorem principal (I : Ideal (𝓞 K)) : I.IsPrincipal := by
  by_cases h : I = ⊥
  · subst I; infer_instance
  have hI := mem_nonZeroDivisors_of_ne_zero h
  obtain ⟨⟨J, hJ⟩, e, n⟩ := smallIdeal (ClassGroup.mk0 ⟨I, hI⟩)
  have s : Ideal.absNorm J < 9 := by
    rw [absNorm_eq]
    exact_mod_cast (show (N J : ℝ) < 9 from n.trans_lt boundSmall)
  have pJ := smallIdealPrincipal J (by omega)
  rw [(ClassGroup.mk0_eq_one_iff hJ).mpr pJ] at e
  exact (ClassGroup.mk0_eq_one_iff hI).mp e.symm

theorem principalZ (I : Ideal Z) : I.IsPrincipal := by
  have : IsPrincipalIdealRing (𝓞 K) := ⟨principal⟩
  have := IsPrincipalIdealRing.of_surjective (iso : 𝓞 K →ₐ[ℤ] Z) iso.surjective
  exact this.principal I
end
end Arche.Lessons.Astra.NtUnitsNumbers1.Principal

