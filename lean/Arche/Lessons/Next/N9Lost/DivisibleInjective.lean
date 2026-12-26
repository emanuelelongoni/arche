import Arche.Lessons.Next.N9Grid.SequencesFunctions
import Arche.Lessons.Next.N9Lost.Injective

/-!
# Over a principal ideal domain injective means divisible

Certificate for `mod.lost.divisible-injective.proof`.
-/

set_option autoImplicit false

noncomputable section

namespace Arche.Lessons.Next.N9Lost.DivisibleInjective

open Injective N9Grid.Divisible Polynomial
open N9Grid.SequencesFunctions (shift sequences_functions)
open LinearOde.ConstantCoefficients (D)

universe u v w

variable {R : Type u} {E : Type v} [CommRing R] [IsDomain R] [AddCommGroup E] [Module R E]

/-- As `R` has no zero divisors, `r a ↦ r f` is a well-defined linear map on the ideal `(a)`. -/
theorem on_ideal {a : R} (ha : a ≠ 0) (f : E) :
    ∃ h : Ideal.span {a} →ₗ[R] E, ∀ r (hr : r * a ∈ Ideal.span {a}), h ⟨r * a, hr⟩ = r • f := by
  let p : R →ₗ[R] Ideal.span {a} :=
    LinearMap.codRestrict _ (LinearMap.toSpanSingleton R R a) fun r =>
      Ideal.mem_span_singleton'.2 ⟨r, rfl⟩
  have hp : Function.Surjective p := by
    rintro ⟨x, hx⟩
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    exact ⟨r, rfl⟩
  obtain ⟨h, hh⟩ := descend p hp (LinearMap.toSpanSingleton R E f) fun r hr => by
    have : r * a = 0 := congrArg Subtype.val hr
    rw [(mul_eq_zero.1 this).resolve_right ha, map_zero]
  exact ⟨h, fun r _ => hh r⟩

/-- Step 1. An injective module over an integral domain is divisible. -/
theorem divisible_of_injective (h : IsInjective.{u, v, max u w} R E) : IsDivisible R E := by
  intro a ha f
  obtain ⟨k, hk⟩ := on_ideal ha f
  obtain ⟨g, hg⟩ := h.baer _ k
  have hm : (1 : R) * a ∈ Ideal.span {a} := Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self a)
  refine ⟨g 1, ?_⟩
  calc a • g 1 = g (1 * a) := by rw [← map_smul, smul_eq_mul, mul_one, one_mul]
    _ = f := by rw [hg _ hm, hk 1 hm, one_smul]

omit [IsDomain R] in
/-- Step 2. A divisible module over a principal ideal domain is injective. -/
theorem injective_of_divisible [IsPrincipalIdealRing R] (h : IsDivisible R E) :
    IsInjective.{u, v, w} R E := by
  refine of_baer fun I k => ?_
  obtain ⟨a, rfl⟩ := IsPrincipalIdealRing.principal I
  by_cases ha : a = 0
  · refine ⟨0, fun x hx => ?_⟩
    have : (⟨x, hx⟩ : Submodule.span R {a}) = 0 := Subtype.ext (by simpa [ha] using hx)
    rw [this, map_zero, LinearMap.zero_apply]
  · have haI : a ∈ Submodule.span R {a} := Submodule.mem_span_singleton_self a
    obtain ⟨y, hy⟩ := h a ha (k ⟨a, haI⟩)
    refine ⟨LinearMap.toSpanSingleton R E y, fun x hx => ?_⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
    calc (r * a) • y = r • k ⟨a, haI⟩ := by rw [mul_smul, hy]
      _ = k ⟨r * a, hx⟩ := (map_smul k r _).symm

theorem rat_divisible : IsDivisible ℤ ℚ := fun a ha f =>
  ⟨f / a, by rw [zsmul_eq_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.2 ha)]⟩

theorem circle_divisible : IsDivisible ℤ (AddCircle (1 : ℚ)) := fun a ha f => by
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective f
  obtain ⟨y, hy⟩ := rat_divisible a ha q
  exact ⟨QuotientAddGroup.mk y, by rw [← hy]; rfl⟩

/-- `mod.lost.divisible-injective.proof`.  (a) An injective module over an integral domain is divisible.
(b) A divisible module over a principal ideal domain is injective.  So `ℚ` and `ℚ/ℤ` are injective over
`ℤ`, and over the polynomials in one variable the space of all sequences with the shift and the space of
the smooth functions `ℝ → ℂ` with the derivative. -/
theorem divisible_injective :
    (∀ (R : Type u) (E : Type v) [CommRing R] [IsDomain R] [AddCommGroup E] [Module R E],
      IsInjective.{u, v, max u w} R E → ∀ a : R, a ≠ 0 → ∀ f : E, ∃ y : E, a • y = f) ∧
    (∀ (R : Type u) (E : Type v) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup E]
      [Module R E],
      (∀ a : R, a ≠ 0 → ∀ f : E, ∃ y : E, a • y = f) → IsInjective.{u, v, w} R E) ∧
    IsInjective.{0, 0, w} ℤ ℚ ∧ IsInjective.{0, 0, w} ℤ (AddCircle (1 : ℚ)) ∧
    (∀ (K : Type u) [Field K], IsInjective.{u, u, w} K[X] (Module.AEval' (shift K))) ∧
    IsInjective.{0, 0, w} ℂ[X] (Module.AEval' D) :=
  ⟨fun _ _ _ _ _ _ => divisible_of_injective.{u, v, w}, fun _ _ _ _ _ _ _ => injective_of_divisible,
    injective_of_divisible rat_divisible, injective_of_divisible circle_divisible,
    fun K _ => injective_of_divisible (sequences_functions.1 K).divisible,
    injective_of_divisible sequences_functions.{0}.2.divisible⟩

end Arche.Lessons.Next.N9Lost.DivisibleInjective
