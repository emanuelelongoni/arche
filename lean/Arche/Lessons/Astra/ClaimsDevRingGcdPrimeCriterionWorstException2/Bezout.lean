import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.PrincipalIdealDomainOfPrime
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevRingGcdPrimeCriterionWorstException2.Bezout

open HahnSeries

/-- Hahn series with rational coefficients and rational exponents of nonnegative order. -/
def V : ValuationSubring (HahnSeries ℚ ℚ) where
  carrier := {x | 0 ≤ x.orderTop}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro x y hx hy
    exact (le_inf hx hy).trans (min_orderTop_le_orderTop_add (x := x) (y := y))
  neg_mem' := by
    intro x hx
    change 0 ≤ (-x).orderTop
    rwa [orderTop_neg]
  mul_mem' := by
    intro x y hx hy
    change 0 ≤ (x * y).orderTop
    rw [orderTop_mul]
    exact add_nonneg hx hy
  mem_or_inv_mem' := by
    intro x
    change 0 ≤ x.orderTop ∨ 0 ≤ (x⁻¹).orderTop
    by_cases h : x = 0
    · simp [h]
    by_contra! hneg
    have := add_neg_of_neg_of_nonpos hneg.1 hneg.2.le
    rw [← orderTop_mul, mul_inv_cancel₀ h, orderTop_one] at this
    exact lt_irrefl _ this

/-- Every series in this ideal has strictly positive order, with no least such order. -/
def positive : Ideal V where
  carrier := {x | 0 < (x : HahnSeries ℚ ℚ).orderTop}
  zero_mem' := by change 0 < orderTop (0 : HahnSeries ℚ ℚ); simp
  add_mem' := by
    intro x y hx hy
    exact (lt_min hx hy).trans_le (min_orderTop_le_orderTop_add (x := (x : HahnSeries ℚ ℚ)) (y := (y : HahnSeries ℚ ℚ)))
  smul_mem' := by
    intro x y hy
    change 0 < ((x : HahnSeries ℚ ℚ) * (y : HahnSeries ℚ ℚ)).orderTop
    rw [orderTop_mul]
    exact lt_of_lt_of_le hy (le_add_of_nonneg_left x.property)

private theorem smaller (a : WithTop ℚ) (ha : 0 < a) :
    ∃ q : ℚ, 0 < (q : WithTop ℚ) ∧ (q : WithTop ℚ) < a := by
  cases a with
  | top => exact ⟨1, by norm_num, WithTop.coe_lt_top _⟩
  | coe a =>
    have h : 0 < a := WithTop.coe_lt_coe.mp ha
    exact ⟨a / 2, WithTop.coe_lt_coe.mpr (half_pos h), WithTop.coe_lt_coe.mpr (half_lt_self h)⟩

private theorem nonprincipal : ¬ positive.IsPrincipal := by
  rintro ⟨g, hg⟩
  change positive = Ideal.span {g} at hg
  have hp : g ∈ positive := hg.symm ▸ Ideal.mem_span_singleton_self g
  obtain ⟨q, hq, hlt⟩ := smaller (g : HahnSeries ℚ ℚ).orderTop hp
  let y : V := ⟨single q 1, by
    change 0 ≤ (single q (1 : ℚ)).orderTop
    rw [orderTop_single one_ne_zero]
    exact hq.le⟩
  have hy : (y : HahnSeries ℚ ℚ).orderTop = q := orderTop_single one_ne_zero
  have hym : y ∈ positive := by
    change 0 < (y : HahnSeries ℚ ℚ).orderTop
    rwa [hy]
  rw [hg, Ideal.mem_span_singleton] at hym
  obtain ⟨z, hz⟩ := hym
  apply hlt.not_ge
  rw [← hy, hz]
  change _ ≤ ((g : HahnSeries ℚ ℚ) * (z : HahnSeries ℚ ℚ)).orderTop
  rw [orderTop_mul]
  exact le_add_of_nonneg_right z.property

theorem one :
    (∀ (R : Type*) [CommRing R] [IsDomain R],
      (∀ P : Ideal R, P.IsPrime → P.IsPrincipal) → IsPrincipalIdealRing R) ∧
    (∀ (R : Type*) [CommRing R] [IsDomain R] (t : R),
      (∀ P : Ideal R, P.IsPrime → P = ⊥ ∨ P = Ideal.span {t}) → IsPrincipalIdealRing R) ∧
    IsDomain V ∧ (⊥ : Ideal V).IsPrime ∧ (⊥ : Ideal V).IsPrincipal ∧
    (∀ x y : V, (Ideal.span {x, y} : Ideal V).IsPrincipal) ∧
    ¬ positive.IsPrincipal ∧ ¬ positive.FG ∧ ¬ IsPrincipalIdealRing V := by
  refine ⟨fun _ _ _ h => IsPrincipalIdealRing.of_prime h, ?_, inferInstance, inferInstance,
    inferInstance, fun x y => inferInstance, nonprincipal, ?_, ?_⟩
  · intro R _ _ t h
    apply IsPrincipalIdealRing.of_prime
    intro P hP
    rcases h P hP with rfl | rfl <;> infer_instance
  · exact fun h => nonprincipal (IsBezout.isPrincipal_of_FG positive h)
  · exact fun h => nonprincipal (h.principal positive)

end Arche.Lessons.Astra.ClaimsDevRingGcdPrimeCriterionWorstException2.Bezout
