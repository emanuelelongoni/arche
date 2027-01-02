import Arche.Lessons.Next.N1Factoring.Count

namespace Arche.Lessons.Astra.ClaimsDevRingFactoringCountFiveEquations2.Repeated

open Polynomial Arche.Lessons.Next.N1Factoring.Count

noncomputable def f : (ZMod 2)[X] := X ^ 2

/-- If X divides p or p-1, the corresponding square vanishes modulo X². -/
private lemma solutions (a : AdjoinRoot f) : a ^ 2 = a ↔ a = 0 ∨ a = 1 := by
  constructor
  · obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
    intro h
    have hd : (X : (ZMod 2)[X]) ∣ p * (p - 1) := by
      rw [← map_pow, AdjoinRoot.mk_eq_mk] at h
      rw [mul_sub, mul_one, ← sq]
      exact dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) h
    rcases prime_X.dvd_or_dvd hd with h0 | h1
    · left
      rw [← h, ← map_pow, AdjoinRoot.mk_eq_zero]
      exact pow_dvd_pow_of_dvd h0 2
    · right
      have hz := AdjoinRoot.mk_eq_zero.mpr (show f ∣ (p - 1) ^ 2 from
        pow_dvd_pow_of_dvd h1 2)
      rw [map_pow, map_sub, map_one] at hz
      linear_combination h - hz
  · rintro (rfl | rfl) <;> simp

/-- The fixed-point equation is linear and has only constant solutions, yet
the only monic irreducible factor occurs twice. Contrast the irreducible
quintic from the reading with the same fixed points. -/
theorem withoutTheDerivative :
    (∀ a : AdjoinRoot f, a ^ 2 = a ↔ a = 0 ∨ a = 1) ∧
    (0 : AdjoinRoot f) ≠ 1 ∧
    ¬ Irreducible f ∧ factors f = {X} ∧ (factors f).ncard ≠ 2 ∧
    (∃ L : AdjoinRoot f →ₗ[ZMod 2] AdjoinRoot f, ∀ a, L a = a ^ 2) ∧
    f = X * X ∧ ¬ NoSquare f ∧ derivative f = 0 ∧ f ∣ derivative f ∧
    (∀ a : AdjoinRoot f₂, a ^ 2 = a ↔ a = 0 ∨ a = 1) ∧ Irreducible f₂ := by
  have hx : Irreducible (X : (ZMod 2)[X]) := irreducible_X
  have hf : f = X * X := sq _
  have hs : factors f = {X} := by
    ext g
    constructor
    · rintro ⟨hm, hi, hd⟩
      exact eq_of_monic_of_associated hm monic_X
        (hi.associated_of_dvd hx (hi.prime.dvd_of_dvd_pow hd))
    · rintro rfl
      exact ⟨monic_X, hx, dvd_pow_self _ (by decide : 2 ≠ 0)⟩
  have hD : derivative f = 0 := by
    rw [hf, derivative_mul, derivative_X, one_mul, mul_one, ← two_mul, two_zero, zero_mul]
  have : Nontrivial (AdjoinRoot f) := AdjoinRoot.nontrivial f (by simp [f])
  refine ⟨solutions, zero_ne_one, ?_, hs, by simp [hs], ⟨power f, ?_⟩, hf,
    fun h => h X (by simp) dvd_rfl, hD, by simp [hD], ?_, irreducible₂⟩
  · exact fun hi => (hi.isUnit_or_isUnit hf).elim hx.not_isUnit hx.not_isUnit
  · simp [ZMod.card]
  · simpa only [mem_fixed, ZMod.card] using fixed₂

end Arche.Lessons.Astra.ClaimsDevRingFactoringCountFiveEquations2.Repeated
