import Arche.Lessons.Next.N1Circle.Cut

namespace Arche.Lessons.Astra.ClaimsDevRingCircleSphereOneMinusHeight2.Nagata

open Arche.Lessons.Next.N1Circle
open Arche.Lessons.Next.N1Circle.Kaplansky

/-- The factorisation assumption in the question. -/
def Factors (R : Type*) [CommRing R] : Prop :=
  ∀ a : R, a ≠ 0 → ¬ IsUnit a → ∃ s : Multiset R, (∀ q ∈ s, Irreducible q) ∧ s.prod = a

/-- The prime and prime-product implications, and a single counterexample
to both the irreducible version and the unconditional version. -/
theorem use_the_theorem :
    (∀ (R : Type*) [CommRing R] [IsDomain R], Factors R → ∀ f : R, f ≠ 0 →
      UniqueFactorizationMonoid (Localization.Away f) →
      (Prime f → UniqueFactorizationMonoid R) ∧
      (¬ UniqueFactorizationMonoid R → ¬ IsPrimeProduct f)) ∧
    (IsDomain Trig ∧ Factors Trig ∧
      let f : Trig := 1 - sin 1
      f ≠ 0 ∧ Irreducible f ∧ IsDomain (Localization.Away f) ∧
        UniqueFactorizationMonoid (Localization.Away f) ∧ ¬ UniqueFactorizationMonoid Trig) := by
  constructor
  · intro R _ _ hf f _ hU
    have lift (h : IsPrimeProduct f) : UniqueFactorizationMonoid R := by
      apply Arche.Lessons.Next.N1Circle.Nagata.nagata R hf
        (Submonoid.powers f) _ (Localization.Away f) hU
      rintro _ ⟨n, rfl⟩
      exact (primeProducts R).pow_mem (show f ∈ primeProducts R from h) n
    exact ⟨fun hp => lift ⟨1, {f}, isUnit_one, by simpa using hp, by simp⟩,
      fun hno h => hno (lift h)⟩
  · refine ⟨inferInstance, fun g hg hu => Degree.factor _ g hg hu rfl, ?_⟩
    let f : Trig := 1 - sin 1
    have irr : Irreducible f := by
      apply Degree.irreducible
      rw [show f = Degree.line 1 0 (-1) by simp [f, Degree.line, sub_eq_add_neg]]
      exact Degree.deg_line (Or.inr (by norm_num))
    have hz : val (Real.pi / 2) f = 0 := by simp [f, Real.sin_pi_div_two]
    have := Cut.frac_domain irr.ne_zero
    exact ⟨irr.ne_zero, irr, this,
      Cut.unique_of_principal (Localization.Away f) (Cut.principal irr.ne_zero hz), CircleRings.trig_not_unique⟩

end Arche.Lessons.Astra.ClaimsDevRingCircleSphereOneMinusHeight2.Nagata
