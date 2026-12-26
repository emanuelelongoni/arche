import Mathlib.RingTheory.Localization.Ideal

namespace Arche.Lessons.Astra.ClaimsDevRingCircleCutOnePointRemoved1.Fractions

theorem ideals {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (f : R) [IsLocalization (Submonoid.powers f) S] (J : Ideal S) :
    (∃ I : Ideal R, (∀ a, a ∈ I ↔ algebraMap R S a ∈ J) ∧
      ∀ z : S, z ∈ J ↔ ∃ a ∈ I, ∃ k : ℕ, z * algebraMap R S (f ^ k) = algebraMap R S a) ∧
    (∀ I : Ideal R, ∀ k : ℕ, f ^ k ∈ I → I.map (algebraMap R S) = ⊤) := by
  have unit (k : ℕ) : IsUnit (algebraMap R S (f ^ k)) :=
    IsLocalization.map_units S (⟨f ^ k, k, rfl⟩ : Submonoid.powers f)
  constructor
  · refine ⟨J.comap (algebraMap R S), fun _ => Iff.rfl, fun z => ?_⟩
    constructor
    · intro hz
      obtain ⟨⟨a, d, k, rfl⟩, e⟩ := IsLocalization.surj (Submonoid.powers f) z
      refine ⟨a, ?_, k, e⟩
      change algebraMap R S a ∈ J
      rw [← e]
      exact J.mul_mem_right _ hz
    · rintro ⟨a, ha, k, e⟩
      rw [← J.unit_mul_mem_iff_mem (unit k), mul_comm, e]
      exact ha
  · intro I k hk
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hk) (unit k)

end Arche.Lessons.Astra.ClaimsDevRingCircleCutOnePointRemoved1.Fractions
