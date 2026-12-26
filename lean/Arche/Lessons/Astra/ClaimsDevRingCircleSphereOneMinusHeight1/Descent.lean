import Arche.Lessons.Next.N1Circle.Nagata
import Mathlib.RingTheory.Localization.Away.Basic

namespace Arche.Lessons.Astra.ClaimsDevRingCircleSphereOneMinusHeight1.Descent
open Arche.Lessons.Next.N1Circle

theorem descent {R : Type*} [CommRing R] [IsDomain R]
    (atomic : ∀ a : R, a ≠ 0 → ¬ IsUnit a →
      ∃ s : Multiset R, (∀ q ∈ s, Irreducible q) ∧ s.prod = a)
    {p : R} (hp : Prime p) (L : Type*) [CommRing L] [Algebra R L] [IsLocalization.Away p L] :
    (∀ a : R, ¬ p ∣ a →
      (Irreducible a → Irreducible (algebraMap R L a)) ∧
      ∀ b : R, algebraMap R L a ∣ algebraMap R L b → a ∣ b) ∧
    (UniqueFactorizationMonoid L → UniqueFactorizationMonoid R) := by
  have prod : ∀ m ∈ Submonoid.powers p, Kaplansky.IsPrimeProduct m := by
    rintro _ ⟨n,rfl⟩
    exact ⟨1,Multiset.replicate n p,isUnit_one,
      fun q h => Multiset.eq_of_mem_replicate h ▸ hp, by simp⟩
  refine ⟨fun a ha => ?_, Nagata.nagata R atomic _ prod L⟩
  have clear : ∀ m ∈ Submonoid.powers p, ∀ q, Prime q → q ∣ m → ¬ q ∣ a := by
    rintro _ ⟨n,rfl⟩ q hq h d
    exact ha (((hq.dvd_prime_iff_associated hp).mp (hq.dvd_of_dvd_pow h)).symm.dvd.trans d)
  exact ⟨fun h => Nagata.step2 _ prod L h clear,fun _ => Nagata.step1 _ prod L clear⟩

end Arche.Lessons.Astra.ClaimsDevRingCircleSphereOneMinusHeight1.Descent
