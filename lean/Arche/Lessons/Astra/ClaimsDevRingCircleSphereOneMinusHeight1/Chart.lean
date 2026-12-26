import Arche.Lessons.Next.N1Circle.Sphere

namespace Arche.Lessons.Astra.ClaimsDevRingCircleSphereOneMinusHeight1.Chart
open Arche.Lessons.Next.N1Circle.Sphere
open MvPolynomial (X)

theorem chart :
    ((1 - c 2) * v = 1 ∧
    ∃ e : B ≃+* Sw, (∀ F : MvPolynomial (Fin 2) ℝ, e (algebraMap _ B F) = pq F) ∧
      e (bX 0) = c 0 * v ∧ e (bX 1) = c 1 * v ∧
      (∀ a : Sw, ∃ (k : ℕ) (F : MvPolynomial (Fin 2) ℝ),
        a * (1 + (c 0 * v)^2 + (c 1 * v)^2)^k = pq F)) ∧
    (∀ (A : Type*) [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
      (f : A), f ≠ 0 → IsDomain (Localization.Away f) ∧
        UniqueFactorizationMonoid (Localization.Away f)) := by
  refine ⟨⟨w_v,iso,fromB_map,?_,?_,?_⟩,?_⟩
  · change fromB (algebraMap _ B (X 0)) = _
    rw [fromB_map]; simp [pq]
  · change fromB (algebraMap _ B (X 1)) = _
    rw [fromB_map]; simp [pq]
  · intro a
    obtain ⟨b,rfl⟩ := iso.surjective a
    obtain ⟨k,F,h⟩ := IsLocalization.Away.surj den b
    refine ⟨k,F,?_⟩
    change fromB b * _ = _
    rw [den_pq, ← pq_den, ← fromB_map, ← fromB_map, ← map_pow, ← map_mul, h]
  · intro A _ _ _ f hf
    apply fractions_unique (Submonoid.powers f)
    rintro ⟨n,h⟩
    exact pow_ne_zero n hf h

end Arche.Lessons.Astra.ClaimsDevRingCircleSphereOneMinusHeight1.Chart
