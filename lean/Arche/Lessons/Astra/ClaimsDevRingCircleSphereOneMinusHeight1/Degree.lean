import Arche.Lessons.Next.N1Circle.SphereDegree

namespace Arche.Lessons.Astra.ClaimsDevRingCircleSphereOneMinusHeight1.Degree
open Arche.Lessons.Next.N1Circle.SphereDegree MvPolynomial

theorem degree (K : Type*) [Field K] [CharZero K] :
    (∀ f : S K, IsLeast {n | ∃ F, mk F = f ∧ F.totalDegree = n} (deg f)) ∧
    (∀ f g : S K, f ≠ 0 → g ≠ 0 → f*g ≠ 0 ∧ deg (f*g) = deg f + deg g) ∧
    (∀ f : S K, IsUnit f ↔ ∃ c : K, c ≠ 0 ∧ f = mk (C c)) ∧
    (∀ f : S K, deg f = 1 → Irreducible f) := by
  refine ⟨fun f => ⟨exists_rep f, ?_⟩, fun _ _ hf hg => ⟨mul_ne hf hg,deg_mul hf hg⟩,
    Arche.Lessons.Next.N1Circle.SphereDegree.isUnit_iff, fun f h => irreducible_of_deg ?_ h⟩
  · rintro n ⟨F,rfl,rfl⟩
    exact deg_le _
  · rintro rfl
    have e : deg (0 : S K) = 0 := (deg_eq_zero_iff _).mpr ⟨0, by simp⟩
    omega

end Arche.Lessons.Astra.ClaimsDevRingCircleSphereOneMinusHeight1.Degree
