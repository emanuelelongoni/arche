import Arche.Lessons.Rings.NineteenNorm

namespace Arche.Lessons.Astra.ClaimsDevRingEuclidNineteenPrincipalDoubleTheQuotient1.Obstruction

open Arche.Minus19 Arche.Lessons.Rings.Euclid

/-- Only the division property is assumed. The least nonunit would
allow only zero or unit remainders, contradicted by dividing 2 and θ. -/
theorem impossible : ¬ ∃ s : Nonzero R → ℕ, HasDivision s := by
  classical
  rintro ⟨s, div⟩
  let P := fun n => ∃ a : Nonzero R, ¬ IsUnit a.val ∧ s a = n
  have two := arithmetic.2.2.1
  have hp : ∃ n, P n := ⟨_, ⟨2,two.ne_zero⟩,two.not_isUnit,rfl⟩
  obtain ⟨a,hu,e⟩ := Nat.find_spec hp
  apply noSide
  refine ⟨a.val, a.property, hu, fun b => ?_⟩
  obtain ⟨q,r,eq,hr⟩ := div a b
  refine ⟨q,r,eq,?_⟩
  rcases hr with hz | ⟨hn,lt⟩
  · exact Or.inl hz
  right
  by_contra h
  rw [e] at lt
  exact lt.not_ge (Nat.find_min' hp ⟨⟨r, hn⟩,h,rfl⟩)

end Arche.Lessons.Astra.ClaimsDevRingEuclidNineteenPrincipalDoubleTheQuotient1.Obstruction
