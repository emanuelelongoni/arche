import Arche.Lessons.Astra.ClaimsHomology1.Shared

namespace Arche.Lessons.Astra.ClaimsHomology1.Walls

open Arche.Lessons.Singular
open Pairs Chains Subdivision Arche.Lessons.Singular.Small Shared
noncomputable section
variable {R : Type} [CommRing R]


/-- A straight boundary and even arbitrary singular fillings suffice to
construct a filling by straight triangles, without changing the boundary. -/
theorem certificate {A B : Set Space3} (ha : IsClosed A) (hb : IsClosed B)
    {z : Chain R Space3 2} (hz : Flat z) {a b : Chain R Space3 3}
    (ua : a ∈ region R Aᶜ 3) (ub : b ∈ region R Bᶜ 3)
    (da : bd R Space3 2 a = z) (_db : bd R Space3 2 b = z)
    (h : Fills (A ∩ B)ᶜ (a-b)) : FlatFills (A ∪ B)ᶜ z := by
  rw [Set.compl_inter] at h
  apply affine (ha.union hb).isOpen_compl hz
  rw [Set.compl_union]
  exact glue ha.isOpen_compl hb.isOpen_compl ua ub da h

end
end Arche.Lessons.Astra.ClaimsHomology1.Walls
