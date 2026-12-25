import Arche.Lessons.First.W3Natural.Groups
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit false

namespace Arche.Developments.RuleForEveryone.Claim3

/-!
Certificate for the claim `m3` of `dev.cat.natural.power-maps.a-rule-for-everyone`, stated at "Many old
friends pass this test". `Group.Abelianization G` is `G^ab`, the quotient of `G` by its derived subgroup,
`Group.Abelianization.of` is the projection onto it, and `abel` is the functor `G ↦ G^ab`.
-/

open CategoryTheory
open Arche.Lessons.First.W3Natural.Groups (abel induced)

universe u v w

/-- Claim `m3`. First the projections `G → G^ab`: they reach everything, every homomorphism from `G` to a
commutative group comes from exactly one on `G^ab`, the square for `f : G → H` commutes, and the projections
are the components of a natural transformation from the identity functor. Then the determinant, for matrices
of any finite size, and its case of the reduction modulo `7`. -/
theorem certificate :
    (∀ (G : Type u) [Group G], Function.Surjective (Group.Abelianization.of : G →* Group.Abelianization G) ∧
      ∀ (A : Type v) [CommGroup A] (k : G →* A),
        ∃! l : Group.Abelianization G →* A, ∀ x, l (Group.Abelianization.of x) = k x) ∧
    (∀ (G H : Type u) [Group G] [Group H] (f : G →* H) (x : G),
      induced f (Group.Abelianization.of x) = Group.Abelianization.of (f x)) ∧
    (∃ p : 𝟭 GrpCat.{u} ⟶ abel ⋙ forget₂ CommGrpCat.{u} GrpCat.{u},
      ∀ (G : GrpCat.{u}) (x : G), p.app G x = (Group.Abelianization.of x : Group.Abelianization G)) ∧
    (∀ (R : Type u) (S : Type v) [CommRing R] [CommRing S] (f : R →+* S)
      (n : Type w) [Fintype n] [DecidableEq n] (A : Matrix n n R),
      f A.det = (Matrix.of fun i j => f (A i j)).det) ∧
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ),
      ((A.det : ℤ) : ZMod 7) = (Matrix.of fun i j => ((A i j : ℤ) : ZMod 7)).det := by
  refine ⟨fun G _ => ⟨Group.Abelianization.surjective_of _, fun A _ k =>
      ⟨Group.Abelianization.lift k, fun _ => rfl, fun l hl => ?_⟩⟩, fun _ _ _ _ _ _ => rfl,
    ⟨Arche.Lessons.First.W3Natural.Groups.projections, fun _ _ => rfl⟩,
    fun R S _ _ f n _ _ A => f.map_det A, fun n A => (Int.castRingHom (ZMod 7)).map_det A⟩
  refine Group.Abelianization.hom_ext _ _ (MonoidHom.ext fun x => ?_)
  exact hl x

end Arche.Developments.RuleForEveryone.Claim3
