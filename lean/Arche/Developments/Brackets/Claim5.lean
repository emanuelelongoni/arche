import Arche.Lessons.Category.FiniteProducts

set_option autoImplicit false

namespace Arche.Developments.Brackets.Claim5

/-!
Certificate for the claim `m5` of `dev.cat.families.regroup.brackets`, stated in the answer to "A
multiplication without elements". Maps of sets are the arrows of the category `Type u`. In Lean `f ≫ g` is
first `f`, then `g`. The product of two sets is the set of pairs with its two projections, by `setBinary`.
`pairing _ a b` is `⟨a, b⟩`, and `times _ _ f g` is `f × g`.
-/

open CategoryTheory
open Arche.Lessons.Category.ProductArrows (pairing times setBinary setPairing setTimes)

universe u

/-- The exchange `⟨q, p⟩` of the two entries of a pair. -/
noncomputable def exchange (G : Type u) : (G × G : Type u) ⟶ (G × G : Type u) :=
  pairing (setBinary G G) (↾Prod.snd) (↾Prod.fst)

/-- The translation of the brackets, `((x, y), z) ↦ (x, (y, z))`. -/
def translation (G : Type u) : ((G × G) × G : Type u) ⟶ (G × (G × G) : Type u) :=
  ↾fun a => (a.1.1, (a.1.2, a.2))

theorem equal_iff {X Y : Type u} (f g : X ⟶ Y) : f = g ↔ ∀ x, f x = g x :=
  ⟨fun h x => types_congr_hom h x, fun h => ConcreteCategory.hom_ext _ _ h⟩

/-- Claim `m5`. `m` is a map from `G × G` to `G`, `One` is a set with one element and `e` a map from it to
`G`. (a) `m` is commutative exactly if `m ∘ ⟨q, p⟩ = m`. (b) It is associative exactly if
`m ∘ (m × 1) = m ∘ (1 × m) ∘ k`. (c) There is exactly one map `t : G → One`, and the element `e` is neutral
from the left exactly if `m ∘ ⟨e ∘ t, 1⟩ = 1`, from the right exactly if `m ∘ ⟨1, e ∘ t⟩ = 1`, and so on
both sides exactly if both equations hold. -/
theorem certificate (G : Type u) (m : (G × G : Type u) ⟶ G) (One : Type u) (o : One) (one : ∀ x, x = o)
    (e : One ⟶ G) :
    ((∀ x y : G, m (x, y) = m (y, x)) ↔ exchange G ≫ m = m) ∧
    ((∀ x y z : G, m (m (x, y), z) = m (x, m (y, z))) ↔
      times (setBinary (G × G) G) (setBinary G G) m (𝟙 G) ≫ m =
        translation G ≫ times (setBinary G (G × G)) (setBinary G G) (𝟙 G) m ≫ m) ∧
    ∃ t : G ⟶ One, (∀ t' : G ⟶ One, t' = t) ∧
      ((∀ x : G, m (e o, x) = x) ↔ pairing (setBinary G G) (t ≫ e) (𝟙 G) ≫ m = 𝟙 G) ∧
      ((∀ x : G, m (x, e o) = x) ↔ pairing (setBinary G G) (𝟙 G) (t ≫ e) ≫ m = 𝟙 G) ∧
      ((∀ x : G, m (e o, x) = x ∧ m (x, e o) = x) ↔
        pairing (setBinary G G) (t ≫ e) (𝟙 G) ≫ m = 𝟙 G ∧
        pairing (setBinary G G) (𝟙 G) (t ≫ e) ≫ m = 𝟙 G) := by
  have left : (∀ x : G, m (e o, x) = x) ↔
      pairing (setBinary G G) ((↾fun _ : G => o) ≫ e) (𝟙 G) ≫ m = 𝟙 G := by
    rw [equal_iff]
    refine forall_congr' fun x => ?_
    rw [types_comp_apply, setPairing]
    rfl
  have right : (∀ x : G, m (x, e o) = x) ↔
      pairing (setBinary G G) (𝟙 G) ((↾fun _ : G => o) ≫ e) ≫ m = 𝟙 G := by
    rw [equal_iff]
    refine forall_congr' fun x => ?_
    rw [types_comp_apply, setPairing]
    rfl
  refine ⟨?_, ?_, ↾fun _ => o, fun t => (equal_iff _ _).mpr fun x => one _, left, right,
    forall_and.trans (and_congr left right)⟩
  · have value (x y : G) : (exchange G ≫ m) (x, y) = m (y, x) := by
      rw [types_comp_apply, exchange, setPairing]
      rfl
    rw [equal_iff]
    exact ⟨fun h ⟨x, y⟩ => (value x y).trans (h y x), fun h x y => (h (x, y)).symm.trans (value x y)⟩
  · have value₁ (x y z : G) : (times (setBinary (G × G) G) (setBinary G G) m (𝟙 G) ≫ m) ((x, y), z) =
        m (m (x, y), z) := by
      rw [types_comp_apply, setTimes]
      rfl
    have value₂ (x y z : G) :
        (translation G ≫ times (setBinary G (G × G)) (setBinary G G) (𝟙 G) m ≫ m) ((x, y), z) =
          m (x, m (y, z)) := by
      change m (times (setBinary G (G × G)) (setBinary G G) (𝟙 G) m (x, (y, z))) = _
      rw [setTimes]
      rfl
    rw [equal_iff]
    exact ⟨fun h ⟨⟨x, y⟩, z⟩ => (value₁ x y z).trans ((h x y z).trans (value₂ x y z).symm),
      fun h x y z => (value₁ x y z).symm.trans ((h ((x, y), z)).trans (value₂ x y z))⟩

end Arche.Developments.Brackets.Claim5
