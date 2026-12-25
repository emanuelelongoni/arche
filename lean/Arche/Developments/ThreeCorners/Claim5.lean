import Arche.Developments.ThreeCorners.Claim2
import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation

set_option autoImplicit false

namespace Arche.Developments.ThreeCorners.Claim5
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.First.W2Structures.Products
open Arche.Lessons.First.W2Structures.OneClass

/-!
Certificate for the claim `m5` of `dev.alg.structures.two-factors.three-corners`, stated in "Too good
to be true" and in the text after it. `Fin 3` is the chain `0 < 1 < 2`, and `latAlg (Fin 3)` is this
chain with the keys "the smaller" and "the larger".
-/

/-- The claim `m5`. -/
theorem certificate :
    -- the keys are "the smaller" and "the larger"
    (∀ x : Fin 2 → Fin 3, (latAlg (Fin 3)).op .meet x = min (x 0) (x 1) ∧
      (latAlg (Fin 3)).op .join x = max (x 0) (x 1)) ∧
    ∃ α β : Cong (latAlg (Fin 3)),
      -- `α` has the classes `{0, 1}` and `{2}`, and `β` has the classes `{0}` and `{1, 2}`
      (∀ S : Set (Fin 3), (∃ x : Fin 3, S = {y : Fin 3 | α.rel x y}) ↔ S = {0, 1} ∨ S = {2}) ∧
      (∀ S : Set (Fin 3), (∃ x : Fin 3, S = {y : Fin 3 | β.rel x y}) ↔ S = {0} ∨ S = {1, 2}) ∧
      -- only equal elements are related by both
      (∀ x y : Fin 3, α.rel x y ∧ β.rel x y ↔ x = y) ∧
      -- from any element one can reach any other by steps of `α` and `β`
      (∀ x y : Fin 3, Relation.ReflTransGen (fun a b => α.rel a b ∨ β.rel a b) x y) ∧
      -- the table has four places, three of them are taken,
      Nat.card (α.quotient × β.quotient) = 4 ∧ (Set.range (classes α β)).ncard = 3 ∧
      -- and the place in the row of 2 and the column of 0 is the empty one
      (∀ z : α.quotient × β.quotient,
        (¬ ∃ b, (α.proj b, β.proj b) = z) ↔ z = (α.proj (2 : Fin 3), β.proj (0 : Fin 3))) ∧
      -- so the elements do not fill the table
      ¬ Function.Bijective (classes α β) ∧
      -- there is a way `0 α b β 2`, and none `2 α b β 0`; in the row of 2 the element 2 is alone
      (∃ b : Fin 3, α.rel (0 : Fin 3) b ∧ β.rel b (2 : Fin 3)) ∧
      (¬ ∃ b : Fin 3, α.rel (2 : Fin 3) b ∧ β.rel b (0 : Fin 3)) ∧
      ∀ b : Fin 3, α.rel (2 : Fin 3) b → b = 2 := by
  obtain ⟨hl, hu, meet, -, -, four, out, noiso, -, noway⟩ := false_join_suffices
  have inj : Function.Injective (classes lower upper) := (classes_injective _ _).2 meet
  refine ⟨fun x => ⟨rfl, rfl⟩, lower, upper, fun S => ?_, fun S => ?_, meet, ?_, four, ?_, ?_,
    fun h => noiso ((isIso_iff _).2 h), ⟨(1 : Fin 3), (hl 0 1).2 (by decide), (hu 1 2).2 (by decide)⟩,
    noway, fun b h => ((hl 2 b).1 h).1 rfl⟩
  · simp only [hl]
    constructor
    · rintro ⟨x, rfl⟩
      fin_cases x
      · exact Or.inl (Set.ext (by decide))
      · exact Or.inl (Set.ext (by decide))
      · exact Or.inr (Set.ext (by decide))
    · rintro (rfl | rfl)
      · exact ⟨0, Set.ext (by decide)⟩
      · exact ⟨2, Set.ext (by decide)⟩
  · simp only [hu]
    constructor
    · rintro ⟨x, rfl⟩
      fin_cases x
      · exact Or.inl (Set.ext (by decide))
      · exact Or.inr (Set.ext (by decide))
      · exact Or.inr (Set.ext (by decide))
    · rintro (rfl | rfl)
      · exact ⟨0, Set.ext (by decide)⟩
      · exact ⟨1, Set.ext (by decide)⟩
  · -- every element is related to 1 by `α` or by `β`
    have near (x : Fin 3) : lower.rel x (1 : Fin 3) ∨ upper.rel x (1 : Fin 3) := by
      rw [hl, hu]
      revert x; decide
    intro x y
    exact .tail (.single (near x)) ((near y).imp lower.equiv.symm upper.equiv.symm)
  · rw [← Set.image_univ, Set.ncard_image_of_injective _ inj, Set.ncard_univ]
    exact Nat.card_fin 3
  · rintro ⟨p, q⟩
    constructor
    · intro h
      obtain ⟨a, rfl⟩ := lower.proj_surjective p
      obtain ⟨c, rfl⟩ := upper.proj_surjective q
      -- if there is no way from `a` to `c`, then `a = 2` and `c = 0`
      have h' : ¬ ∃ b : Fin 3, (a = (2 : Fin 3) ↔ b = 2) ∧ (b = 0 ↔ c = (0 : Fin 3)) :=
        fun ⟨b, hb⟩ => h ⟨b, (classes_hits lower upper a b c).2 ⟨(hl a b).2 hb.1, (hu b c).2 hb.2⟩⟩
      obtain ⟨rfl, rfl⟩ := (by decide : ∀ a c : Fin 3,
        (¬ ∃ b : Fin 3, (a = 2 ↔ b = 2) ∧ (b = 0 ↔ c = 0)) → a = 2 ∧ c = 0) a c h'
      rfl
    · rintro e ⟨b, hb⟩
      exact out b (hb.trans e)

end Arche.Developments.ThreeCorners.Claim5
