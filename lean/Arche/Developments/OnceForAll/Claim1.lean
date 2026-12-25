import Arche.Lessons.First.W2Structures.Clock

set_option autoImplicit false

namespace Arche.Developments.OnceForAll.Claim1
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.First.W2Structures.OneClass
open Arche.Lessons.First.W2Structures.IrreducibleGroups Arche.Lessons.First.W2Structures.Clock

/-!
Certificate for the claim `m1` of `dev.alg.structures.first.once-for-all`, stated in the opening.
`abAlg (ZMod 12)` is the group of the hours with the keys `0`, change of sign and `+`. `latAlg L` is
the lattice `L` with the keys "the smaller" and "the larger". `Fin 21` is the chain of the numbers
`0, ..., 20`, and `Fin 3` is the chain `0 < 1 < 2`.
-/

/-- The grade: 0 up to 9 points, 1 from 10 to 14 points, 2 from 15 points on. -/
def grade (x : Fin 21) : Fin 3 := if x ≤ 9 then 0 else if x ≤ 14 then 1 else 2

/-- More points never give a lower grade. -/
theorem grade_mono : Monotone grade := by unfold Monotone grade; decide

/-- The claim `m1`. -/
theorem certificate :
    -- the clock: `x ↦ 3 x` is a homomorphism, its values are 0, 3, 6, 9, each at three hours
    ((∃ f : Hom (abAlg (ZMod 12)) (abAlg (ZMod 12)), ∀ x : ZMod 12, f x = (3 * x : ZMod 12)) ∧
      (∀ x y : ZMod 12, 3 * (x + y) = 3 * x + 3 * y) ∧
      Set.range (fun x : ZMod 12 => 3 * x) = {0, 3, 6, 9} ∧
      ∀ y ∈ ({0, 3, 6, 9} : Finset (ZMod 12)),
        (Finset.univ.filter fun x : ZMod 12 => 3 * x = y).card = 3) ∧
    -- the exam: the grade is a homomorphism for "the smaller" and "the larger"
    ∃ g : Hom (latAlg (Fin 21)) (latAlg (Fin 3)),
      (∀ x : Fin 21, (x ≤ 9 → g x = (0 : Fin 3)) ∧ (10 ≤ x ∧ x ≤ 14 → g x = (1 : Fin 3)) ∧
        (15 ≤ x → g x = (2 : Fin 3))) ∧
      (∀ x y : Fin 21, g (min x y : Fin 21) = min (show Fin 3 from g x) (g y) ∧
        g (max x y : Fin 21) = max (show Fin 3 from g x) (g y)) ∧
      -- it reaches all three grades
      Function.Surjective g ∧
      -- the classes of its kernel are `0, ..., 9`, `10, ..., 14` and `15, ..., 20`
      (∀ S : Set (Fin 21), (∃ x : Fin 21, S = {y : Fin 21 | (ker g).rel x y}) ↔
        S = Set.Iic 9 ∨ S = Set.Icc 10 14 ∨ S = Set.Ici 15) ∧
      -- and they have 10, 5 and 6 elements
      (Set.Iic (9 : Fin 21)).ncard = 10 ∧ (Set.Icc (10 : Fin 21) 14).ncard = 5 ∧
        (Set.Ici (15 : Fin 21)).ncard = 6 := by
  have c0 : ∀ x : Fin 21, x ≤ 9 → ∀ y, grade x = grade y ↔ y ≤ 9 := by unfold grade; decide
  have c1 : ∀ x : Fin 21, 10 ≤ x ∧ x ≤ 14 → ∀ y, grade x = grade y ↔ 10 ≤ y ∧ y ≤ 14 := by
    unfold grade; decide
  have c2 : ∀ x : Fin 21, 15 ≤ x → ∀ y, grade x = grade y ↔ 15 ≤ y := by unfold grade; decide
  have cases : ∀ x : Fin 21, x ≤ 9 ∨ (10 ≤ x ∧ x ≤ 14) ∨ 15 ≤ x := by decide
  refine ⟨⟨⟨triple, fun _ => rfl⟩, mul_add 3, ?_, by decide⟩,
    monoHom grade grade_mono, ?_, fun x y => ⟨grade_mono.map_min, grade_mono.map_max⟩, ?_,
    fun S => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · ext y
    change (∃ x : ZMod 12, 3 * x = y) ↔ y = 0 ∨ y = 3 ∨ y = 6 ∨ y = 9
    revert y; decide
  · change ∀ x : Fin 21, (x ≤ 9 → grade x = 0) ∧ (10 ≤ x ∧ x ≤ 14 → grade x = 1) ∧
      (15 ≤ x → grade x = 2)
    unfold grade; decide
  · change ∀ y : Fin 3, ∃ x, grade x = y
    unfold grade; decide
  · rintro ⟨x, rfl⟩
    rcases cases x with h | h | h
    · exact Or.inl (Set.ext (c0 x h))
    · exact Or.inr (Or.inl (Set.ext (c1 x h)))
    · exact Or.inr (Or.inr (Set.ext (c2 x h)))
  · rintro (rfl | rfl | rfl)
    · exact ⟨(0 : Fin 21), (Set.ext (c0 0 (by decide))).symm⟩
    · exact ⟨(10 : Fin 21), (Set.ext (c1 10 (by decide))).symm⟩
    · exact ⟨(15 : Fin 21), (Set.ext (c2 15 (by decide))).symm⟩
  · rw [← Finset.coe_Iic, Set.ncard_coe_finset]; decide
  · rw [← Finset.coe_Icc, Set.ncard_coe_finset]; decide
  · rw [← Finset.coe_Ici, Set.ncard_coe_finset]; decide

end Arche.Developments.OnceForAll.Claim1
