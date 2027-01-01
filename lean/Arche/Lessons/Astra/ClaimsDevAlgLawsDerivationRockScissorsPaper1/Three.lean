import Arche.Lessons.First.W2Laws.Follows

namespace Arche.Lessons.Astra.ClaimsDevAlgLawsDerivationRockScissorsPaper1.Three

open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Laws.Derivation
open Arche.Lessons.First.W2Laws.Follows.Exercise

def prod (a b : ZMod 3) : ZMod 3 := 2*a + 2*b

def table : Alg sig where
  carrier := ZMod 3
  op _ a := prod (a (0 : Fin 2)) (a (1 : Fin 2))

def laws : Set (Tm × Tm) := {(mul x y, mul y x), (mul x x, x), (mul (mul x y) y, x)}

theorem certificate :
    (∀ a b, prod a b = prod b a) ∧ (∀ a, prod a a = a) ∧
    (∀ a b, prod (prod a b) b = a) ∧
    (¬ ∀ a b c, prod (prod a b) c = prod a (prod b c)) ∧
    ¬ Derives laws (mul (mul x y) z) (mul x (mul y z)) := by
  have comm : ∀ a b, prod a b = prod b a := by decide
  have idem : ∀ a, prod a a = a := by decide
  have cancel : ∀ a b, prod (prod a b) b = a := by decide
  have bad : prod (prod 0 0) 1 ≠ prod 0 (prod 0 1) := by decide
  have model : Model laws table := by
    rintro p q (h | h | h) a <;> cases h
    · exact comm (a 0) (a 1)
    · exact idem (a 0)
    · exact cancel (a 0) (a 1)
  exact ⟨comm, idem, cancel, fun h => bad (h 0 0 1),
    fun h => bad (sound h model ![(0 : ZMod 3), (0 : ZMod 3), (1 : ZMod 3)])⟩

end Arche.Lessons.Astra.ClaimsDevAlgLawsDerivationRockScissorsPaper1.Three
