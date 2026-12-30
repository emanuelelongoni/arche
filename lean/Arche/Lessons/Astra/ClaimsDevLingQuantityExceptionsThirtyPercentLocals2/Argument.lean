import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevLingQuantityExceptionsThirtyPercentLocals2.Argument
-- The three grammatical observations can be tested with the meanings held
-- unknown. For the second argument the proposed premise is the universal.
structure Grammar (W : Type) where
  det : W → Prop
  withNamesAndVerbs : W → Prop
  phraseWithNoun : W → Prop
  beforeDeterminer : W → Prop

variable {W : Type}
def Claim (g : Grammar W) (conservative : W → Prop) :=
  ∀ w, g.det w → conservative w

def grounds (g : Grammar W) (w : W) (c : W → Prop) : Fin 4 → Prop :=
  ![g.withNamesAndVerbs w ∧ ∀ v, v ≠ w → g.det v → ¬ g.withNamesAndVerbs v,
    Claim g c,
    ¬ g.phraseWithNoun w,
    g.beforeDeterminer w ∧ ∀ v, g.det v → ¬ g.beforeDeterminer v]

theorem certificate :
    (∀ (g : Grammar W) (w : W) (c : W → Prop), grounds g w c 1 ↔ Claim g c) ∧
    (∀ (g : Grammar W) (c : W → Prop),
      Claim g c ↔ ∀ w, ¬ c w → ¬ g.det w) ∧
    (∀ i : Fin 4, (∀ (g : Grammar Bool) (w : Bool) (c d : Bool → Prop),
      ¬ c w → ¬ d w → (grounds g w c i ↔ grounds g w d i)) ↔ i ≠ 1) ∧
    (∀ (g : Grammar W) (w : W) (c d : W → Prop) (i : Fin 4), i ≠ 1 →
      (grounds g w c i ↔ grounds g w d i)) := by
  have independent {U : Type} (g : Grammar U) (w : U) (c d : U → Prop) (i : Fin 4)
      (h : i ≠ 1) : grounds g w c i ↔ grounds g w d i := by
    fin_cases i <;> first | exact Iff.rfl | exact (h rfl).elim
  refine ⟨fun _ _ _ => Iff.rfl,?_,?_,independent⟩
  · intro g c
    unfold Claim
    exact forall_congr' fun w => not_imp_not.symm
  · intro i
    refine ⟨?_,fun h g w c d _ _ => independent g w c d i h⟩
    rintro h rfl
    let g : Grammar Bool := ⟨fun b => b = true,fun b => b = false,
      fun b => b = true,fun b => b = false⟩
    have e := h g false (fun b => b = true) (fun _ => False) (by decide) id
    exact e.mp (fun _ hx => hx) true rfl
end Arche.Lessons.Astra.ClaimsDevLingQuantityExceptionsThirtyPercentLocals2.Argument
