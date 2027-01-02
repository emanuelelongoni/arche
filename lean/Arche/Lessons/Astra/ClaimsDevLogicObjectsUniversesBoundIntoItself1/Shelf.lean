import Mathlib.SetTheory.ZFC.Basic

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevLogicObjectsUniversesBoundIntoItself1.Shelf

universe u

def shelf : List ZFSet.{u} → ZFSet.{u}
  | [] => ∅
  | b :: bs => insert b (shelf bs)

theorem contents (x : ZFSet.{u}) (bs : List ZFSet.{u}) : x ∈ shelf bs ↔ x ∈ bs := by
  induction bs with
  | nil => simp [shelf]
  | cons b bs ih => exact ZFSet.mem_insert_iff.trans ((or_congr_right ih).trans List.mem_cons.symm)

example : ∅ ∈ shelf [(∅ : ZFSet.{u})] := ZFSet.mem_insert _ _

theorem earlier {A : Type u} (member : A → A → Prop) (built : WellFounded member) :
    ∀ x, ¬ member x x := by
  intro x
  induction x using built.induction with
  | h x ih => exact fun hx => ih x hx hx

theorem certificate :
    (∀ bs : List ZFSet.{u}, (∀ x, x ∈ shelf bs ↔ x ∈ bs) ∧
      ∀ B : ZFSet.{u}, (∀ x, x ∈ B ↔ x ∈ bs) → ∀ b ∈ bs, B ≠ b) ∧
    (∀ (A : Type u) (member : A → A → Prop), WellFounded member → ∀ x, ¬ member x x) := by
  refine ⟨?_, fun _ => earlier⟩
  intro bs
  refine ⟨fun x => contents x bs, ?_⟩
  intro B h b hb eq
  subst B
  exact earlier (fun x y : ZFSet => x ∈ y) ZFSet.mem_wf b ((h b).mpr hb)

end Arche.Lessons.Astra.ClaimsDevLogicObjectsUniversesBoundIntoItself1.Shelf
