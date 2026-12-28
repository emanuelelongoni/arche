import Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Language

/-! Bounded descriptions of ordinals, ordered pairs and graph lookups. -/
set_option autoImplicit false
namespace Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Pairs
noncomputable section
open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory
open Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Shared
universe u

open Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Language
variable {α : Type}

lemma trans (i : α) : Expr.{u} (fun v => (v i).IsTransitive) := by
  change Expr (fun v : α → ZFSet.{u} => ∀ y ∈ v i, ∀ x ∈ y, x ∈ v i)
  express

lemma ordinal (i : α) : Expr.{u} (fun v => (v i).IsOrdinal) := by
  simp only [isOrdinal_iff_forall_mem_isTransitive]
  express [trans _]

/-- Express unordered pairs without needing the structure to be closed under them. -/
lemma unordered (a b c : α) : Expr.{u} (fun v => v c = ({v a,v b} : ZFSet)) := by
  refine Language.congr (p := fun v => v a ∈ v c ∧ v b ∈ v c ∧
    ∀ x ∈ v c, x = v a ∨ x = v b) ?_ (fun v => ?_)
  · express
  · constructor
    · rintro ⟨h,k,l⟩
      exact ZFSet.ext fun x => ⟨fun m => mem_pair.mpr (l x m), fun m => by
        rcases mem_pair.mp m with e|e
        · exact e.symm ▸ h
        · exact e.symm ▸ k⟩
    · intro h
      rw [h]
      exact ⟨by simp, by simp, fun _ k => mem_pair.mp k⟩

lemma ordered (a b c : α) : Expr.{u} (fun v => v c = pair (v a) (v b)) := by
  refine Language.congr (p := fun v => ∃ x ∈ v c, x = ({v a,v a} : ZFSet) ∧
    ∃ y ∈ v c, y = ({v a,v b} : ZFSet) ∧ v c = ({x,y} : ZFSet)) ?_ (fun v => ?_)
  · express [unordered _ _ _]
  · simp [pair]
    exact ⟨fun h => h.2.2, fun h => by rw [h]; simp⟩

lemma entry (a b c : α) : Expr.{u} (fun v => pair (v a) (v b) ∈ v c) := by
  refine Language.congr (p := fun v => ∃ x ∈ v c, x = pair (v a) (v b)) ?_ (fun v => ?_)
  · express [ordered _ _ _]
  · simp

lemma nested (a b c d : α) : Expr.{u} (fun v => pair (pair (v a) (v b)) (v c) ∈ v d) := by
  refine Language.congr (p := fun v => ∃ w ∈ v d, ∃ t ∈ w, ∃ x ∈ t,
    x = pair (v a) (v b) ∧ pair x (v c) ∈ v d) ?_ (fun v => ?_)
  · express [ordered _ _ _, entry _ _ _]
  · constructor
    · rintro ⟨_,_,_,_,_,_,rfl,h⟩
      exact h
    · intro h
      let x := pair (v a) (v b)
      exact ⟨_,h,{x},by simp [pair,x],x,by simp,rfl,h⟩

end
end Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Pairs

