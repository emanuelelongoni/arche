import Arche.Lessons.Astra.FreeVonDyck1.QuaternionMatrices

noncomputable section
namespace Arche.Lessons.Astra.FreeVonDyck1.QuaternionAction

open Arche.Lessons.GroupProofs
open FreePresentations2.Shared FreePresentations1.Shared FreePresentations1.Dicyclic
open Equiv

abbrev P := Fin (2*2) × Fin 2

def α : Perm P where
  toFun p := (p.1+1,p.2)
  invFun p := (p.1-1,p.2)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

def β : Perm P where
  toFun p := if p.2 = 0 then (-p.1,1) else (2-p.1,0)
  invFun p := if p.2 = 0 then (2-p.1,1) else (-p.1,0)
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

def pair : Fin 2 → Perm P := ![α,β]

lemma rel : ∀ r ∈ dic 2, val pair r = 1 := by
  rw [relators_dic]
  change α^(2*2:ℕ) = 1 ∧ β^2 = α^2 ∧ β*α*β⁻¹ = α⁻¹
  refine ⟨Perm.ext (by decide),Perm.ext (by decide),Perm.ext (by decide)⟩

def act : Pres (dic 2) →* Perm P := dyck pair rel

theorem reached (p : P) : act (form 2 p) (0,0) = p := by
  rw [form,act,map_mul,map_pow,map_pow,dyck_gen,dyck_gen]
  exact (show ∀ x : P, (α ^ x.1.val * β ^ x.2.val) (0,0) = x by decide) p

/-- Neither the matrix relations nor an order computation in a model
enters this proof of the order and uniqueness. -/
theorem order : OrderAndForms 2 := by
  apply of_injective (by decide)
  intro x y he
  exact (reached x).symm.trans ((congrArg (fun g => act g (0,0)) he).trans (reached y))

lemma faithful : Function.Injective act := by
  intro g h he
  obtain ⟨x,rfl⟩ := form_surjective (n:=2) (by decide) g
  obtain ⟨y,rfl⟩ := form_surjective (n:=2) (by decide) h
  have eq : x = y := by rw [← reached x,he,reached]
  exact congrArg _ eq

lemma generated : act.range = Subgroup.closure {α,β} := by
  apply le_antisymm
  · rintro _ ⟨g,rfl⟩
    obtain ⟨p,rfl⟩ := form_surjective (n:=2) (by decide) g
    simp only [act,form,map_mul,map_pow,dyck_gen]
    exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp [pair])) _)
      (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp [pair])) _)
  · apply Subgroup.closure_le.mpr
    rintro g (rfl|h)
    · exact ⟨gen _ 0,dyck_gen pair rel 0⟩
    · exact ⟨gen _ 1,(dyck_gen pair rel 1).trans h.symm⟩

end Arche.Lessons.Astra.FreeVonDyck1.QuaternionAction
