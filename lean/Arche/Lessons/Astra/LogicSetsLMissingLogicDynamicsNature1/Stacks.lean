import Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Shared

/-! Finite lists realize the environment equations. Out-of-range
projections return the fixed default a, which does not affect a formula
when its variables have been supplied. -/
set_option autoImplicit false
namespace Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Stacks
noncomputable section
open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory
open Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Shared
universe u

variable {A : ZFSet.{u}}

def stack : List ↥A → ZFSet.{u}
  | [] => ∅
  | x :: l => pair x.val (stack l)

lemma nonzero (x y : ZFSet.{u}) : pair x y ≠ ∅ :=
  fun h => notMem_empty {x} (h ▸ (show ({x} : ZFSet) ∈ pair x y by simp [pair]))

lemma stack_inj : Function.Injective (stack (A := A)) := by
  intro l m
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => exact fun _ => rfl
    | cons x m => exact fun h => (nonzero _ _ h.symm).elim
  | cons x l ih =>
    cases m with
    | nil => exact fun h => (nonzero _ _ h).elim
    | cons y m =>
      intro e
      obtain ⟨p,q⟩ := pair_inj.mp e
      rw [show x = y from Subtype.ext p, ih q]

def graph (f : List ↥A → A) :=
  ZFSet.range (fun l => pair (stack l) (f l).val)

lemma lookup (f : List ↥A → A) (l : List ↥A) (y : ZFSet.{u}) :
    pair (stack l) y ∈ graph f ↔ y = (f l).val := by
  rw [graph,mem_range]
  constructor
  · rintro ⟨m,e⟩
    obtain ⟨h,k⟩ := pair_inj.mp e
    rwa [← stack_inj h,eq_comm]
  · exact fun h => ⟨l, by rw [h]⟩

def projection (a : A) (i : A ⊕ ℕ) : List ↥A → A :=
  match i with
  | .inl x => fun _ => x
  | .inr n => fun l => l.getD n a

def next : A ⊕ ℕ → A ⊕ ℕ
  | .inl x => .inl x
  | .inr n => .inr (n+1)

def envs (A : ZFSet.{u}) := ZFSet.range (stack (A := A))

def vars (a : A) := ZFSet.range (fun i => graph (projection a i))

lemma push (a : A) (i : A ⊕ ℕ) :
    Shift A (envs A) (graph (projection a i)) (graph (projection a (next i))) := by
  intro e he x hx y _
  obtain ⟨l,rfl⟩ := mem_range.mp he
  let z : A := ⟨x,hx⟩
  change pair (stack (z::l)) y ∈ _ ↔ _
  rw [lookup, lookup]
  cases i <;> simp [projection,next]

lemma head (a : A) : Head A (envs A) (graph (projection a (.inr 0))) := by
  intro e he x hx
  obtain ⟨l,rfl⟩ := mem_range.mp he
  let z : A := ⟨x,hx⟩
  change pair (stack (z::l)) x ∈ _
  rw [lookup]
  rfl

lemma var_mem (a : A) (i : A ⊕ ℕ) : graph (projection a i) ∈ vars a :=
  mem_range.mpr ⟨i,rfl⟩

theorem selectors (a : A) : Selectors A (envs A) (vars a) := by
  refine ⟨⟨_,mem_range_self (f := stack (A := A)) [],rfl⟩,?_,?_,⟨_,var_mem a (.inr 0),head a⟩,?_,?_,?_⟩
  · intro e he x hx
    obtain ⟨l,rfl⟩ := mem_range.mp he
    exact mem_range_self (f := stack (A := A)) (⟨x,hx⟩::l)
  · intro f hf e he
    obtain ⟨i,rfl⟩ := mem_range.mp hf
    obtain ⟨l,rfl⟩ := mem_range.mp he
    exact ⟨_,(projection a i l).property,fun y _ => lookup _ _ _⟩
  · intro x hx
    let i : A ⊕ ℕ := .inl ⟨x,hx⟩
    refine ⟨_,var_mem a i,fun e he => ?_⟩
    obtain ⟨l,rfl⟩ := mem_range.mp he
    exact (lookup (projection a i) l x).mpr rfl
  · intro f hf
    obtain ⟨i,rfl⟩ := mem_range.mp hf
    exact ⟨_,var_mem a (next i),push a i⟩
  · intro f hf
    obtain ⟨i,rfl⟩ := mem_range.mp hf
    rcases i with x|(_|n)
    · exact .inr ⟨_,var_mem a (.inl x),push a (.inl x)⟩
    · exact .inl (head a)
    · exact .inr ⟨_,var_mem a (.inr n),push a (.inr n)⟩

end
end Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Stacks

