import Arche.Lessons.Astra.LogicQuantifiers1.Shared
namespace Arche.Lessons.Astra.LogicQuantifiers1.Counted
open Arche.Lessons.Astra.LogicQuantifiers1.Shared

universe u

/-- Step 1. The two membership bits distinguish the four regions. -/
def four (E : Type*) : (Set E × Set E) ≃ (E → Prop × Prop) where
  toFun p x := (x ∈ p.1, x ∈ p.2)
  invFun f := ({x | (f x).1}, {x | (f x).2})
  left_inv _ := rfl
  right_inv _ := rfl

/-- Step 2. With disjoint sets the choices are the first set,
the second set, or neither. -/
noncomputable def three (E : Type*) : Pair E ≃ (E → Option Bool) := by
  classical
  refine {
    toFun := fun p x => if x ∈ p.1.1 then some true else
      if x ∈ p.1.2 then some false else none
    invFun := fun f => ⟨({x | f x = some true}, {x | f x = some false}), ?_⟩
    left_inv := ?_
    right_inv := ?_
  }
  · exact Set.disjoint_left.mpr fun _ ht hf => by
      change f _ = some true at ht
      change f _ = some false at hf
      simp [ht] at hf
  · rintro ⟨⟨A,B⟩,h⟩
    apply Subtype.ext
    apply Prod.ext
    · ext x; by_cases a : x ∈ A <;> simp [a]
    · ext x
      by_cases a : x ∈ A
      · have hb : x ∉ B := fun b => Set.disjoint_left.mp h a b
        simp [a,hb]
      simp [a]
  · intro f
    funext x
    simp only [Set.mem_ofPred_eq]
    have choices : ∀ z : Option Bool, z = none ∨ z = some false ∨ z = some true := by decide
    rcases choices (f x) with h | h | h <;> simp [h]

lemma truth : Nat.card Prop = 2 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_prop]

lemma pairs (E : Type*) [Finite E] : Nat.card (Set E × Set E) = 4 ^ Nat.card E := by
  rw [Nat.card_congr (four E),Nat.card_fun,Nat.card_prod,truth]

lemma disjoint_pairs (E : Type*) [Finite E] : Nat.card (Pair E) = 3 ^ Nat.card E := by
  have h : Nat.card (Option Bool) = 3 := by simp [Nat.card_eq_fintype_card]
  rw [Nat.card_congr (three E),Nat.card_fun,h]

/-- Step 3. Choose a truth value independently at each input. -/
lemma answers (K : Type*) [Finite K] : Nat.card (K → Prop) = 2 ^ Nat.card K := by
  rw [Nat.card_fun,truth]

lemma relations (E : Type*) [Finite E] :
    Nat.card (Set E → Set E → Prop) = 2 ^ (4 ^ Nat.card E) := by
  rw [← Nat.card_congr (Equiv.curry (Set E) (Set E) Prop),answers,pairs]



/-- Step 4. The regions correspondence gives exactly one map on
disjoint pairs for each conservative relation, and conversely. -/
lemma conservative_relations (E : Type u) [Finite E] :
    Nat.card {Q : Set E → Set E → Prop // Conservative Q} = 2 ^ (3 ^ Nat.card E) := by
  rw [Nat.card_congr (equiv E),answers,disjoint_pairs]

theorem counted (E : Type u) [Finite E] :
    (Nat.card (Set E × Set E) = 4 ^ Nat.card E ∧
      Nat.card (Set E → Set E → Prop) = 2 ^ (4 ^ Nat.card E)) ∧
    (Nat.card (Pair E) = 3 ^ Nat.card E ∧
      Nat.card {Q : Set E → Set E → Prop // Conservative Q} = 2 ^ (3 ^ Nat.card E)) ∧
    (Nat.card E = 1 → Nat.card (Set E → Set E → Prop) = 16 ∧
      Nat.card {Q : Set E → Set E → Prop // Conservative Q} = 8) ∧
    (Nat.card E = 2 → Nat.card (Set E → Set E → Prop) = 65536 ∧
      Nat.card {Q : Set E → Set E → Prop // Conservative Q} = 512) := by
  have h := conservative_relations E
  refine ⟨⟨pairs E,relations E⟩,⟨disjoint_pairs E,h⟩,?_,?_⟩ <;>
    intro he <;> rw [relations,h,he] <;> norm_num


end Arche.Lessons.Astra.LogicQuantifiers1.Counted
