import Mathlib
import Arche.Lessons.Designs.Parameters

namespace Arche.Lessons.Designs.SumZero
open Finset Design Parameters

variable {V : Type} [AddCommGroup V] [DecidableEq V] [Fintype V]

abbrev Blocks (V : Type) [AddCommGroup V] [DecidableEq V] [Fintype V] (t : ℕ) :=
  {S : Finset V // S.card = t+1 ∧ ∑ x ∈ S, x = 0}

lemma extension (t : ℕ) (T : Finset V) (ht : T.card = t)
    (fresh : -(∑ x ∈ T, x) ∉ T) :
    #{B : Blocks V t | T ⊆ B.val} = 1 := by
  let z := -(∑ x ∈ T, x)
  let C : Blocks V t := ⟨insert z T, by simp [z, fresh, ht]⟩
  apply card_eq_one.mpr
  use C
  ext B
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro h
    obtain ⟨y,hy⟩ := card_eq_one.mp (show (B.val \ T).card = 1 by
      rw [card_sdiff_of_subset h, B.property.1, ht, Nat.add_sub_cancel_left])
    have e : B.val = insert y T := by
      rw [← sdiff_union_of_subset h, hy, singleton_union]
    have hn : y ∉ T := (mem_sdiff.mp (show y ∈ B.val \ T by simp [hy])).2
    have q := B.property.2
    rw [e, sum_insert hn] at q
    exact Subtype.ext (e.trans (by rw [eq_neg_of_add_eq_zero_left q]))
  · rintro rfl
    exact subset_insert _ _

abbrev W (p n : ℕ) := Fin n → ZMod p

/-- x.comb.designs.sum-zero.solution, unique third point. -/
theorem triples (n : ℕ) (T : Finset (W 3 n)) (ht : T.card = 2) :
    #{B : Blocks (W 3 n) 2 | T ⊆ B.val} = 1 := by
  apply extension _ _ ht
  obtain ⟨x,y,h,rfl⟩ := card_eq_two.mp ht
  simp only [sum_insert (show x ∉ ({y} : Finset _) by simpa), sum_singleton,
    mem_insert, mem_singleton]
  have aux : ∀ a b : ZMod 3, -(a+b) = a ∨ -(a+b) = b → a = b := by decide
  intro e
  apply h
  funext i
  apply aux
  exact e.imp (fun q => congrFun q i) (fun q => congrFun q i)

/-- x.comb.designs.sum-zero.solution, feature test and count. -/
theorem sets :
    (∀ a b c : ZMod 3, a+b+c = 0 ↔ (a=b ∧ b=c) ∨ (a≠b ∧ a≠c ∧ b≠c)) ∧
    Fintype.card (Blocks (W 3 4) 2) = 1080 := by
  refine ⟨by decide, ?_⟩
  have v : Fintype.card (W 3 4) = 81 := by simp [W, ZMod.card]
  let D : Family (W 3 4) (Blocks (W 3 4) 2) 2 3 1 :=
    ⟨Subtype.val, by decide, by decide, by omega, by decide, fun B => B.property.1, triples 4⟩
  have h := parameters D ∅ (by simp)
  simp only [through, empty_subset, filter_true, card_univ, card_empty, v] at h
  exact h.trans (by decide)

/-- A *set* of the card game: three cards such that in each feature all are equal or all are
different. -/
def IsSet (S : Finset (W 3 4)) :=
  S.card = 3 ∧ ∀ i, (∀ x ∈ S, ∀ y ∈ S, x i = y i) ∨ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → x i ≠ y i)

/-- x.comb.designs.sum-zero.solution. The sets of the game are the triples with the sum zero. -/
theorem isSet_iff (S : Finset (W 3 4)) : IsSet S ↔ S.card = 3 ∧ ∑ x ∈ S, x = 0 := by
  unfold IsSet
  refine and_congr_right fun h => ?_
  obtain ⟨x,y,z,a,b,c,rfl⟩ := card_eq_three.mp h
  rw [sum_insert (by simp [a,b]),sum_insert (by simp [c]),sum_singleton,funext_iff]
  refine forall_congr' fun i => ?_
  have e : (x + (y+z)) i = x i + y i + z i := by simp [add_assoc]
  rw [e,Pi.zero_apply,sets.1]
  simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
  simp only [ne_eq,not_true_eq_false,false_implies,true_and,and_true,a,b,c,Ne.symm a,Ne.symm b,
    Ne.symm c,not_false_eq_true,true_implies]
  grind

/-- x.comb.designs.sum-zero.solution. The number of the sets of the game. -/
theorem number : {S : Finset (W 3 4) | IsSet S}.ncard = 1080 := by
  rw [← sets.2,← Nat.card_eq_fintype_card,← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.subtypeEquivRight isSet_iff)

/-- x.comb.designs.sum-zero.solution, unique fourth point. -/
theorem quads (n : ℕ) (T : Finset (W 2 n)) (ht : T.card = 3) :
    #{B : Blocks (W 2 n) 3 | T ⊆ B.val} = 1 := by
  apply extension _ _ ht
  obtain ⟨x,y,z,h,g,k,rfl⟩ := card_eq_three.mp ht
  simp only [sum_insert (show x ∉ ({y,z} : Finset _) by simp [h,g]),
    sum_insert (show y ∉ ({z} : Finset _) by simp [k]), sum_singleton,
    mem_insert, mem_singleton]
  have aux : ∀ a b c : ZMod 2, (-(a+(b+c)) = a → b=c) ∧
    (-(a+(b+c)) = b → a=c) ∧ (-(a+(b+c)) = c → a=b) := by decide
  rintro (e|e|e)
  · exact k (funext fun i => (aux _ _ _).1 (congrFun e i))
  · exact g (funext fun i => (aux _ _ _).2.1 (congrFun e i))
  · exact h (funext fun i => (aux _ _ _).2.2 (congrFun e i))


/-- x.comb.designs.sum-zero.solution. For n ≥ 2 the triples with the sum 0 in F₃ⁿ are the blocks
of a Steiner triple system, there are 1080 sets, and for n ≥ 3 the quadruples with the sum 0 in
F₂ⁿ are the blocks of a Steiner system S(3,4,2ⁿ). -/
theorem certificate :
    (∀ n, 2 ≤ n → ∃ D : Family (W 3 n) (Blocks (W 3 n) 2) 2 3 1, D.block = Subtype.val) ∧
    {S : Finset (W 3 4) | IsSet S}.ncard = 1080 ∧
    (∀ n, 3 ≤ n → Fintype.card (W 2 n) = 2^n ∧
      ∃ D : Family (W 2 n) (Blocks (W 2 n) 3) 3 4 1, D.block = Subtype.val) := by
  refine ⟨fun n h => ?_,number,fun n h => ⟨by simp [W,ZMod.card],?_⟩⟩
  · have big := Nat.pow_le_pow_right (by decide : 0 < 3) h
    have v3 : Fintype.card (W 3 n) = 3^n := by simp [W,ZMod.card]
    exact ⟨⟨Subtype.val,by decide,by decide,by omega,by decide,
      fun B => B.property.1,triples n⟩,rfl⟩
  · have big := Nat.pow_le_pow_right (by decide : 0 < 2) h
    have v2 : Fintype.card (W 2 n) = 2^n := by simp [W,ZMod.card]
    exact ⟨⟨Subtype.val,by decide,by decide,by omega,by decide,
      fun B => B.property.1,quads n⟩,rfl⟩

end Arche.Lessons.Designs.SumZero
