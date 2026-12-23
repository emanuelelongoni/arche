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


-- The catalogue excludes a block equal to the whole point set.
lemma ranges (n : ℕ) :
    (Nonempty (Family (W 3 n) (Blocks (W 3 n) 2) 2 3 1) ↔ 2 ≤ n) ∧
    (Nonempty (Family (W 2 n) (Blocks (W 2 n) 3) 3 4 1) ↔ 3 ≤ n) := by
  have v3 : Fintype.card (W 3 n) = 3^n := by simp [W,ZMod.card]
  have v2 : Fintype.card (W 2 n) = 2^n := by simp [W,ZMod.card]
  constructor
  · constructor
    · rintro ⟨D⟩
      have h := D.upper
      rw [v3] at h
      by_contra! e
      interval_cases n <;> norm_num at h
    · intro h
      have big := Nat.pow_le_pow_right (by decide : 0 < 3) h
      exact ⟨⟨Subtype.val,by decide,by decide,by omega,by decide,
        fun B => B.property.1,triples n⟩⟩
  · constructor
    · rintro ⟨D⟩
      have h := D.upper
      rw [v2] at h
      by_contra! e
      interval_cases n <;> norm_num at h
    · intro h
      have big := Nat.pow_le_pow_right (by decide : 0 < 2) h
      exact ⟨⟨Subtype.val,by decide,by decide,by omega,by decide,
        fun B => B.property.1,quads n⟩⟩

/-- x.comb.designs.sum-zero.solution. Both extension laws and the SET count. -/
theorem certificate :
    (∀ n, (Nonempty (Family (W 3 n) (Blocks (W 3 n) 2) 2 3 1) ↔ 2 ≤ n) ∧
      (Nonempty (Family (W 2 n) (Blocks (W 2 n) 3) 3 4 1) ↔ 3 ≤ n)) ∧
    (∀ n (T : Finset (W 3 n)), T.card = 2 →
      #{B : Blocks (W 3 n) 2 | T ⊆ B.val} = 1) ∧
    ((∀ a b c : ZMod 3, a+b+c = 0 ↔ (a=b ∧ b=c) ∨ (a≠b ∧ a≠c ∧ b≠c)) ∧
      Fintype.card (Blocks (W 3 4) 2) = 1080) ∧
    (∀ n (T : Finset (W 2 n)), T.card = 3 →
      #{B : Blocks (W 2 n) 3 | T ⊆ B.val} = 1) :=
  ⟨ranges,triples,sets,quads⟩

end Arche.Lessons.Designs.SumZero
