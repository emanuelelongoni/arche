import Mathlib
namespace Arche.Lessons.Loops.ThreeColours
open Finset
abbrev C3 := Fin 3
def door (a b : C3) : ZMod 2 := if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then 1 else 0
def room (a b c : C3) : ℕ := if a ≠ b ∧ b ≠ c ∧ a ≠ c then 1 else 0
lemma incidence : ∀ a b c, (room a b c : ZMod 2) = door a b + door b c - door a c := by decide
lemma change : ∀ a b, a ≠ 2 → b ≠ 2 →
    door a b = door 0 b - door 0 a := by decide
variable (c : ℕ → ℕ → C3)
def row (j : ℕ) := ∑ i ∈ range j, door (c i j) (c (i+1) j)
def count (n : ℕ) := ∑ j ∈ range n,
  ((∑ i ∈ range (j+1), room (c i j) (c i (j+1)) (c (i+1) (j+1))) +
   ∑ i ∈ range j, room (c i j) (c (i+1) j) (c (i+1) (j+1)))
lemma border (n : ℕ) (h : ∀ i ≤ n, c i n ≠ 2) (l : c 0 n = 0) (r : c n n = 1) :
    row c n = 1 := by
  unfold row
  have E : ∀ i ∈ range n, door (c i n) (c (i+1) n) =
      door 0 (c (i+1) n) - door 0 (c i n) := by
    intro i hi
    have := mem_range.mp hi
    exact change _ _ (h i (by omega)) (h _ this)
  rw [sum_congr rfl E, sum_range_sub (fun i => door 0 (c i n)),l,r]
  decide

lemma strip (j : ℕ) (l : door (c 0 j) (c 0 (j+1)) = 0)
    (r : door (c j j) (c (j+1) (j+1)) = 0) :
    (↑(∑ i ∈ range (j+1), room (c i j) (c i (j+1)) (c (i+1) (j+1))) : ZMod 2) +
    ↑(∑ i ∈ range j, room (c i j) (c (i+1) j) (c (i+1) (j+1))) =
    row c (j+1) - row c j := by
  let v := fun i => door (c i j) (c i (j+1))
  have E := sum_range_sub v j
  unfold v at E
  rw [l] at E
  simp only [sum_sub_distrib] at E
  have dbl : ∀ x : ZMod 2, 2*x = 0 := by decide
  unfold row
  simp only [Nat.cast_sum, incidence, sum_sub_distrib, sum_add_distrib]
  rw [sum_range_succ (fun i => door (c i j) (c i (j+1))),
      sum_range_succ (fun i => door (c i j) (c (i+1) (j+1))), r]
  linear_combination -E + dbl (∑ i ∈ range j, door (c (i+1) j) (c (i+1) (j+1))) +
    dbl (∑ i ∈ range j, door (c i j) (c (i+1) j)) -
    dbl (∑ i ∈ range j, door (c i j) (c (i+1) (j+1)))

/-- top.loops.three-colours.proof. Vertices have barycentric numerators j-i,i,n-j. -/
theorem parity (n : ℕ) (_hn : 0 < n) (L : ∀ j ≤ n, c 0 j ≠ 1)
    (R : ∀ j ≤ n, c j j ≠ 0) (B : ∀ i ≤ n, c i n ≠ 2) : Odd (count c n) := by
  have left : ∀ a : C3, a ≠ 1 → a ≠ 2 → a = 0 := by decide
  have right : ∀ a : C3, a ≠ 0 → a ≠ 2 → a = 1 := by decide
  have b := border c n B (left _ (L n le_rfl) (B 0 (by omega)))
    (right _ (R n le_rfl) (B n le_rfl))
  have e : (count c n : ZMod 2) = 1 := by
    unfold count
    simp only [Nat.cast_sum,Nat.cast_add]
    refine Eq.trans (b := ∑ j ∈ range n, (row c (j+1) - row c j)) ?_ ?_
    · apply sum_congr rfl
      intro j hj
      have := mem_range.mp hj
      simpa only [Nat.cast_sum] using strip c j (by simp [door,L j (by omega),L (j+1) this])
        (by simp [door,R j (by omega),R (j+1) this])
    · rw [sum_range_sub,b]
      simp [row]
  rw [Nat.odd_iff, ← ZMod.val_natCast,e]
  decide

lemma mesh (n : ℕ) (h : Odd (count c n)) :
    ∃ i j, ∀ k : C3, ∃ a b, a ≤ b ∧ b ≤ n ∧ i ≤ a ∧ a ≤ i+1 ∧ j ≤ b ∧ b ≤ j+1 ∧ c a b = k := by
  have all : ∀ a b d : C3, room a b d ≠ 0 → ∀ k : C3, a = k ∨ b = k ∨ d = k := by decide
  have nz : count c n ≠ 0 := by rw [Nat.odd_iff] at h; omega
  unfold count at nz
  obtain ⟨j,hj,H⟩ := exists_ne_zero_of_sum_ne_zero nz
  replace hj := mem_range.mp hj
  rw [Ne, Nat.add_eq_zero_iff] at H
  rcases not_and_or.mp H with A|A
  · obtain ⟨i,hi,U⟩ := exists_ne_zero_of_sum_ne_zero A
    replace hi := mem_range.mp hi
    refine ⟨i,j,fun k => ?_⟩
    rcases all _ _ _ U k with e|e|e
    · exact ⟨i,j,by omega,by omega,by omega,by omega,by omega,by omega,e⟩
    · exact ⟨i,j+1,by omega,by omega,by omega,by omega,by omega,by omega,e⟩
    · exact ⟨i+1,j+1,by omega,by omega,by omega,by omega,by omega,by omega,e⟩
  · obtain ⟨i,hi,U⟩ := exists_ne_zero_of_sum_ne_zero A
    replace hi := mem_range.mp hi
    refine ⟨i,j,fun k => ?_⟩
    rcases all _ _ _ U k with e|e|e
    · exact ⟨i,j,by omega,by omega,by omega,by omega,by omega,by omega,e⟩
    · exact ⟨i+1,j,by omega,by omega,by omega,by omega,by omega,by omega,e⟩
    · exact ⟨i+1,j+1,by omega,by omega,by omega,by omega,by omega,by omega,e⟩
end Arche.Lessons.Loops.ThreeColours


