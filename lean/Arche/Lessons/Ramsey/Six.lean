import Mathlib

namespace Arche.Lessons.Ramsey.Six
open Finset

-- Only entries c i j with i < j are read.
abbrev Triple (n : ℕ) := Fin n × Fin n × Fin n
variable {n : ℕ}

def mono (c : Fin n → Fin n → Bool) (t : Triple n) : Bool :=
  let (i,j,k) := t
  (c i j == c i k) && (c i j == c j k)

def Triangle (c : Fin n → Fin n → Bool) :=
  ∃ i j k, i < j ∧ j < k ∧ mono c (i,j,k) = true

def pent (i j : Fin 5) : Bool := decide (j.val = i.val+1 ∨ j.val = i.val+4)

private lemma pick (S : Finset (Fin 6)) (h : 2 < S.card) :
    ∃ i j k, i ∈ S ∧ j ∈ S ∧ k ∈ S ∧ i < j ∧ j < k := by
  let i := S.min' (card_pos.mp (by omega))
  have hi : i ∈ S := min'_mem _ _
  let T := S.erase i
  have ht : 1 < T.card := by unfold T; rw [card_erase_of_mem hi]; omega
  let j := T.min' (card_pos.mp (by omega))
  have hj : j ∈ T := min'_mem _ _
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (T.erase j).card by rw [card_erase_of_mem hj]; omega)
  obtain ⟨kj,kt⟩ := mem_erase.mp hk
  obtain ⟨ji,js⟩ := mem_erase.mp hj
  exact ⟨i,j,k,hi,js,(mem_erase.mp kt).2,
    lt_of_le_of_ne (min'_le _ _ js) ji.symm,lt_of_le_of_ne (min'_le _ _ kt) kj.symm⟩

private def adjacent (i j : Fin 5) : Bool := decide (i+1 = j ∨ j+1 = i)

-- Multiplication by three sends the diagonal tour 0,2,4,1,3 to 0,1,2,3,4.
private lemma cycles : ¬ Triangle pent := by
  have paths : ∀ i j : Fin 5, i < j →
      pent i j = adjacent i j ∧ (!pent i j) = adjacent (3*i) (3*j) := by decide
  have free : ∀ i j k : Fin 5, adjacent i j → adjacent i k → adjacent j k → False := by
    decide
  rintro ⟨i,j,k,ij,jk,h⟩
  obtain ⟨a,b⟩ := paths i j ij
  obtain ⟨d,e⟩ := paths i k (ij.trans jk)
  obtain ⟨f,g⟩ := paths j k jk
  simp only [mono,Bool.and_eq_true,beq_iff_eq] at h
  cases col : pent i j
  · apply free (3*i) (3*j) (3*k) <;> simp [← b,← e,← g,← h.1,← h.2,col]
  · apply free i j k <;> simp [← a,← d,← f,← h.1,← h.2,col]

/-- comb.ramsey.six.proof-by-one-point. Use vertex zero and the two five-cycles. -/
theorem onePoint : (∀ c : Fin 6 → Fin 6 → Bool, Triangle c) ∧
    ∃ c : Fin 5 → Fin 5 → Bool, ¬ Triangle c := by
  constructor
  · intro c
    let U : Finset (Fin 6) := univ.erase 0
    have many : ∃ b : Bool, 2 < (U.filter (fun i => c 0 i = b)).card := by
      have h := card_filter_add_card_filter_not (s := U) (fun i => c 0 i = true)
      rw [show U.card = 5 by decide] at h
      simp only [Bool.not_eq_true] at h
      by_cases e : 2 < (U.filter (fun i => c 0 i = true)).card
      · exact ⟨true,e⟩
      · exact ⟨false,by omega⟩
    obtain ⟨b,h⟩ := many
    obtain ⟨i,j,k,hi,hj,hk,ij,jk⟩ := pick _ h
    obtain ⟨ui,ei⟩ := mem_filter.mp hi
    obtain ⟨uj,ej⟩ := mem_filter.mp hj
    have ek := (mem_filter.mp hk).2
    have zi : 0 < i := Fin.pos_of_ne_zero (mem_erase.mp ui).1
    by_cases a : c i j = b
    · exact ⟨0,i,j,zi,ij,by simp [mono,ei,ej,a]⟩
    by_cases d : c j k = b
    · exact ⟨0,j,k,zi.trans ij,jk,by simp [mono,ej,ek,d]⟩
    by_cases e : c i k = b
    · exact ⟨0,i,k,zi,ij.trans jk,by simp [mono,ei,ek,e]⟩
    exact ⟨i,j,k,ij,jk,by unfold mono; cases b <;> simp_all⟩
  · -- The sides run 012340 and the diagonals 024130.
    exact ⟨pent,cycles⟩

private def mix (a b : Bool) : ℕ := if a = b then 0 else 1

private def angles (c : Fin n → Fin n → Bool) (t : Triple n) : ℕ :=
  let (i,j,k) := t
  mix (c i j) (c i k) + mix (c i j) (c j k) + mix (c i k) (c j k)

private lemma twice (c : Fin n → Fin n → Bool) (L : List (Triple n)) :
    (L.map (angles c)).sum + 2 * (L.filter (mono c)).length = 2 * L.length := by
  induction L with
  | nil => simp
  | cons t L ih =>
    obtain ⟨i,j,k⟩ := t
    have localCount : angles c (i,j,k) + (if mono c (i,j,k) then 2 else 0) = 2 := by
      simp only [angles,mono]
      exact (by decide : ∀ a b d : Bool, mix a b + mix a d + mix b d +
        (if (a == b && a == d) then 2 else 0) = 2) _ _ _
    simp only [List.map_cons,List.sum_cons,List.filter_cons,List.length_cons]
    split <;> simp_all <;> omega

def triples6 : List (Triple 6) :=
  [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,2,3),(0,2,4),(0,2,5),(0,3,4),(0,3,5),(0,4,5),(1,2,3),(1,2,4),(1,2,5),(1,3,4),(1,3,5),(1,4,5),(2,3,4),(2,3,5),(2,4,5),
   (3,4,5)]

private def star6 (a b c d e : Bool) : ℕ :=
  mix a b + mix a c + mix a d + mix a e + mix b c + mix b d + mix b e + mix c d + mix c e + mix d e

private def total6 (c : Fin 6 → Fin 6 → Bool) :=
  star6 (c 0 1) (c 0 2) (c 0 3) (c 0 4) (c 0 5) +
  star6 (c 0 1) (c 1 2) (c 1 3) (c 1 4) (c 1 5) +
  star6 (c 0 2) (c 1 2) (c 2 3) (c 2 4) (c 2 5) +
  star6 (c 0 3) (c 1 3) (c 2 3) (c 3 4) (c 3 5) +
  star6 (c 0 4) (c 1 4) (c 2 4) (c 3 4) (c 4 5) +
  star6 (c 0 5) (c 1 5) (c 2 5) (c 3 5) (c 4 5)

set_option maxHeartbeats 800000 in
private lemma regroup6 (c : Fin 6 → Fin 6 → Bool) :
    (triples6.map (angles c)).sum = total6 c := by
  simp only [triples6,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,angles,total6,star6]
  ac_rfl

private lemma cap (a b c d e : Bool) : star6 a b c d e ≤ 6 := by
  let r := [a,b,c,d,e].count true
  have formula : star6 a b c d e = r*(5-r) := by
    unfold r
    revert a b c d e
    decide
  rw [formula]
  have h : r ≤ 5 := List.count_le_length
  interval_cases r <;> decide

private lemma limit (c : Fin 6 → Fin 6 → Bool) : total6 c ≤ 36 := by
  unfold total6
  have := cap (c 0 1) (c 0 2) (c 0 3) (c 0 4) (c 0 5)
  have := cap (c 0 1) (c 1 2) (c 1 3) (c 1 4) (c 1 5)
  have := cap (c 0 2) (c 1 2) (c 2 3) (c 2 4) (c 2 5)
  have := cap (c 0 3) (c 1 3) (c 2 3) (c 3 4) (c 3 5)
  have := cap (c 0 4) (c 1 4) (c 2 4) (c 3 4) (c 4 5)
  have := cap (c 0 5) (c 1 5) (c 2 5) (c 3 5) (c 4 5)
  omega

def triples5 : List (Triple 5) :=
  [(0,1,2),(0,1,3),(0,1,4),(0,2,3),(0,2,4),(0,3,4),(1,2,3),(1,2,4),(1,3,4),
   (2,3,4)]

private def star5 (a b c d : Bool) : ℕ :=
  mix a b + mix a c + mix a d + mix b c + mix b d + mix c d

private def total5 (c : Fin 5 → Fin 5 → Bool) :=
  star5 (c 0 1) (c 0 2) (c 0 3) (c 0 4) +
  star5 (c 0 1) (c 1 2) (c 1 3) (c 1 4) +
  star5 (c 0 2) (c 1 2) (c 2 3) (c 2 4) +
  star5 (c 0 3) (c 1 3) (c 2 3) (c 3 4) +
  star5 (c 0 4) (c 1 4) (c 2 4) (c 3 4)

set_option maxHeartbeats 800000 in
private lemma regroup5 (c : Fin 5 → Fin 5 → Bool) :
    (triples5.map (angles c)).sum = total5 c := by
  simp only [triples5,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,angles,total5,star5]
  ac_rfl

/-- comb.ramsey.six.proof-by-angles. The list counts each increasing triple once. -/
theorem byAngles :
    (∀ c : Fin 6 → Fin 6 → Bool, Triangle c ∧ triples6.Nodup ∧ 2 ≤ (triples6.filter (mono c)).length) ∧
    ∃ c : Fin 5 → Fin 5 → Bool, ¬ Triangle c := by
  constructor
  · intro c
    have eq := twice c triples6
    rw [regroup6,show triples6.length = 20 by rfl] at eq
    have h := limit c
    have two : 2 ≤ (triples6.filter (mono c)).length := by omega
    refine ⟨?_,by decide,two⟩
    obtain ⟨⟨i,j,k⟩,mem⟩ := List.length_pos_iff_exists_mem.mp
      (show 0 < (triples6.filter (mono c)).length by omega)
    obtain ⟨m,e⟩ := List.mem_filter.mp mem
    have sorted : ∀ t ∈ triples6, t.1 < t.2.1 ∧ t.2.1 < t.2.2 := by
      simp [triples6]
    exact ⟨i,j,k,(sorted _ m).1,(sorted _ m).2,e⟩
  · have eq := twice pent triples5
    rw [regroup5,show total5 pent = 20 by decide,show triples5.length = 10 by rfl] at eq
    have empty := List.length_eq_zero_iff.mp
      (show (triples5.filter (mono pent)).length = 0 by omega)
    refine ⟨pent,?_⟩
    rintro ⟨i,j,k,ij,jk,e⟩
    have all : ∀ i j k : Fin 5, i < j → j < k → (i,j,k) ∈ triples5 := by decide
    have mem : (i,j,k) ∈ triples5.filter (mono pent) := List.mem_filter.mpr ⟨all i j k ij jk,e⟩
    rw [empty] at mem
    contradiction

end Arche.Lessons.Ramsey.Six
