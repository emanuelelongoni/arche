import Arche.Lessons.CertFour.PermSign.AdjacentLength
import Arche.Lessons.CertFour.PermSign.SignCycles

namespace Arche.Lessons.Astra.ClaimsGrpPermutationsSign2.Length
open Equiv Equiv.Perm CertFour.PermSign CertFour.PermSign.Shared
variable {n : ℕ}

theorem one_more_or_less (σ : Perm (Fin n)) (a b : Fin n) (hab : a ≠ b) :
    (σ.SameCycle a b → cycles (σ * swap a b) = cycles σ + 1) ∧
    (¬ σ.SameCycle a b → cycles (σ * swap a b) + 1 = cycles σ) := by
  simp only [cycles_eq_z]
  exact ⟨Graphs.Genus.splitCount σ hab,Graphs.Genus.merge σ⟩

lemma lower (l : List (Perm (Fin n))) (h : Transpositions l) : n ≤ cycles l.prod + l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [cycles_one]
  | append_singleton l t ih =>
    have prev := ih fun u hu => h u (by simp [hu])
    obtain ⟨a,b,hab,rfl⟩ := h t (by simp)
    rw [List.prod_append,List.prod_singleton,List.length_append,List.length_singleton]
    rcases cycles_mul_swap l.prod hab with h|h <;> omega

lemma word (σ : Perm (Fin n)) :
    ∃ l : List (Perm (Fin n)), Transpositions l ∧ l.prod = σ ∧ l.length = n - cycles σ := by
  by_cases e : σ = 1
  · exact ⟨[],by simp [Transpositions],by simp [e],by simp [e,cycles_one]⟩
  obtain ⟨a,ha⟩ : ∃ a : Fin n, σ a ≠ a := by
    by_contra! h
    exact e (Equiv.ext h)
  have hc := (one_more_or_less σ (σ a) a ha).1 ((SameCycle.refl σ a).apply_left)
  have hn := SignCycles.cycles_le (σ * swap (σ a) a)
  rw [Fintype.card_fin] at hn
  obtain ⟨l,hl,he,hk⟩ := word (σ * swap (σ a) a)
  refine ⟨l ++ [swap (σ a) a],hl.append ?_,by simp [he,mul_assoc],?_⟩
  · intro t ht
    obtain rfl := List.mem_singleton.mp ht
    exact ⟨_,_,ha,rfl⟩
  · rw [List.length_append,List.length_singleton]
    omega
termination_by n - cycles σ
decreasing_by simp only [Fintype.card_fin] at *; omega

theorem fewest (σ : Perm (Fin n)) :
    IsLeast {m : ℕ | ∃ l : List (Perm (Fin n)),
      (∀ t ∈ l, Adjacent t) ∧ l.prod = σ ∧ l.length = m} (inv σ) ∧
    IsLeast {m : ℕ | ∃ l : List (Perm (Fin n)),
      Transpositions l ∧ l.prod = σ ∧ l.length = m} (n - cycles σ) := by
  refine ⟨(AdjacentLength.leastNumberOfAdjacentTranspositions n).1 σ,word σ,?_⟩
  rintro m ⟨l,hl,rfl,rfl⟩
  exact Nat.sub_le_iff_le_add'.mpr (lower l hl)

def pairs (n : ℕ) := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)

lemma crossings (σ : Perm (Fin n)) (f : Fin n × Fin n → ℕ)
    (h : ∀ i j : Fin n, i < j → (Odd (f (i,j)) ↔ σ j < σ i)) :
    (∑ p ∈ pairs n, f p) = inv σ + 2 * ∑ p ∈ pairs n, f p / 2 := by
  have count : inv σ = ∑ p ∈ pairs n, if σ p.2 < σ p.1 then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp [pairs,Finset.filter_filter,inv,inversions]
  rw [count,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  rintro ⟨i,j⟩ hp
  have hi := h i j (Finset.mem_filter.mp hp).2
  rw [Nat.odd_iff] at hi
  dsimp
  split <;> omega

theorem strings (σ : Perm (Fin n)) :
    (∀ f : Fin n × Fin n → ℕ, (∀ i j : Fin n, i < j → (Odd (f (i,j)) ↔ σ j < σ i)) →
      inv σ ≤ ∑ p ∈ pairs n, f p ∧ (Even (∑ p ∈ pairs n, f p) ↔ Even (inv σ))) ∧
    (2 ≤ n → ∀ k : ℕ, ∃ l : List (Perm (Fin n)),
      (∀ t ∈ l, Adjacent t) ∧ l.prod = σ ∧ l.length = inv σ + 2*k) := by
  constructor
  · intro f h
    rw [crossings σ f h,Nat.even_iff,Nat.even_iff]
    omega
  · intro hn k
    induction k with
    | zero => simpa using AdjacentLength.exists_word σ
    | succ k ih =>
      obtain ⟨l,hl,he,hk⟩ := ih
      let a : Fin n := ⟨0,by omega⟩
      let b : Fin n := ⟨1,by omega⟩
      have ha : Adjacent (swap a b) := ⟨a,b,rfl,rfl⟩
      refine ⟨swap a b :: swap a b :: l,?_,by simp [← mul_assoc,he],?_⟩
      · intro t ht
        simp only [List.mem_cons] at ht
        rcases ht with rfl|rfl|ht
        · exact ha
        · exact ha
        · exact hl t ht
      · simp only [List.length_cons]
        omega

end Arche.Lessons.Astra.ClaimsGrpPermutationsSign2.Length
