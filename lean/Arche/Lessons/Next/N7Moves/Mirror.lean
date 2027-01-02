import Arche.Lessons.Next.N7Moves.Pairs
import Mathlib.Algebra.BigOperators.Ring.Nat
import TauCeti.Combinatorics.Enumerative.Partition.SelfConjugate

namespace Arche.Lessons.Next.N7Moves.Mirror
open Finset Nat.Partition

/-- The number of partitions of `n`. -/
def p (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/-- The number of partitions of `n` whose parts are odd and all different. -/
def q (n : ℕ) : ℕ := #{μ : Nat.Partition n | (∀ x ∈ μ.parts, Odd x) ∧ μ.parts.Nodup}

/-! ### Step 1 -/

/-- Reflecting a diagram twice gives it back. -/
lemma reflect_twice {n : ℕ} (μ : Nat.Partition n) : μ.conjugate.conjugate = μ := by
  apply YoungDiagram.ofPartition_injective
  rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.ofPartition_conjugate,
    YoungDiagram.transpose_transpose]

/-- Part (b) of comb.partitions.diagrams, cited. -/
lemma mirror_images (n : ℕ) : #{μ : Nat.Partition n | μ.conjugate = μ} = q n := by
  have := card_selfConjugates_eq_card_oddDistincts n
  rw [selfConjugates] at this
  rw [this, q]
  congr 1
  ext μ
  simp [oddDistincts, odds, distincts, restricted]

/-- `p(n)` and `q(n)` are both even or both odd. -/
lemma same_parity (n : ℕ) : Even (p n) ↔ Even (q n) := by
  rw [p, (Pairs.cancel.{_, 0} (fun μ : Nat.Partition n => μ.conjugate) reflect_twice).2.1,
    ← mirror_images]
  rfl

/-! ### Step 2 -/

/-- The sums of different odd numbers with the value `n`. -/
def IsOddSum (n : ℕ) (S : Finset ℕ) : Prop := (∀ x ∈ S, Odd x) ∧ ∑ x ∈ S, x = n

/-- A partition with different odd parts is a set of odd numbers. -/
lemma q_eq (n : ℕ) (A : Finset (Finset ℕ)) (hA : ∀ S, S ∈ A ↔ IsOddSum n S) : q n = #A := by
  refine card_bij (fun μ _ => μ.parts.toFinset) ?_ ?_ ?_
  · intro μ hμ
    obtain ⟨-, odd, nodup⟩ := mem_filter.mp hμ
    refine (hA _).mpr ⟨fun x hx => odd x (Multiset.mem_toFinset.mp hx), ?_⟩
    rw [Finset.sum, Multiset.toFinset_val, nodup.dedup, Multiset.map_id', μ.parts_sum]
  · intro μ hμ ν hν e
    have a := (mem_filter.mp hμ).2.2
    have b := (mem_filter.mp hν).2.2
    apply Nat.Partition.ext
    rw [← a.dedup, ← b.dedup, ← Multiset.toFinset_val, ← Multiset.toFinset_val, e]
  · intro S hS
    obtain ⟨odd, sum⟩ := (hA S).mp hS
    refine ⟨⟨S.val, fun hx => (odd _ hx).pos, by
      rwa [Finset.sum, Multiset.map_id'] at sum⟩, ?_, ?_⟩
    · exact mem_filter.mpr ⟨mem_univ _, odd, S.nodup⟩
    · simp

/-- A sum of odd numbers with an even value has an even number of terms. -/
lemma even_terms {n : ℕ} (hn : Even n) {S : Finset ℕ} (h : IsOddSum n S) : Even #S := by
  have := (even_sum_iff_even_card_odd (s := S) fun x => x).mp (by rw [h.2]; exact hn)
  rwa [filter_true_of_mem h.1] at this

/-- `k` different odd numbers have at least the sum `1 + 3 + ⋯ + (2k - 1) = k ^ 2`. -/
lemma square_le (k : ℕ) (S : Finset ℕ) (h : ∀ x ∈ S, Odd x) (hk : #S = k) :
    k ^ 2 ≤ ∑ x ∈ S, x := by
  induction k generalizing S with
  | zero => simp
  | succ k ih =>
    have ne : S.Nonempty := card_pos.mp (by omega)
    have hm := S.max'_mem ne
    -- The largest one is at least `2k + 1`, because the halves of all of them are different.
    have big : k + 1 ≤ S.max' ne / 2 + 1 := by
      rw [← hk, ← card_range (S.max' ne / 2 + 1)]
      refine card_le_card_of_injOn (· / 2) (fun x hx => ?_) fun x hx y hy e => ?_
      · have := S.le_max' x hx
        simp only [coe_range, Set.mem_Iio]
        omega
      · obtain ⟨a, ha⟩ := h x hx
        obtain ⟨b, hb⟩ := h y hy
        simp only at e
        omega
    have rest := ih (S.erase (S.max' ne)) (fun x hx => h x (mem_of_mem_erase hx))
      (by rw [card_erase_of_mem hm, hk]; rfl)
    have split := add_sum_erase S (fun x => x) hm
    obtain ⟨a, ha⟩ := h _ hm
    rw [← split]
    nlinarith [show 2 * k + 1 ≤ S.max' ne by omega]

/-- The sums of different odd numbers with the value `12`. -/
lemma twelve (S : Finset ℕ) :
    S ∈ ({{11, 1}, {9, 3}, {7, 5}} : Finset (Finset ℕ)) ↔ IsOddSum 12 S := by
  constructor
  · intro h
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  · intro h
    have even := even_terms (by decide) h
    have few : #S < 4 := by
      by_contra! four
      have a := square_le _ S h.1 rfl
      have : 4 ^ 2 ≤ #S ^ 2 := Nat.pow_le_pow_left four 2
      have := h.2
      omega
    have some : #S ≠ 0 := by
      intro e
      have := h.2
      rw [card_eq_zero.mp e, sum_empty] at this
      omega
    have two : #S = 2 := by obtain ⟨r, hr⟩ := even; omega
    obtain ⟨a, b, ne, rfl⟩ := card_eq_two.mp two
    have sum := h.2
    rw [sum_pair ne] at sum
    have odd := h.1 a (mem_insert_self _ _)
    obtain rfl : b = 12 - a := by omega
    have : a ≤ 12 := by omega
    interval_cases a <;> revert odd ne <;> decide

/-- x.comb.moves.mirror.solution. The numbers `p(n)` and `q(n)` are both even or both odd,
`q(12) = 3`, and `p(12)` is odd. -/
theorem mirror : (∀ n, Even (p n) ↔ Even (q n)) ∧ q 12 = 3 ∧ Odd (p 12) := by
  have three : q 12 = 3 := by rw [q_eq 12 _ twelve]; decide
  refine ⟨same_parity, three, ?_⟩
  rw [← Nat.not_even_iff_odd, same_parity, three]
  decide

end Arche.Lessons.Next.N7Moves.Mirror
