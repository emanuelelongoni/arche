import Arche.Lessons.Counting.Signs
import Arche.Lessons.First.W9Counting.Table

/-!
How many elements lie in exactly `m` of `n` sets, and the bounds of Bonferroni.
-/

namespace Arche.Lessons.First.W9Counting.Exactly

open Finset
open scoped Classical

variable {α : Type*} {n : ℕ} (X : Finset α) (A : Fin n → Finset α)

/-- `A_I`: the elements of `X` that lie in `A_i` for every `i ∈ I`. -/
noncomputable def common (I : Finset (Fin n)) : Finset α := {x ∈ X | ∀ i ∈ I, x ∈ A i}

/-- `S_j`: the sum of `|A_I|` over the sets `I` of `j` indices. -/
noncomputable def S (j : ℕ) : ℕ := ∑ I ∈ powersetCard j univ, #(common X A I)

/-- The indices of the sets that contain `x`. -/
noncomputable def hits (x : α) : Finset (Fin n) := {i | x ∈ A i}

/-- `E_m`: the number of elements of `X` that lie in exactly `m` of the sets. -/
noncomputable def E (m : ℕ) : ℕ := #{x ∈ X | #(hits A x) = m}

lemma hits_le (x : α) : #(hits A x) ≤ n := by
  simpa using card_le_univ (hits A x)

/-- `S_0 = |X|`, and `S_j = 0` for `j > n`. -/
lemma S_ends : S X A 0 = #X ∧ ∀ j, n < j → S X A j = 0 := by
  constructor
  · simp [S, common]
  · intro j hj
    rw [S, powersetCard_eq_empty.mpr (by simpa using hj), sum_empty]

/-- Step 1. The pairs `(x, I)` with `|I| = j` and `x ∈ A_I`, counted by `I` and by `x`. -/
lemma S_eq (j : ℕ) : S X A j = ∑ x ∈ X, (#(hits A x)).choose j := by
  let R : Finset (α × Finset (Fin n)) :=
    {p ∈ X ×ˢ powersetCard j univ | ∀ i ∈ p.2, p.1 ∈ A i}
  obtain ⟨rows, cols⟩ := (Table.doubleCount (filter_subset _ _ : R ⊆ X ×ˢ powersetCard j univ)).1
  have col : ∀ I ∈ powersetCard j univ, Table.col X R I = #(common X A I) := by
    intro I hI
    rw [Table.col, common]
    congr 1
    ext x
    simp only [R, mem_filter, mem_product]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ⟨h.1, hI⟩, h.2⟩⟩
  have row : ∀ x ∈ X, Table.row (powersetCard j univ) R x = (#(hits A x)).choose j := by
    intro x hx
    rw [Table.row, ← card_powersetCard]
    congr 1
    ext I
    simp only [R, mem_filter, mem_product, mem_powersetCard, subset_univ, true_and]
    constructor
    · rintro ⟨h, -, h'⟩
      exact ⟨fun i hi => mem_filter.mpr ⟨mem_univ i, h' i hi⟩, h⟩
    · rintro ⟨h', h⟩
      exact ⟨h, ⟨hx, h⟩, fun i hi => (mem_filter.mp (h' hi)).2⟩
  rw [S, ← sum_congr rfl col, ← cols, ← rows]
  exact sum_congr rfl row

/-- Step 2, the identity `C(d,j) C(j,m) = C(d,m) C(d-m,j-m)`: the pairs of a set of `j` elements and
a subset of it with `m` elements, counted from the larger and from the smaller set. -/
lemma choose_twice {d m j : ℕ} (hm : m ≤ j) :
    d.choose j * j.choose m = d.choose m * (d - m).choose (j - m) := by
  let big := powersetCard j (univ : Finset (Fin d))
  let small := powersetCard m (univ : Finset (Fin d))
  let R : Finset (Finset (Fin d) × Finset (Fin d)) := {p ∈ big ×ˢ small | p.2 ⊆ p.1}
  obtain ⟨rows, cols⟩ := (Table.doubleCount (filter_subset _ _ : R ⊆ big ×ˢ small)).1
  have row : ∀ J ∈ big, Table.row small R J = j.choose m := by
    intro J hJ
    rw [Table.row, ← (mem_powersetCard.mp hJ).2, ← card_powersetCard]
    congr 1
    ext K
    simp only [R, mem_filter, mem_product, mem_powersetCard]
    constructor
    · rintro ⟨h, -, h'⟩
      exact ⟨h', (mem_powersetCard.mp h).2⟩
    · rintro ⟨h', h⟩
      have : K ∈ small := mem_powersetCard.mpr ⟨subset_univ _, h⟩
      exact ⟨this, ⟨hJ, this⟩, h'⟩
  have col : ∀ K ∈ small, Table.col big R K = (d - m).choose (j - m) := by
    intro K hK
    have cK := (mem_powersetCard.mp hK).2
    have rest : #(univ \ K) = d - m := by
      rw [card_sdiff_of_subset (subset_univ K), cK, card_univ, Fintype.card_fin]
    rw [Table.col, ← rest, ← card_powersetCard]
    apply card_bij' (fun J _ => J \ K) (fun L _ => L ∪ K)
    · intro J hJ
      obtain ⟨hJ, h⟩ := mem_filter.mp hJ
      have sub : K ⊆ J := (mem_filter.mp h).2
      exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ _) subset_rfl, by
        rw [card_sdiff_of_subset sub, cK, (mem_powersetCard.mp hJ).2]⟩
    · intro L hL
      obtain ⟨sub, cL⟩ := mem_powersetCard.mp hL
      have apart : Disjoint L K := disjoint_of_subset_left sub sdiff_disjoint
      have : L ∪ K ∈ big := mem_powersetCard.mpr ⟨subset_univ _, by
        rw [card_union_of_disjoint apart, cL, cK, Nat.sub_add_cancel hm]⟩
      exact mem_filter.mpr ⟨this, mem_filter.mpr ⟨mem_product.mpr ⟨this, hK⟩, subset_union_right⟩⟩
    · intro J hJ
      exact sdiff_union_of_subset (mem_filter.mp (mem_filter.mp hJ).2).2
    · intro L hL
      have apart : Disjoint L K :=
        disjoint_of_subset_left (mem_powersetCard.mp hL).1 sdiff_disjoint
      exact union_sdiff_cancel_right apart
  rw [sum_congr rfl row, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
    smul_eq_mul] at rows
  rw [sum_congr rfl col, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
    smul_eq_mul] at cols
  exact rows.trans cols

/-- Step 2, one element: the sum is `1` for `d = m` and `0` otherwise. -/
lemma one_element {d m : ℕ} (hd : d ≤ n) :
    ∑ j ∈ Icc m n, (-1 : ℤ) ^ (j - m) * j.choose m * d.choose j = if d = m then 1 else 0 := by
  rcases lt_or_ge d m with h | h
  · rw [ite_eq_right h.ne]
    refine sum_eq_zero fun j hj => ?_
    rw [Nat.choose_eq_zero_of_lt (h.trans_le (mem_Icc.mp hj).1), Nat.cast_zero, mul_zero]
  · have shift : ∑ j ∈ Icc m n, (-1 : ℤ) ^ (j - m) * j.choose m * d.choose j =
        d.choose m * Counting.Signs.alt (d - m) := by
      have cut : Icc m d ⊆ Icc m n := Icc_subset_Icc_right hd
      rw [← sum_subset cut fun j hj hj' => by
        have : d < j := by
          simp only [mem_Icc] at hj hj'
          omega
        rw [Nat.choose_eq_zero_of_lt this, Nat.cast_zero, mul_zero]]
      rw [Counting.Signs.alt, mul_sum]
      apply sum_bij' (fun j _ => j - m) (fun i _ => i + m)
      · intro j hj
        simp only [mem_Icc, mem_range] at hj ⊢
        omega
      · intro i hi
        simp only [mem_Icc, mem_range] at hi ⊢
        omega
      · intro j hj
        exact Nat.sub_add_cancel (mem_Icc.mp hj).1
      · intro i _
        exact Nat.add_sub_cancel i m
      · intro j hj
        have : (d.choose j : ℤ) * j.choose m = d.choose m * (d - m).choose (j - m) := by
          exact_mod_cast choose_twice (d := d) (mem_Icc.mp hj).1
        linear_combination (-1 : ℤ) ^ (j - m) * this
    rw [shift]
    by_cases e : d = m
    · subst e
      simp [Counting.Signs.alt]
    · have pos : 0 < #(univ : Finset (Fin (d - m))) := by
        rw [card_univ, Fintype.card_fin]
        omega
      have zero := (Counting.Signs.specialValues _ pos).2.2
      rw [card_univ, Fintype.card_fin] at zero
      rw [ite_eq_right e, zero, mul_zero]

/-- Step 3. Partial sums with alternating signs, by Pascal's rule. -/
lemma partial_sum {d : ℕ} (hd : 1 ≤ d) (r : ℕ) :
    ∑ j ∈ range (r + 1), (-1 : ℤ) ^ j * d.choose j = (-1) ^ r * (d - 1).choose r := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [Nat.add_sub_cancel]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ]
    push_cast
    ring

/-- Step 4, the first step summed: the partial sum of the `S_j`, element by element. -/
lemma partial_S (r : ℕ) :
    ∑ j ∈ range (r + 1), (-1 : ℤ) ^ j * S X A j =
      ∑ x ∈ X, ∑ j ∈ range (r + 1), (-1 : ℤ) ^ j * (#(hits A x)).choose j := by
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [S_eq, Nat.cast_sum, mul_sum]

lemma E_eq (m : ℕ) : (E X A m : ℤ) = ∑ x ∈ X, if #(hits A x) = m then 1 else 0 := by
  rw [E, card_filter]
  push_cast
  rfl

/-- `comb.tally.exactly.proof`. First `S_0 = |X|` and `S_j = 0` for `j > n`. (a) The number of elements in exactly `m` of the sets. (b) The
partial sums are upper bounds for even `r` and lower bounds for odd `r`. -/
theorem exactly :
    (S X A 0 = #X ∧ ∀ j, n < j → S X A j = 0) ∧
    (∀ m ≤ n, (E X A m : ℤ) = ∑ j ∈ Icc m n, (-1 : ℤ) ^ (j - m) * j.choose m * S X A j) ∧
    (∀ r, Even r → (E X A 0 : ℤ) ≤ ∑ j ∈ range (r + 1), (-1 : ℤ) ^ j * S X A j) ∧
    (∀ r, Odd r → ∑ j ∈ range (r + 1), (-1 : ℤ) ^ j * S X A j ≤ (E X A 0 : ℤ)) := by
  refine ⟨S_ends X A, ?_, ?_, ?_⟩
  · intro m _
    calc (E X A m : ℤ) = ∑ x ∈ X, if #(hits A x) = m then 1 else 0 := E_eq X A m
      _ = ∑ x ∈ X, ∑ j ∈ Icc m n, (-1 : ℤ) ^ (j - m) * j.choose m * (#(hits A x)).choose j :=
          sum_congr rfl fun x _ => (one_element (hits_le A x)).symm
      _ = ∑ j ∈ Icc m n, (-1 : ℤ) ^ (j - m) * j.choose m * S X A j := by
          rw [sum_comm]
          refine sum_congr rfl fun j _ => ?_
          rw [S_eq, Nat.cast_sum, mul_sum]
  · intro r hr
    rw [E_eq, partial_S]
    refine sum_le_sum fun x _ => ?_
    rcases Nat.eq_zero_or_pos #(hits A x) with h | h
    · simp [h, sum_range_succ']
    · rw [ite_eq_right h.ne', partial_sum h, hr.neg_one_pow, one_mul]
      positivity
  · intro r hr
    rw [E_eq, partial_S]
    refine sum_le_sum fun x _ => ?_
    rcases Nat.eq_zero_or_pos #(hits A x) with h | h
    · simp [h, sum_range_succ']
    · rw [ite_eq_right h.ne', partial_sum h, hr.neg_one_pow, neg_one_mul]
      exact neg_nonpos.mpr (Nat.cast_nonneg _)

end Arche.Lessons.First.W9Counting.Exactly
