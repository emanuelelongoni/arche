import Arche.Lessons.Counting.Derangements

set_option autoImplicit false

namespace Arche.Developments.WhatOverlaps.Claim3

open Finset Equiv Arche.Lessons.Counting

/-!
Certificate for the claim `m3` of `dev.comb.tally.exactly.what-overlaps`, stated in the section
"Back to the hats". The people are the elements of a finite type `P`, and a way to hand out the hats
is a permutation of `P`.
-/

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- If the people in `K` have their own hats, the others can take theirs in `(n - |K|)!` ways. -/
lemma prescribed (K : Finset P) :
    #{σ : Perm P | ∀ i ∈ K, σ i = i} = (Fintype.card P - #K).factorial := by
  have c := Fintype.card_congr (Perm.subtypeEquivSubtypePerm (fun i => i ∉ K))
  rw [Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_coe] at c
  rw [← Fintype.card_subtype, c]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun σ => by simp)

/-- The table of ways and people, summed by columns. -/
lemma marks (h : 1 ≤ Fintype.card P) :
    ∑ σ : Perm P, #{i | σ i = i} = (Fintype.card P).factorial := by
  simp_rw [card_filter]
  rw [sum_comm]
  have col (i : P) : (∑ σ : Perm P, if σ i = i then 1 else 0) =
      (Fintype.card P - 1).factorial := by
    rw [← card_filter]
    simpa using prescribed {i}
  rw [sum_congr rfl fun i _ => col i, sum_const, card_univ, smul_eq_mul,
    Nat.mul_factorial_pred (by omega)]

/-- The pairs of a set of `k` people and a way in which each of them has their own hat. -/
lemma pairs (k : ℕ) :
    #{p : Finset P × Perm P | #p.1 = k ∧ ∀ i ∈ p.1, p.2 i = i} =
      (Fintype.card P).choose k * (Fintype.card P - k).factorial := by
  rw [card_filter, Fintype.sum_prod_type]
  have row (K : Finset P) : (∑ σ : Perm P, if #K = k ∧ ∀ i ∈ K, σ i = i then 1 else 0) =
      if #K = k then (Fintype.card P - k).factorial else 0 := by
    split_ifs with h
    · simp only [h, true_and]
      rw [← card_filter, prescribed, h]
    · simp [h]
  rw [sum_congr rfl fun K _ => row K, ← sum_filter, sum_const, smul_eq_mul]
  congr 1
  rw [← card_univ, ← card_powersetCard]
  congr 1
  ext K
  simp [mem_powersetCard]

/-- `1/N! - 1/(N+1)! + ...` with `m` terms. -/
def tail (N m : ℕ) : ℚ := ∑ k ∈ range m, (-1 : ℚ) ^ k / (N + k).factorial

lemma tail_succ (N m : ℕ) : tail N (m + 1) = 1 / N.factorial - tail (N + 1) m := by
  rw [tail, sum_range_succ', tail, add_comm, sub_eq_add_neg, ← sum_neg_distrib]
  refine congrArg₂ (· + ·) (by simp) (sum_congr rfl fun k _ => ?_)
  rw [show N + (k + 1) = N + 1 + k by ring, pow_succ]
  ring

/-- What is left after one stops lies between `0` and the first term that is left out. -/
lemma tail_bounds (m : ℕ) : ∀ N : ℕ, 0 ≤ tail N m ∧ tail N m ≤ 1 / N.factorial := by
  induction m with
  | zero =>
    intro N
    simp only [tail, range_zero, sum_empty, le_refl, true_and]
    positivity
  | succ m ih =>
    intro N
    obtain ⟨a, b⟩ := ih (N + 1)
    have : (1 : ℚ) / (N + 1).factorial ≤ 1 / N.factorial :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.factorial_le (by omega))
    rw [tail_succ]
    constructor <;> linarith

/-- The chance that nobody has their own hat. -/
noncomputable def chance (P : Type*) [Fintype P] [DecidableEq P] : ℚ :=
  (#{σ : Perm P | ∀ i, σ i ≠ i} : ℚ) / (Fintype.card P).factorial

lemma chance_eq : chance P =
    ∑ k ∈ range (Fintype.card P + 1), (-1 : ℚ) ^ k / k.factorial := by
  have same : #{σ : Perm P | ∀ i, σ i ≠ i} = Derangements.D (Fintype.card P) := by
    rw [Derangements.D, card_derangements_fin_eq_numDerangements,
      ← card_derangements_eq_numDerangements P, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.refl _)
  rw [chance, same, Derangements.byExclusion, mul_div_cancel_left₀ _ (by positivity)]

lemma chance_ten (h : Fintype.card P = 10) : chance P = 1334961 / 3628800 := by
  rw [chance_eq, h]
  norm_num [sum_range_succ, Nat.factorial]

/-- The claim `m3`. -/
theorem certificate :
    -- on average one person has their own hat
    (∀ (P : Type*) [Fintype P] [DecidableEq P], 1 ≤ Fintype.card P →
      ∑ σ : Perm P, #{i | σ i = i} = (Fintype.card P).factorial ∧
      (∑ σ : Perm P, (#{i | σ i = i} : ℚ)) / Fintype.card (Perm P) = 1) ∧
    -- the pairs of a set of `k` people and a way in which each of them has their own hat
    (∀ (P : Type*) [Fintype P] [DecidableEq P] (k : ℕ), k ≤ Fintype.card P →
      #{p : Finset P × Perm P | #p.1 = k ∧ ∀ i ∈ p.1, p.2 i = i} =
        (Fintype.card P).choose k * (Fintype.card P - k).factorial ∧
      ((Fintype.card P).choose k * (Fintype.card P - k).factorial : ℚ) =
        (Fintype.card P).factorial / k.factorial) ∧
    -- ten people
    (∀ (P : Type*) [Fintype P] [DecidableEq P], Fintype.card P = 10 →
      0.36787946 < (#{σ : Perm P | ∀ i, σ i ≠ i} : ℚ) / (Nat.factorial 10) ∧
      (#{σ : Perm P | ∀ i, σ i ≠ i} : ℚ) / (Nat.factorial 10) < 0.36787947) ∧
    -- ten people and ten thousand
    (∀ (P Q : Type*) [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q],
      Fintype.card P = 10 → Fintype.card Q = 10000 →
      |(#{σ : Perm Q | ∀ i, σ i ≠ i} : ℚ) / (Nat.factorial 10000) -
        (#{σ : Perm P | ∀ i, σ i ≠ i} : ℚ) / (Nat.factorial 10)| < 1 / (Nat.factorial 11)) ∧
    (1 : ℚ) / (Nat.factorial 11) < 1 / 39000000 := by
  refine ⟨fun P _ _ h => ⟨marks h, ?_⟩, fun P _ _ k hk => ⟨pairs k, ?_⟩, fun P _ _ h => ?_,
    fun P Q _ _ _ _ hP hQ => ?_, by norm_num [Nat.factorial]⟩
  · rw [← Nat.cast_sum, marks h, Fintype.card_perm]
    exact div_self (by positivity)
  · rw [eq_div_iff (by positivity)]
    have := Nat.choose_mul_factorial_mul_factorial hk
    rw [← this]
    push_cast
    ring
  · have e := chance_ten h
    rw [chance, h] at e
    rw [e]
    norm_num
  · have e : chance Q - chance P = -tail 11 (9988 + 1 + 1) := by
      rw [chance_eq, chance_eq, hP, hQ, show 10000 + 1 = 11 + (9988 + 1 + 1) by rfl,
        show 10 + 1 = 11 by rfl, sum_range_add, add_sub_cancel_left, tail, ← sum_neg_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [pow_add]
      ring
    simp only [chance, hP, hQ] at e
    rw [e, abs_neg, abs_of_nonneg (tail_bounds _ _).1, tail_succ, tail_succ]
    have b := (tail_bounds 9988 13).2
    have : (1 : ℚ) / (Nat.factorial 13) < 1 / (Nat.factorial 12) := by norm_num [Nat.factorial]
    linarith

end Arche.Developments.WhatOverlaps.Claim3
