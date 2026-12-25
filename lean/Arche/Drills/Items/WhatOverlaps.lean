import Arche.Lessons.First.W9Counting.Exactly
import Mathlib.Data.Rat.Lemmas

set_option autoImplicit false

namespace Arche.Drills.Items.WhatOverlaps

open Finset Arche.Lessons.First.W9Counting.Exactly

/-!
Certificates for the drills of `library/drills/dev.comb.tally.exactly.what-overlaps.yaml`.

From the lesson `Exactly`: for sets `A i ⊆ X`, `common X A I` is the common part of the `A i` with `i ∈ I`
(all of `X` for `I = ∅`), `S X A j` the sum of the sizes of the common parts of `j` sets at a time,
`hits A x` the set of the indices `i` with `x ∈ A i`, and `E X A m` the number of elements that lie in
exactly `m` of the sets.
-/

/-! ### What follows from the sizes? -/

/-- The size of a part of `X`, counted element by element. -/
lemma size_eq {α : Type*} [DecidableEq α] {X A : Finset α} (h : A ⊆ X) :
    (#A : ℤ) = ∑ x ∈ X, if x ∈ A then 1 else 0 := by
  rw [sum_boole, filter_mem_eq_inter, inter_eq_right.2 h]

/-- Drill `dev.comb.tally.exactly.what-overlaps/sing-and-play`. If `25` of `40` people sing, `18` play and
`7` do neither, then `33` do at least one of the two, `10` do both and `23` exactly one. Such classes
exist. -/
theorem sing_and_play :
    (∀ (α : Type*) [DecidableEq α] (X A B : Finset α), A ⊆ X → B ⊆ X → #X = 40 → #A = 25 → #B = 18 →
      #{x ∈ X | x ∉ A ∧ x ∉ B} = 7 →
      #(A ∪ B) = 33 ∧ #(A ∩ B) = 10 ∧ #{x ∈ X | (x ∈ A ∧ x ∉ B) ∨ (x ∈ B ∧ x ∉ A)} = 23) ∧
    (∃ X A B : Finset ℕ, A ⊆ X ∧ B ⊆ X ∧ #X = 40 ∧ #A = 25 ∧ #B = 18 ∧
      #{x ∈ X | x ∉ A ∧ x ∉ B} = 7) := by
  constructor
  · intro α _ X A B hA hB hX a b none
    have out : {x ∈ X | x ∉ A ∧ x ∉ B} = X \ (A ∪ B) := by
      ext x; simp [not_or]
    have one : {x ∈ X | (x ∈ A ∧ x ∉ B) ∨ (x ∈ B ∧ x ∉ A)} = (A ∪ B) \ (A ∩ B) := by
      ext x
      have := @hA x
      have := @hB x
      simp only [mem_filter, mem_sdiff, mem_union, mem_inter]
      tauto
    rw [out, card_sdiff_of_subset (union_subset hA hB)] at none
    rw [one, card_sdiff_of_subset (inter_subset_left.trans subset_union_left)]
    have := card_union_add_card_inter A B
    omega
  · exact ⟨range 40, range 25, Ico 15 33, by decide, by decide, by decide, by decide, by decide,
      by decide⟩

/-- Three sets with `10` elements each, any two with exactly `4` in common. -/
def Fours {α : Type*} [DecidableEq α] (A B C : Finset α) : Prop :=
  #A = 10 ∧ #B = 10 ∧ #C = 10 ∧ #(A ∩ B) = 4 ∧ #(A ∩ C) = 4 ∧ #(B ∩ C) = 4

/-- The sizes that the union of three such sets can have. -/
def unions : Set ℕ := {u | ∃ (α : Type) (_ : DecidableEq α) (A B C : Finset α),
  Fours A B C ∧ #(A ∪ B ∪ C) = u}

/-- Three such sets with `t` elements in all three. The first interval is common
to all three, the next two are shared with one other set each, and the last belongs to one set only. -/
def example3 (t : ℕ) : Fin 3 → Finset ℕ :=
  ![range t ∪ Ico 10 (14 - t) ∪ Ico 20 (24 - t) ∪ Ico 40 (42 + t),
    range t ∪ Ico 10 (14 - t) ∪ Ico 30 (34 - t) ∪ Ico 50 (52 + t),
    range t ∪ Ico 20 (24 - t) ∪ Ico 30 (34 - t) ∪ Ico 60 (62 + t)]

/-- The sizes of all parts of three such sets, from the number of elements in all three. -/
lemma fours_rule {α : Type*} [DecidableEq α] {A B C : Finset α} (h : Fours A B C) :
    #(A ∩ B ∩ C) ≤ 4 ∧ #(A ∪ B ∪ C) = 18 + #(A ∩ B ∩ C) ∧
    (#((A ∩ B) \ C) = 4 - #(A ∩ B ∩ C) ∧ #((A ∩ C) \ B) = 4 - #(A ∩ B ∩ C) ∧
      #((B ∩ C) \ A) = 4 - #(A ∩ B ∩ C)) ∧
    #(A \ (B ∪ C)) = 2 + #(A ∩ B ∩ C) ∧ #(B \ (A ∪ C)) = 2 + #(A ∩ B ∩ C) ∧
      #(C \ (A ∪ B)) = 2 + #(A ∩ B ∩ C) := by
  obtain ⟨a, b, c, ab, ac, bc⟩ := h
  have cut (P Q : Finset α) : #(P ∩ Q) + #(P \ Q) = #P := card_inter_add_card_sdiff P Q
  have two (P Q R : Finset α) : #(P ∩ (Q ∪ R)) + #(P ∩ Q ∩ R) = #(P ∩ Q) + #(P ∩ R) := by
    rw [inter_union_distrib_left, ← card_union_add_card_inter (P ∩ Q), ← inter_inter_distrib_left,
      inter_assoc]
  have e1 : A ∩ C ∩ B = A ∩ B ∩ C := inter_right_comm _ _ _
  have e2 : B ∩ C ∩ A = A ∩ B ∩ C := by rw [inter_comm, inter_assoc]
  have e3 : B ∩ A ∩ C = A ∩ B ∩ C := by rw [inter_comm B A]
  have e4 : C ∩ A ∩ B = A ∩ B ∩ C := by rw [inter_comm C A, e1]
  have h1 := cut (A ∩ B) C
  have h2 := cut (A ∩ C) B
  have h3 := cut (B ∩ C) A
  have h4 := cut A (B ∪ C)
  have h5 := cut B (A ∪ C)
  have h6 := cut C (A ∪ B)
  have k4 := two A B C
  have k5 := two B A C
  have k6 := two C A B
  rw [e1] at h2
  rw [e2] at h3
  rw [e3, inter_comm B A] at k5
  rw [e4, inter_comm C A, inter_comm C B] at k6
  have u1 := card_union_add_card_inter A B
  have u2 := card_union_add_card_inter (A ∪ B) C
  rw [inter_comm (A ∪ B) C] at u2
  omega

/-- Drill `dev.comb.tally.exactly.what-overlaps/possible-unions`. With `t` elements in all three sets, `t`
is at most `4`, the union has `18 + t` elements, `4 - t` elements lie in exactly two given sets and
`2 + t` in only one given set. Every `t` from `0` to `4` occurs. So the possible sizes of the union are
exactly `18, 19, 20, 21, 22`, and of the options these are `1`, `2` and `3`. -/
theorem possible_unions :
    (∀ (α : Type*) [DecidableEq α] (A B C : Finset α), Fours A B C →
      #(A ∩ B ∩ C) ≤ 4 ∧ #(A ∪ B ∪ C) = 18 + #(A ∩ B ∩ C) ∧
      (#((A ∩ B) \ C) = 4 - #(A ∩ B ∩ C) ∧ #((A ∩ C) \ B) = 4 - #(A ∩ B ∩ C) ∧
        #((B ∩ C) \ A) = 4 - #(A ∩ B ∩ C)) ∧
      #(A \ (B ∪ C)) = 2 + #(A ∩ B ∩ C) ∧ #(B \ (A ∪ C)) = 2 + #(A ∩ B ∩ C) ∧
        #(C \ (A ∪ B)) = 2 + #(A ∩ B ∩ C)) ∧
    (∀ t ≤ 4, ∃ A B C : Finset ℕ, Fours A B C ∧ #(A ∩ B ∩ C) = t) ∧
    unions = Set.Icc 18 22 ∧
    (∀ i : Fin 5, (![16, 18, 20, 22, 24] : Fin 5 → ℕ) i ∈ unions ↔ i = 1 ∨ i = 2 ∨ i = 3) := by
  have every : ∀ t ≤ 4, ∃ A B C : Finset ℕ, Fours A B C ∧ #(A ∩ B ∩ C) = t := by
    intro t ht
    refine ⟨example3 t 0, example3 t 1, example3 t 2, ?_⟩
    unfold Fours
    interval_cases t <;> decide +kernel
  have sizes : unions = Set.Icc 18 22 := by
    ext u
    constructor
    · rintro ⟨α, _, A, B, C, h, rfl⟩
      have := fours_rule h
      exact ⟨by omega, by omega⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨A, B, C, h, ht⟩ := every (u - 18) (by omega)
      have := fours_rule h
      exact ⟨ℕ, inferInstance, A, B, C, h, by omega⟩
  refine ⟨fun _ _ _ _ _ => fours_rule, every, sizes, ?_⟩
  rw [sizes]
  intro i
  fin_cases i <;> simp

/-! ### How often is it counted? -/

/-- How often `x` is counted in `S_j`: the number of sets `I` of `j` indices with `x ∈ A_I`. -/
noncomputable def counted {α : Type*} {n : ℕ} (X : Finset α) (A : Fin n → Finset α) (x : α) (j : ℕ) :
    ℕ := by
  classical exact #{I ∈ powersetCard j univ | x ∈ common X A I}

/-- `S_j` is the sum of these numbers over the elements. -/
lemma sum_counted {α : Type*} {n : ℕ} (X : Finset α) (A : Fin n → Finset α) (j : ℕ) :
    ∑ x ∈ X, counted X A x j = S X A j := by
  classical
  simp only [counted, S, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun I _ => ?_
  rw [← card_filter]
  congr 1
  ext x
  simp [common]

/-- An element that lies in `d` of the sets is counted `C(d, j)` times. -/
lemma counted_eq {α : Type*} {n : ℕ} {X : Finset α} (A : Fin n → Finset α) {x : α} (hx : x ∈ X)
    (j : ℕ) : counted X A x j = (#(hits A x)).choose j := by
  classical
  rw [counted, ← card_powersetCard]
  congr 1
  ext I
  simp [common, hits, hx, mem_powersetCard, subset_iff, and_comm]

/-- Drill `dev.comb.tally.exactly.what-overlaps/counted-how-often`. An element that lies in exactly `5` of
`8` subsets is counted `1`, `5`, `10` and `10` times in `S_0`, `S_1`, `S_2` and `S_3`, and `-4` times in
`S_0 - S_1 + S_2 - S_3`. The same holds with any number of sets instead of `8`. Here `S_j` is the sum of
these numbers over all elements. There are such subsets. -/
theorem counted_how_often :
    (∀ (α : Type*) (n : ℕ) (X : Finset α) (A : Fin n → Finset α) (j : ℕ),
      ∑ x ∈ X, counted X A x j = S X A j) ∧
    (∀ (α : Type*) (n : ℕ) (X : Finset α) (A : Fin n → Finset α) (x : α), (∀ i, A i ⊆ X) → x ∈ X →
      #(hits A x) = 5 →
      counted X A x 0 = 1 ∧ counted X A x 1 = 5 ∧ counted X A x 2 = 10 ∧ counted X A x 3 = 10 ∧
      (counted X A x 0 : ℤ) - counted X A x 1 + counted X A x 2 - counted X A x 3 = -4) ∧
    (∃ (X : Finset ℕ) (A : Fin 8 → Finset ℕ) (x : ℕ), (∀ i, A i ⊆ X) ∧ x ∈ X ∧ #(hits A x) = 5) := by
  refine ⟨fun α n X A j => sum_counted X A j, fun α n X A x _ hx h => ?_, ?_⟩
  · simp only [counted_eq A hx, h]
    decide
  · refine ⟨{0}, fun i => if i.val < 5 then {0} else ∅, 0, fun i => ?_, by simp, ?_⟩
    · dsimp only
      split_ifs <;> simp
    · have : hits (fun i : Fin 8 => if i.val < 5 then ({0} : Finset ℕ) else ∅) 0 =
          ({0, 1, 2, 3, 4} : Finset (Fin 8)) := by
        ext i
        fin_cases i <;> simp [hits]
      rw [this]
      decide

/-- In how many of three sets `x` lies. -/
def often {α : Type*} [DecidableEq α] (A B C : Finset α) (x : α) : ℕ :=
  (if x ∈ A then 1 else 0) + (if x ∈ B then 1 else 0) + if x ∈ C then 1 else 0

/-- The four options, as functions of `S_1`, `S_2`, `S_3`. -/
def option (i : Fin 4) (s₁ s₂ s₃ : ℤ) : ℤ :=
  ![s₁ - s₂, s₁ - s₂ + s₃, s₁ - 2 * s₂ + 3 * s₃, s₁ - 2 * s₂ + s₃] i

/-- The value of an option for three sets. -/
def value {α : Type*} [DecidableEq α] (i : Fin 4) (A B C : Finset α) : ℤ :=
  option i (#A + #B + #C) (#(A ∩ B) + #(A ∩ C) + #(B ∩ C)) #(A ∩ B ∩ C)

/-- The four options for any three sets. -/
lemma options_rule {α : Type*} [DecidableEq α] {X A B C : Finset α} (hA : A ⊆ X) (hB : B ⊆ X)
    (hC : C ⊆ X) :
    let e : ℕ → ℤ := fun m => #{x ∈ X | often A B C x = m}
    value 0 A B C = e 1 + e 2 ∧ value 1 A B C = e 1 + e 2 + e 3 ∧ value 2 A B C = e 1 ∧
      value 3 A B C = e 1 - 2 * e 3 := by
  intro e
  have he (m : ℕ) : e m = ∑ x ∈ X, if often A B C x = m then 1 else 0 := (sum_boole _ _).symm
  have hAB := size_eq (inter_subset_left.trans hA : A ∩ B ⊆ X)
  have hAC := size_eq (inter_subset_left.trans hA : A ∩ C ⊆ X)
  have hBC := size_eq (inter_subset_left.trans hB : B ∩ C ⊆ X)
  have hABC := size_eq (inter_subset_right.trans hC : A ∩ B ∩ C ⊆ X)
  -- one element at a time
  have s1 : (#A + #B + #C : ℤ) = e 1 + 2 * e 2 + 3 * e 3 := by
    rw [size_eq hA, size_eq hB, size_eq hC, he, he, he, mul_sum, mul_sum]
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> by_cases c : x ∈ C <;> simp [often, a, b, c]
  have s2 : (#(A ∩ B) + #(A ∩ C) + #(B ∩ C) : ℤ) = e 2 + 3 * e 3 := by
    rw [hAB, hAC, hBC, he, he, mul_sum]
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> by_cases c : x ∈ C <;> simp [often, a, b, c]
  have s3 : (#(A ∩ B ∩ C) : ℤ) = e 3 := by
    rw [hABC, he]
    refine sum_congr rfl fun x _ => ?_
    by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> by_cases c : x ∈ C <;> simp [often, a, b, c]
  simp only [value, s1, s2, s3]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [option] <;> ring

/-- Drill `dev.comb.tally.exactly.what-overlaps/exactly-one-of-three`. Let `e m` be the number of elements
in exactly `m` of the three sets. For all `A, B, C` the options are, in this order, `e 1 + e 2`,
`e 1 + e 2 + e 3`, `e 1` and `e 1 - 2 e 3`. So option `2` is always right. Options `0` and `1` are wrong
as soon as an element lies in exactly two of the sets, and options `1` and `3` as soon as one lies in all
three. An option is right for all sets only if it is option `2`. -/
theorem exactly_one_of_three :
    (∀ (α : Type*) [DecidableEq α] (X A B C : Finset α), A ⊆ X → B ⊆ X → C ⊆ X →
      let e : ℕ → ℤ := fun m => #{x ∈ X | often A B C x = m}
      value 0 A B C = e 1 + e 2 ∧ value 1 A B C = e 1 + e 2 + e 3 ∧ value 2 A B C = e 1 ∧
        value 3 A B C = e 1 - 2 * e 3) ∧
    (∀ i : Fin 4, (∀ X A B C : Finset ℕ, A ⊆ X → B ⊆ X → C ⊆ X →
      value i A B C = #{x ∈ X | often A B C x = 1}) ↔ i = 2) := by
  refine ⟨fun _ _ _ _ _ _ hA hB hC => options_rule hA hB hC, fun i => ⟨fun h => ?_, ?_⟩⟩
  · have two := h {0} {0} {0} ∅ (by simp) (by simp) (by simp)
    have three := h {0} {0} {0} {0} (by simp) (by simp) (by simp)
    revert two three
    fin_cases i <;> decide
  · rintro rfl X A B C hA hB hC
    exact (options_rule hA hB hC).2.2.1

/-- The denominator of `k / n` in lowest terms. -/
lemma den_eq (k n : ℕ) (hn : 0 < n) : ((k : ℚ) / n).den = n / k.gcd n := by
  have := Rat.den_div_eq_of_coprime (a := (k / k.gcd n : ℕ)) (b := (n / k.gcd n : ℕ))
    (by exact_mod_cast Nat.div_pos (Nat.gcd_le_right _ hn) (Nat.gcd_pos_of_pos_right _ hn))
    (by simpa only [Int.natAbs_natCast] using
      Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right k hn))
  have g : ((k.gcd n : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.gcd_pos_of_pos_right k hn).ne'
  have e : (k : ℚ) / n = (((k / k.gcd n : ℕ) : ℤ) : ℚ) / (((n / k.gcd n : ℕ) : ℤ) : ℚ) := by
    rw [Int.cast_natCast, Int.cast_natCast, Nat.cast_div (Nat.gcd_dvd_left _ _) g,
      Nat.cast_div (Nat.gcd_dvd_right _ _) g, div_div_div_cancel_right₀ g]
  rw [e]
  exact_mod_cast this

/-- Drill `dev.comb.tally.exactly.what-overlaps/fractions-in-lowest-terms`. Of the fractions `k / 60` with
`1 ≤ k ≤ 60`, in lowest terms, `16` have the denominator `60`: those where none of `2, 3, 5` divides `k`.
And `8` have the denominator `20`: these are the `m / 20` with `1 ≤ m ≤ 20` where neither `2` nor `5`
divides `m`. The numbers of multiples in the explanation are right. -/
theorem fractions_in_lowest_terms :
    #((Icc 1 60).filter fun k : ℕ => ((k : ℚ) / 60).den = 60) = 16 ∧
    #((Icc 1 60).filter fun k : ℕ => ((k : ℚ) / 60).den = 20) = 8 ∧
    (∀ k ∈ Icc (1 : ℕ) 60, ((k : ℚ) / 60).den = 60 ↔ ¬ 2 ∣ k ∧ ¬ 3 ∣ k ∧ ¬ 5 ∣ k) ∧
    (∀ k ∈ Icc (1 : ℕ) 60, ((k : ℚ) / 60).den = 20 ↔
      ∃ m ∈ Icc (1 : ℕ) 20, (k : ℚ) / 60 = m / 20 ∧ ¬ 2 ∣ m ∧ ¬ 5 ∣ m) ∧
    (let multiples : ℕ → ℕ → ℕ := fun n d => #{k ∈ Icc 1 n | d ∣ k};
      (multiples 60 2 = 30 ∧ multiples 60 3 = 20 ∧ multiples 60 5 = 12 ∧ multiples 60 6 = 10 ∧
        multiples 60 10 = 6 ∧ multiples 60 15 = 4 ∧ multiples 60 30 = 2) ∧
      (multiples 20 2 = 10 ∧ multiples 20 5 = 4 ∧ multiples 20 10 = 2)) ∧
    (60 - (30 + 20 + 12) + (10 + 6 + 4) - 2 : ℤ) = 16 ∧ (20 - (10 + 4) + 2 : ℤ) = 8 := by
  have den (k : ℕ) : ((k : ℚ) / 60).den = 60 / k.gcd 60 := den_eq k 60 (by norm_num)
  have same (k m : ℕ) : (k : ℚ) / 60 = m / 20 ↔ k = 3 * m := by
    rw [div_eq_div_iff (by norm_num) (by norm_num)]
    constructor
    · intro h
      have : k * 20 = m * 60 := by exact_mod_cast h
      omega
    · rintro rfl
      push_cast
      ring
  simp only [den, same]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by norm_num, by norm_num⟩

/-! ### What is certain? -/

/-- A statement `Q` about the number `E_0` is certain if it holds for every set `X` of `100` elements and
every finite family of subsets with `S_1 = 70` and `S_2 = 15`. -/
def Certain (Q : ℕ → Prop) : Prop :=
  ∀ (α : Type) (X : Finset α) (n : ℕ) (A : Fin n → Finset α),
    (∀ i, A i ⊆ X) → #X = 100 → S X A 1 = 70 → S X A 2 = 15 → Q (E X A 0)

/-- `S_j` and `E_m` for subsets of `0, …, 99`, in a form that can be computed. -/
lemma compute {n : ℕ} (A : Fin n → Finset ℕ) :
    (∀ j, S (range 100) A j = ∑ x ∈ range 100, (#{i | x ∈ A i}).choose j) ∧
    ∀ m, E (range 100) A m = #{x ∈ range 100 | #{i | x ∈ A i} = m} := by
  have h (x : ℕ) : hits A x = ({i | x ∈ A i} : Finset (Fin n)) := by
    ext i; simp [hits]
  constructor
  · intro j
    rw [S_eq]
    exact sum_congr rfl fun x _ => by rw [h]
  · intro m
    rw [E]
    congr 1
    ext x
    simp [h]

/-- Drill `dev.comb.tally.exactly.what-overlaps/two-sums-known`. Options `0` and `1` are certain, options
`2` and `3` are not. In the first example `15` elements lie in exactly two of the sets and `40` in exactly
one, and `E_0 = 45`. In the second one element lies in six sets and `64` others in one each, and
`E_0 = 35`. In both the subsets are different from each other. -/
theorem two_sums_known :
    Certain (fun e => 30 ≤ e) ∧ Certain (fun e => e ≤ 45) ∧
    ¬ Certain (fun e => e = 45) ∧ ¬ Certain (fun e => 40 ≤ e) ∧
    (∃ A : Fin 2 → Finset ℕ, Function.Injective A ∧ (∀ i, A i ⊆ range 100) ∧
      S (range 100) A 1 = 70 ∧ S (range 100) A 2 = 15 ∧
      E (range 100) A 2 = 15 ∧ E (range 100) A 1 = 40 ∧ E (range 100) A 0 = 45) ∧
    (∃ A : Fin 6 → Finset ℕ, Function.Injective A ∧ (∀ i, A i ⊆ range 100) ∧
      S (range 100) A 1 = 70 ∧ S (range 100) A 2 = 15 ∧
      E (range 100) A 6 = 1 ∧ E (range 100) A 1 = 64 ∧ E (range 100) A 0 = 35) := by
  have first : ∃ A : Fin 2 → Finset ℕ, Function.Injective A ∧ (∀ i, A i ⊆ range 100) ∧
      S (range 100) A 1 = 70 ∧ S (range 100) A 2 = 15 ∧
      E (range 100) A 2 = 15 ∧ E (range 100) A 1 = 40 ∧ E (range 100) A 0 = 45 := by
    refine ⟨![range 35, Ico 20 55], ?_⟩
    simp only [(compute _).1, (compute _).2]
    decide +kernel
  have second : ∃ A : Fin 6 → Finset ℕ, Function.Injective A ∧ (∀ i, A i ⊆ range 100) ∧
      S (range 100) A 1 = 70 ∧ S (range 100) A 2 = 15 ∧
      E (range 100) A 6 = 1 ∧ E (range 100) A 1 = 64 ∧ E (range 100) A 0 = 35 := by
    refine ⟨fun i => {x ∈ range 65 | x = 0 ∨ x % 6 = i.val}, ?_⟩
    simp only [(compute _).1, (compute _).2]
    decide +kernel
  refine ⟨?_, ?_, ?_, ?_, first, second⟩
  · intro α X n A _ hX h1 _
    obtain ⟨⟨s0, -⟩, -, -, odd⟩ := exactly X A
    have := odd 1 (by decide)
    simp only [sum_range_succ, sum_range_zero, s0, hX, h1] at this
    norm_num at this
    omega
  · intro α X n A _ hX h1 h2
    obtain ⟨⟨s0, -⟩, -, even, -⟩ := exactly X A
    have := even 2 (by decide)
    simp only [sum_range_succ, sum_range_zero, s0, hX, h1, h2] at this
    norm_num at this
    omega
  · intro h
    obtain ⟨A, -, sub, h1, h2, -, -, h0⟩ := second
    have := h ℕ _ 6 A sub (card_range _) h1 h2
    omega
  · intro h
    obtain ⟨A, -, sub, h1, h2, -, -, h0⟩ := second
    have := h ℕ _ 6 A sub (card_range _) h1 h2
    omega

/-! ### Is it such a case? -/

/-- Drill `dev.comb.tally.exactly.what-overlaps/five-letters`. A way is a permutation `p` of `Fin 5`: the
letter `i` gets into the envelope `p i`, and to its address if `p i = i`. Of the `120` ways `44` have no
letter at its address and `45` exactly one. For each letter there are `9` ways in which it is the only
one, as many as there are ways for four letters that are all wrong. The sums of the explanation are
right. -/
theorem five_letters :
    Fintype.card (Equiv.Perm (Fin 5)) = 120 ∧
    #{p : Equiv.Perm (Fin 5) | ∀ i, p i ≠ i} = 44 ∧
    #{p : Equiv.Perm (Fin 5) | #{i | p i = i} = 1} = 45 ∧
    (∀ i, #{p : Equiv.Perm (Fin 5) | ∀ j, p j = j ↔ j = i} = 9) ∧
    #{p : Equiv.Perm (Fin 4) | ∀ i, p i ≠ i} = 9 ∧
    (120 * (1 - 1 + 1 / 2 - 1 / 6 + 1 / 24 - 1 / 120) : ℚ) = 44 ∧
    (24 * (1 / 2 - 1 / 6 + 1 / 24) : ℚ) = 9 ∧ 5 * 9 = 45 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by norm_num, by norm_num, by norm_num⟩

/-- Drill `dev.comb.tally.exactly.what-overlaps/nobody-empty-handed`. A way is a map `f` from the five books
to the three children. Of the `243` ways `150` leave no child without a book, so option `1` is right and
the others are wrong. A given child gets nothing in `32` ways, two given children in `1` way, all three
in none. On the options: `147 = 243 - 3 * 32`, where a way in which one child gets everything is
subtracted twice; in `93` of the `243` ways a child gets nothing; and `540` is the number of ways to choose
first a book `g c` for each child `c` and then the rest, where each result `f` occurs three or four
times. -/
theorem nobody_empty_handed :
    Fintype.card (Fin 5 → Fin 3) = 243 ∧
    #{f : Fin 5 → Fin 3 | ∀ c, ∃ b, f b = c} = 150 ∧
    (∀ i : Fin 4, (![147, 150, 243, 540] : Fin 4 → ℕ) i =
      #{f : Fin 5 → Fin 3 | ∀ c, ∃ b, f b = c} ↔ i = 1) ∧
    (∀ c, #{f : Fin 5 → Fin 3 | ∀ b, f b ≠ c} = 32) ∧
    (∀ c d, c ≠ d → #{f : Fin 5 → Fin 3 | ∀ b, f b ≠ c ∧ f b ≠ d} = 1) ∧
    #{f : Fin 5 → Fin 3 | ∀ c b, f b ≠ c} = 0 ∧
    (243 - 3 * 32 + 3 * 1 = 150 ∧ 243 - 3 * 32 = 147) ∧
    (∀ (f : Fin 5 → Fin 3) (d : Fin 3), (∀ b, f b = d) → #{c | ∀ b, f b ≠ c} = 2) ∧
    #{f : Fin 5 → Fin 3 | ∃ c, ∀ b, f b ≠ c} = 93 ∧
    (∑ f : Fin 5 → Fin 3, #{g : Fin 3 → Fin 5 | ∀ c, f (g c) = c} = 540 ∧
      ∀ f : Fin 5 → Fin 3, (∀ c, ∃ b, f b = c) →
        #{g : Fin 3 → Fin 5 | ∀ c, f (g c) = c} = 3 ∨
        #{g : Fin 3 → Fin 5 | ∀ c, f (g c) = c} = 4) := by
  have right : #{f : Fin 5 → Fin 3 | ∀ c, ∃ b, f b = c} = 150 := by decide +kernel
  refine ⟨by decide +kernel, right, ?_, by decide +kernel, by decide +kernel, by decide +kernel,
    by norm_num, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  rw [right]
  decide

end Arche.Drills.Items.WhatOverlaps
