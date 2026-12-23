import Arche.Lessons.Algorithms.Coins

namespace Arche.Lessons.Algorithms.CoinExamples

open Finset Coins

/-- A payment with three coin values is given by the numbers of coins of each value. -/
lemma three_values {a b c A : ℕ} {m : Multiset ℕ} (hm : Pays {a, b, c} A m) :
    ∃ x y z, m = Multiset.replicate x a + Multiset.replicate y b + Multiset.replicate z c := by
  obtain ⟨h, -⟩ := hm
  induction m using Multiset.induction_on with
  | empty => exact ⟨0, 0, 0, by simp⟩
  | cons v m ih =>
    obtain ⟨x, y, z, rfl⟩ := ih fun w hw => h w (Multiset.mem_cons_of_mem hw)
    have hv := h v (Multiset.mem_cons_self _ _)
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨x + 1, y, z, by simp [Multiset.replicate_succ]⟩
    · exact ⟨x, y + 1, z, by simp [Multiset.replicate_succ]⟩
    · exact ⟨x, y, z + 1, by simp [Multiset.replicate_succ]⟩

/-! ### The values 1, 2, 5 -/

/-- Step 1: in a best payment with the values `1, 2, 5` the numbers of small coins allow
only a value of at most `4`; each case is an exchange that saves a coin. -/
lemma small_coins {A x y z : ℕ}
    (hm : Best {1, 2, 5} A
      (Multiset.replicate x 1 + Multiset.replicate y 2 + Multiset.replicate z 5)) :
    x ≤ 1 ∧ y ≤ 2 ∧ ¬(x = 1 ∧ y = 2) ∧ x + 2 * y ≤ 4 := by
  have part : ∀ {i j}, i ≤ x → j ≤ y →
      Multiset.replicate i 1 + Multiset.replicate j 2 ≤
        Multiset.replicate x 1 + Multiset.replicate y 2 + Multiset.replicate z 5 :=
    fun hi hj => (add_le_add ((Multiset.replicate_le_replicate 1).2 hi)
      ((Multiset.replicate_le_replicate 2).2 hj)).trans (Multiset.le_add_right _ _)
  have h1 : x ≤ 1 := by
    by_contra h
    -- `1 + 1 = 2`
    have := exchange hm (t := {2}) (part (i := 2) (j := 0) (by omega) (by omega))
      (by simp) (by simp)
    simp at this
  have h2 : y ≤ 2 := by
    by_contra h
    -- `2 + 2 + 2 = 5 + 1`
    have := exchange hm (t := {5, 1}) (part (i := 0) (j := 3) (by omega) (by omega))
      (by simp) (by simp)
    simp at this
  have h3 : ¬(x = 1 ∧ y = 2) := by
    rintro ⟨rfl, rfl⟩
    -- `1 + 2 + 2 = 5`
    have := exchange hm (t := {5}) (part (i := 1) (j := 2) le_rfl le_rfl)
      (by simp) (by simp)
    simp at this
  exact ⟨h1, h2, h3, by omega⟩

/-- The greedy rule first takes `⌊A/5⌋` coins of value `5`. -/
lemma greedy_fives (q s : ℕ) :
    greedy {1, 2, 5} (5 * q + s) = Multiset.replicate q 5 + greedy {1, 2, 5} s := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [greedy_take (c := 5) (by simp) (by norm_num) (by omega)
      (by intro x hx _; simp at hx; omega),
      show 5 * (q + 1) + s - 5 = 5 * q + s by omega, ih, Multiset.replicate_succ,
      Multiset.cons_add]

lemma greedy_small : greedy {1, 2, 5} 1 = {1} ∧ greedy {1, 2, 5} 2 = {2} ∧
    greedy {1, 2, 5} 3 = {2, 1} ∧ greedy {1, 2, 5} 4 = {2, 2} := by
  have h1 : greedy {1, 2, 5} 1 = {1} := by
    rw [greedy_take (c := 1) (by simp) (by norm_num) (by norm_num) (by simp), greedy_zero]
    rfl
  have h2 : greedy {1, 2, 5} 2 = {2} := by
    rw [greedy_take (c := 2) (by simp) (by norm_num) (by norm_num) (by simp), greedy_zero]
    rfl
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [greedy_take (c := 2) (by simp) (by norm_num) (by norm_num) (by simp), h1]; rfl
  · rw [greedy_take (c := 2) (by simp) (by norm_num) (by norm_num) (by simp), h2]; rfl

/-- Step 2: a best payment with the values `1, 2, 5` is the greedy one. -/
lemma best_125 {A : ℕ} {m : Multiset ℕ} (hm : Best {1, 2, 5} A m) :
    m = greedy {1, 2, 5} A := by
  obtain ⟨x, y, z, rfl⟩ := three_values hm.1
  obtain ⟨h1, h2, h3, h4⟩ := small_coins hm
  have hA : A = 5 * z + (x + 2 * y) := by
    rw [← hm.1.2]; simp; ring
  obtain ⟨g1, g2, g3, g4⟩ := greedy_small
  rw [hA, greedy_fives, add_comm]
  congr 1
  interval_cases x <;> interval_cases y
  · simp [greedy_zero]
  · simp [g2]
  · simp only [Nat.zero_add, Nat.reduceMul, g4]; rfl
  · simp [g1]
  · simp only [Nat.reduceMul, Nat.reduceAdd, g3]; decide
  · exact absurd ⟨rfl, rfl⟩ h3

/-- With `1, 2, 5` the greedy rule is best for every amount. -/
lemma greedy_125 (A : ℕ) : Best {1, 2, 5} A (greedy {1, 2, 5} A) :=
  (unique_best (by simp) fun _ h => best_125 h).1

/-! ### The values 1, 3, 4 -/

lemma greedy_134 : greedy {1, 3, 4} 6 = {4, 1, 1} := by
  rw [greedy_take (c := 4) (by simp) (by norm_num) (by norm_num) (by simp),
    greedy_take (c := 1) (by simp) (by norm_num) (by norm_num) (by simp),
    greedy_take (c := 1) (by simp) (by norm_num) (by norm_num) (by simp)]
  simp only [Nat.reduceSub, greedy_zero]
  rfl

/-- comb.algorithms.false-greedy.witness. With the values `1, 3, 4` and the amount `6` the
greedy rule takes `4, 1, 1`, while `3 + 3` pays with two coins, and one coin (or none) is
not enough. So the claim is false. With `1, 2, 5`, where `2` does not divide `5`, the greedy
rule is best for every amount. -/
theorem false_greedy :
    (greedy {1, 3, 4} 6 = {4, 1, 1} ∧ (greedy {1, 3, 4} 6).card = 3 ∧
      Best {1, 3, 4} 6 {3, 3} ∧ (∀ m, Pays {1, 3, 4} 6 m → 2 ≤ m.card)) ∧
    (¬ ∀ (r : ℕ) (c : ℕ → ℕ), c 0 = 1 → (∀ i < r, c i < c (i + 1)) →
      ∀ A, Best (system c r) A (greedy (system c r) A)) ∧
    (¬ 2 ∣ 5 ∧ ∀ A, Best {1, 2, 5} A (greedy {1, 2, 5} A)) := by
  have two : ∀ m, Pays {1, 3, 4} 6 m → 2 ≤ m.card := by
    intro m hm
    by_contra h
    have hc : m.card = 0 ∨ m.card = 1 := by omega
    rcases hc with hc | hc
    · have := hm.2
      rw [Multiset.card_eq_zero.1 hc] at this
      simp at this
    · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 hc
      have h1 := hm.1 a (by simp)
      have h2 := hm.2
      simp at h1 h2
      omega
  have pay : Pays {1, 3, 4} 6 {3, 3} := ⟨by simp, by simp⟩
  refine ⟨⟨greedy_134, by rw [greedy_134]; rfl, ⟨pay, two⟩, two⟩, fun h => ?_,
    by norm_num, greedy_125⟩
  let c : ℕ → ℕ := fun i => if i = 0 then 1 else i + 2
  have hs : system c 2 = {1, 3, 4} := by decide
  have h6 := (h 2 c rfl (by decide) 6).2
  rw [hs, greedy_134] at h6
  have := h6 _ pay
  simp at this

/-! ### The values 1, 10, 25 -/

lemma system_ten : system (fun i => 10 ^ i) 1 = {1, 10} := by decide

/-- Up to `24` the coin `25` is never taken. -/
lemma greedy_without (A : ℕ) (hA : A ≤ 24) : greedy {1, 10, 25} A = greedy {1, 10} A := by
  induction A using Nat.strong_induction_on with
  | _ A ih =>
    have hu : usable {1, 10, 25} A = usable {1, 10} A := by
      ext x; simp [usable]; omega
    rw [greedy.eq_def {1, 10, 25}, greedy.eq_def {1, 10}]
    simp only [hu]
    split
    · next h =>
      have := (mem_filter.1 ((usable {1, 10} A).max'_mem h)).2
      rw [ih _ (by omega) (by omega)]
    · rfl

lemma greedy_ones (k : ℕ) (hk : k ≤ 5) :
    greedy {1, 10, 25} k = Multiset.replicate k 1 := by
  induction k with
  | zero => simp [greedy_zero]
  | succ k ih =>
    rw [greedy_take (c := 1) (by simp) (by norm_num) (by omega)
      (by intro x hx _; simp at hx; omega), Nat.add_sub_cancel, ih (by omega),
      Multiset.replicate_succ]

lemma greedy_25 (k : ℕ) (hk : k ≤ 5) :
    greedy {1, 10, 25} (25 + k) = 25 ::ₘ Multiset.replicate k 1 := by
  rw [greedy_take (c := 25) (by simp) (by norm_num) (by omega)
    (by intro x hx _; simp at hx; omega), Nat.add_sub_cancel_left, greedy_ones k hk]

/-- Step 3: with the values `1, 10, 25` the greedy rule is best for every `A ≤ 29`. -/
lemma greedy_best_29 (A : ℕ) (hA : A ≤ 29) :
    Best {1, 10, 25} A (greedy {1, 10, 25} A) := by
  refine ⟨greedy_pays (by simp) A, fun m hm => ?_⟩
  by_cases h24 : A ≤ 24
  · -- only the values `1` and `10` can be used, and `1 ∣ 10`
    have hm' : Pays {1, 10} A m := by
      refine ⟨fun x hx => ?_, hm.2⟩
      have h1 := hm.1 x hx
      have h2 : x ≤ A := hm.2 ▸ Multiset.le_sum_of_mem hx
      simp at h1 ⊢
      omega
    have h := (greedy_best 1 (fun i => 10 ^ i) rfl (by decide) (by decide) A).2.1
    rw [system_ten] at h
    rw [greedy_without A h24]
    exact h m hm'
  · obtain ⟨k, rfl⟩ : ∃ k, A = 25 + k := ⟨A - 25, by omega⟩
    rw [greedy_25 k (by omega)]
    obtain ⟨x, y, z, rfl⟩ := three_values hm
    have hs := hm.2
    simp at hs ⊢
    -- without the coin `25` there are at most two tens, and at least `A - 18` coins
    rcases Nat.eq_zero_or_pos z with rfl | hz
    · have : y ≤ 2 := by omega
      omega
    · omega

/-- Step 4: for `30` the greedy rule needs six coins, and three are enough. -/
lemma thirty : (greedy {1, 10, 25} 30).card = 6 ∧ Pays {1, 10, 25} 30 {10, 10, 10} := by
  refine ⟨?_, by simp, by simp⟩
  rw [greedy_25 5 le_rfl]; simp

/-- x.comb.algorithms.coin-systems.solution. (a) With `1, 2, 5` the greedy rule needs the
smallest possible number of coins for every amount. (b) With `1, 10, 25` the smallest amount
for which it needs more coins than necessary is `30`: it takes `25` and five ones, and
`10 + 10 + 10` is enough. -/
theorem coin_systems :
    (∀ A, Best {1, 2, 5} A (greedy {1, 2, 5} A)) ∧
    IsLeast {A | ∃ m, Pays {1, 10, 25} A m ∧ m.card < (greedy {1, 10, 25} A).card} 30 ∧
    greedy {1, 10, 25} 30 = {25, 1, 1, 1, 1, 1} ∧ Pays {1, 10, 25} 30 {10, 10, 10} := by
  refine ⟨greedy_125, ⟨⟨_, thirty.2, by rw [thirty.1]; simp⟩, ?_⟩, ?_, thirty.2⟩
  · rintro A ⟨m, hm, hlt⟩
    by_contra h
    have := (greedy_best_29 A (by omega)).2 m hm
    omega
  · rw [greedy_25 5 le_rfl]; rfl

end Arche.Lessons.Algorithms.CoinExamples
