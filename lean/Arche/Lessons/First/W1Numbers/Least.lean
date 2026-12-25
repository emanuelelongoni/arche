import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
Least elements, strong induction and descent in the natural numbers, a false induction, and the
amounts that can be paid with threes and fives.
-/

set_option autoImplicit false

namespace Arche.Lessons.First.W1Numbers.Least

/-! ### Strong induction, least elements, descent -/

/-- Step 1. Ordinary induction, applied to "every `m < n` has `P`", gives strong induction. -/
theorem strong_induction (P : ℕ → Prop) (h : ∀ n, (∀ m < n, P m) → P n) : ∀ n, P n := by
  have Q : ∀ n, ∀ m < n, P m := by
    intro n
    induction n with
    | zero => exact fun m hm => absurd hm (Nat.not_lt_zero m)
    | succ n ih =>
      intro m hm
      have hmn : m ≤ n := Nat.le_of_succ_le_succ hm
      rcases Nat.lt_or_eq_of_le hmn with hlt | rfl
      · exact ih m hlt
      · exact h m ih
  exact fun n => h n (Q n)

/-- Step 2. A set without a least element is empty, by strong induction for `n ∉ A`. -/
theorem least_element (A : Set ℕ) (hA : A.Nonempty) : ∃ a ∈ A, ∀ b ∈ A, a ≤ b := by
  by_contra no
  have none : ∀ n, n ∉ A := by
    refine strong_induction (fun n => n ∉ A) fun n hn hnA => no ⟨n, hnA, fun b hb => ?_⟩
    rcases Nat.lt_or_ge b n with hlt | hge
    · exact absurd hb (hn b hlt)
    · exact hge
  obtain ⟨a, ha⟩ := hA
  exact none a ha

/-- Step 3. The members of an endless descending sequence would have a least element. -/
theorem no_descent : ¬ ∃ s : ℕ → ℕ, ∀ k, s (k + 1) < s k := by
  rintro ⟨s, hs⟩
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := least_element (Set.range s) ⟨s 0, 0, rfl⟩
  exact absurd (hk (s (k + 1)) ⟨k + 1, rfl⟩) (Nat.not_le_of_lt (hs k))

/-- **set.numbers.least.proof.** Parts (a), (b) and (c) of set.numbers.least. -/
theorem least_proof :
    -- (a)
    (∀ A : Set ℕ, A.Nonempty → ∃ a ∈ A, ∀ b ∈ A, a ≤ b) ∧
    -- (b)
    (∀ P : ℕ → Prop, (∀ n, (∀ m < n, P m) → P n) → ∀ n, P n) ∧
    -- (c)
    ¬ ∃ s : ℕ → ℕ, ∀ k, s (k + 1) < s k :=
  ⟨least_element, strong_induction, no_descent⟩

/-! ### Any finitely many numbers are equal? -/

/-- The claim for `n`: any `n` natural numbers are equal to each other. -/
def AllEqual (n : ℕ) : Prop := ∀ a : Fin n → ℕ, ∀ i j, a i = a j

/-- The first `n` and the last `n` of `n + 1` places have a common place exactly for `n ≥ 2`. -/
theorem groups_meet_iff (n : ℕ) :
    (Set.range (Fin.castSucc : Fin n → Fin (n + 1)) ∩ Set.range Fin.succ).Nonempty ↔ 2 ≤ n := by
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, ⟨j, hj⟩⟩
    have e := congrArg Fin.val hj
    simp only [Fin.val_succ, Fin.val_castSucc] at e
    omega
  · intro h
    exact ⟨⟨1, by omega⟩, ⟨⟨1, by omega⟩, rfl⟩, ⟨⟨0, by omega⟩, rfl⟩⟩

/-- For `n ≥ 2` the step of the tempting argument is right: compare with a common member. -/
theorem step_right {n : ℕ} (hn : 2 ≤ n) (h : AllEqual n) : AllEqual (n + 1) := by
  intro a
  obtain ⟨c, ⟨p, hp⟩, ⟨q, hq⟩⟩ := (groups_meet_iff n).2 hn
  have key : ∀ i, a i = a c := by
    intro i
    by_cases hi : i.val < n
    · have := h (fun k => a k.castSucc) ⟨i.val, hi⟩ p
      rw [← hp]
      exact this
    · have := h (fun k => a k.succ) ⟨i.val - 1, by omega⟩ q
      have e : (⟨i.val - 1, by omega⟩ : Fin n).succ = i := by
        ext
        simp only [Fin.val_succ]
        omega
      simp only [e] at this
      rw [← hq]
      exact this
  exact fun i j => (key i).trans (key j).symm

/-- The example: `a₁ = 0` and `a₂ = 1`. -/
theorem not_two : ¬ AllEqual 2 := fun h => absurd (h ![0, 1] 0 1) (by decide)

/-- **set.numbers.false-all-equal.witness.** The claim fails at `n = 2`; the step fails from `1`
to `2` and at no other place, and there the two groups have nothing in common. -/
theorem false_all_equal :
    -- the claim is false, by the numbers 0 and 1
    (¬ ∀ n, 1 ≤ n → AllEqual n) ∧ (![0, 1] : Fin 2 → ℕ) 0 ≠ ![0, 1] 1 ∧
    -- the start of the induction is right
    AllEqual 1 ∧
    -- the two groups have a common member exactly for n ≥ 2, and then the step is right
    (∀ n, (Set.range (Fin.castSucc : Fin n → Fin (n + 1)) ∩ Set.range Fin.succ).Nonempty ↔ 2 ≤ n) ∧
    (∀ n, 2 ≤ n → AllEqual n → AllEqual (n + 1)) ∧
    -- the step from 1 to 2 fails
    ¬ (AllEqual 1 → AllEqual 2) ∧
    -- if any two numbers were equal, then any n numbers would be
    (AllEqual 2 → ∀ n, AllEqual n) := by
  have one : AllEqual 1 := fun a i j => congrArg a (Subsingleton.elim i j)
  exact ⟨fun h => not_two (h 2 (by decide)), by decide, one, groups_meet_iff,
    fun _ => step_right, fun h => not_two (h one), fun h _ a i j => h ![a i, a j] 0 1⟩

/-! ### Threes and fives -/

/-- `n` is payable: `n = 3a + 5b` with natural numbers `a`, `b`. -/
def Payable (n : ℕ) : Prop := ∃ a b : ℕ, n = 3 * a + 5 * b

/-- One more coin of three. -/
theorem payable_add_three {n : ℕ} (h : Payable n) : Payable (n + 3) := by
  obtain ⟨a, b, rfl⟩ := h
  exact ⟨a + 1, b, by ring⟩

/-- The step of the induction, for `n ≥ 11`. -/
theorem payable_step {n : ℕ} (hn : 11 ≤ n) (h : ∀ m, 8 ≤ m → m < n → Payable m) : Payable n := by
  have := payable_add_three (h (n - 3) (by omega) (by omega))
  rwa [Nat.sub_add_cancel (by omega)] at this

/-- Step 1. Every `n ≥ 8` is payable. -/
theorem payable_from_eight : ∀ n, 8 ≤ n → Payable n := by
  refine strong_induction (fun n => 8 ≤ n → Payable n) fun n ih hn => ?_
  by_cases h : 11 ≤ n
  · exact payable_step h fun m hm hlt => ih m hlt hm
  · obtain rfl | rfl | rfl : n = 8 ∨ n = 9 ∨ n = 10 := by omega
    · exact ⟨1, 1, rfl⟩
    · exact ⟨3, 0, rfl⟩
    · exact ⟨0, 2, rfl⟩

/-- Step 2. Exactly 1, 2, 4 and 7 are not payable. -/
theorem not_payable_iff (n : ℕ) : ¬ Payable n ↔ n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 7 := by
  constructor
  · intro h
    have h8 : n < 8 := by
      by_contra h8
      exact h (payable_from_eight n (by omega))
    have h0 : n ≠ 0 := by rintro rfl; exact h ⟨0, 0, rfl⟩
    have h3 : n ≠ 3 := by rintro rfl; exact h ⟨1, 0, rfl⟩
    have h5 : n ≠ 5 := by rintro rfl; exact h ⟨0, 1, rfl⟩
    have h6 : n ≠ 6 := by rintro rfl; exact h ⟨2, 0, rfl⟩
    omega
  · rintro hn ⟨a, b, e⟩
    have hb : b = 0 ∨ b = 1 := by omega
    rcases hb with rfl | rfl <;> omega

/-- **x.set.numbers.stamps.solution.** Parts (a), (b) and (c). -/
theorem stamps_solution :
    -- (a)
    (∀ n, 8 ≤ n → Payable n) ∧
    -- (b)
    (∀ n, ¬ Payable n ↔ n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 7) ∧
    -- (c) for n ≥ 8 the assumption covers n - 3 except in the cases 8, 9, 10
    (∀ n, 8 ≤ n → (¬ 8 ≤ n - 3 ↔ n = 8 ∨ n = 9 ∨ n = 10)) ∧
    -- (c) in all other cases the step is right
    (∀ n, 11 ≤ n → (∀ m, 8 ≤ m → m < n → Payable m) → Payable n) ∧
    -- (c) the omission is not harmless: from 7 on the step is right in the same way,
    -- with the cases 7, 8, 9 missing, and the conclusion is false
    (∀ n, 7 ≤ n - 3 → (∀ m, 7 ≤ m → m < n → Payable m) → Payable n) ∧
    ¬ ∀ n, 7 ≤ n → Payable n := by
  refine ⟨payable_from_eight, not_payable_iff, fun n hn => by omega, fun n => payable_step, ?_,
    fun h => (not_payable_iff 7).2 (by decide) (h 7 le_rfl)⟩
  intro n hn h
  have := payable_add_three (h (n - 3) hn (by omega))
  rwa [Nat.sub_add_cancel (by omega)] at this

end Arche.Lessons.First.W1Numbers.Least
