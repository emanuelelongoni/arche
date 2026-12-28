import Arche.Lessons.Next.N12Chance.Waiting
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Analysis.Real.OfDigits

/-!
# Every chance from one fair coin
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Chance.OneCoin
open Finset Waiting
open scoped ENNReal

/-! ## Part (a). Heads and the digit `1` are both `true`; the index `k` stands for toss `k + 1`. -/

variable (b : ℕ → Bool)

/-- The words of `k + 1` tosses for which the procedure stops with the last toss: it is the first one
that differs from the digit. -/
def stops (k : ℕ) : Finset (Fin (k + 1) → Bool) :=
  univ.filter fun c => (∀ j : Fin (k + 1), j.val < k → c j = b j) ∧ c (Fin.last k) ≠ b k

/-- Every `p` has such digits, so the hypothesis on them can be met. -/
theorem exists_digits (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∃ b : ℕ → Bool, HasSum (fun k => (if b k then 1 else 0) * (1 / 2 : ℝ) ^ (k + 1)) p := by
  obtain ⟨d, -, rfl⟩ := Real.ofDigits_SurjOn (b := 2) (by norm_num) hp
  refine ⟨fun k => d k = 1, ?_⟩
  have e : (fun k => (if decide (d k = 1) = true then 1 else 0) * (1 / 2 : ℝ) ^ (k + 1)) =
      Real.ofDigitsTerm d := by
    funext k
    rcases Fin.exists_fin_two.mp ⟨d k, rfl⟩ with h | h <;> simp [Real.ofDigitsTerm, h]
  rw [e]
  exact Real.summable_ofDigitsTerm.hasSum

/-- Step 1. There is exactly one such word. -/
theorem one_word (k : ℕ) :
    stops b k = {fun j : Fin (k + 1) => if j.val < k then b j else !b k} := by
  ext c
  simp only [stops, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨same, last⟩
    funext j
    split
    · next h => exact same j h
    · next h =>
      have : j = Fin.last k := Fin.ext (by have := j.isLt; simp; omega)
      rw [this]
      exact Bool.eq_not.mpr last
  · rintro rfl
    exact ⟨fun j h => by simp [h], by simp⟩

/-- The chance of a stop at toss `k + 1`, among equally likely words. -/
def stopChance (k : ℕ) : ℝ≥0∞ := (stops b k).card / 2 ^ (k + 1)

theorem stopChance_eq (k : ℕ) : stopChance b k = 2⁻¹ ^ (k + 1) := by
  rw [stopChance, one_word, card_singleton, Nat.cast_one, one_div, ENNReal.inv_pow]

/-- The ends of the procedure. No weight is left for a procedure without an end. -/
def ends : Space ℕ where
  w := stopChance b
  total := by simpa [stopChance_eq] using halves 0

/-- Step 2. The answer after a stop at toss `k + 1` is yes exactly if the digit is `1`. -/
theorem yes (p : ℝ) (digits : HasSum (fun k => (if b k then 1 else 0) * (1 / 2 : ℝ) ^ (k + 1)) p) :
    P (ends b) {k | b k = true} = ENNReal.ofReal p := by
  rw [← digits.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) digits.summable]
  refine tsum_congr fun k => ?_
  have half : ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) = 2⁻¹ ^ (k + 1) := by
    rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  by_cases h : b k = true
  · simp only [h, Set.indicator_apply, Set.mem_ofPred_eq, ite_true, one_mul, half]
    exact stopChance_eq b k
  · simp [h]

theorem at_least (n : ℕ) : P (ends b) {k | n + 1 ≤ k + 1} = 2⁻¹ ^ n := by
  rw [← halves n, ← sum_from (fun k => 2⁻¹ ^ (k + 1)) n]
  exact tsum_congr fun k => by simp [Set.indicator_apply, ends, stopChance_eq]

/-- Step 3. The mean number of tosses. -/
theorem two_tosses : mean (ends b) (fun k => ((k + 1 : ℕ) : ℝ≥0∞)) = 2 := by
  rw [(tail_sum (ends b) fun k => k + 1).1]
  simp_rw [at_least]
  rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]

/-! ## Part (b) -/

/-- A procedure that always comes to an end: it answers, or tosses the coin and goes on according to
the result. -/
inductive Proc (α : Type) : Type
  | done (a : α) : Proc α
  | toss (next : Bool → Proc α) : Proc α

namespace Proc
variable {α : Type}

/-- The largest possible number of tosses. -/
def depth : Proc α → ℕ
  | done _ => 0
  | toss next => max (next true).depth (next false).depth + 1

open Classical in
/-- The chance that the answer lies in `A`. -/
def chance (A : Set α) : Proc α → ℝ
  | done a => if a ∈ A then 1 else 0
  | toss next => ((next true).chance A + (next false).chance A) / 2

/-- The answer for a long enough word of tosses. Tosses after the end do not change it. -/
def run : Proc α → List Bool → α
  | done a, _ => a
  | toss next, [] => (next true).run []
  | toss next, x :: w => (next x).run w

/-- The tosses that the procedure uses are a beginning of the word: `n ≥ depth` tosses settle it, and
the chance is counted by equally likely words. -/
theorem chance_eq (A : Set α) (t : Proc α) : ∀ n, t.depth ≤ n →
    t.chance A = (Nat.card {w : Fin n → Bool // t.run (List.ofFn w) ∈ A} : ℝ) / 2 ^ n := by
  classical
  have card (n : ℕ) (Q : (Fin n → Bool) → Prop) :
      (Nat.card {w // Q w} : ℝ) = ∑ w, if Q w then 1 else 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
    push_cast
    rfl
  simp_rw [card]
  induction t with
  | done a =>
    intro n _
    by_cases h : a ∈ A <;> simp [chance, run, h]
  | toss next ih =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by rw [depth] at hn; omega⟩
    rw [depth] at hn
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool, chance, ih true n (by omega), ih false n (by omega)]
    simp only [Fin.consEquiv_apply, List.ofFn_cons, run]
    field_simp
    ring

end Proc

theorem three_not_dvd (n a : ℕ) : 3 * a ≠ 2 ^ n := fun h =>
  absurd (Nat.prime_three.dvd_of_dvd_pow (Dvd.intro a h)) (by norm_num)

/-- Step 4. -/
theorem bounded (n : ℕ) (t : Proc Bool) (ht : t.depth ≤ n) :
    (∃ a : ℕ, t.chance {true} = a / 2 ^ n) ∧ t.chance {true} ≠ 1 / 3 := by
  have e := t.chance_eq {true} n ht
  refine ⟨⟨_, e⟩, fun h => ?_⟩
  rw [e, div_eq_div_iff (by positivity) (by norm_num), one_mul, mul_comm] at h
  exact three_not_dvd n _ (by exact_mod_cast h)

/-- `prob.chance.one-coin.proof`. -/
theorem one_coin :
    (∀ p ∈ Set.Icc (0 : ℝ) 1, ∃ b : ℕ → Bool,
      HasSum (fun k => (if b k then 1 else 0) * (1 / 2 : ℝ) ^ (k + 1)) p) ∧
    (∀ (p : ℝ) (b : ℕ → Bool), p ∈ Set.Icc (0 : ℝ) 1 →
      HasSum (fun k => (if b k then 1 else 0) * (1 / 2 : ℝ) ^ (k + 1)) p →
      (∀ k, stopChance b k = 2⁻¹ ^ (k + 1)) ∧
      P (ends b) {k | b k = true} = ENNReal.ofReal p ∧
      mean (ends b) (fun k => ((k + 1 : ℕ) : ℝ≥0∞)) = 2) ∧
    ∀ (n : ℕ) (t : Proc Bool), t.depth ≤ n →
      (∃ a : ℕ, t.chance {true} = a / 2 ^ n) ∧ t.chance {true} ≠ 1 / 3 :=
  ⟨exists_digits, fun p b _ h => ⟨stopChance_eq b, yes b p h, two_tosses b⟩, bounded⟩

end Arche.Lessons.Next.N12Chance.OneCoin
