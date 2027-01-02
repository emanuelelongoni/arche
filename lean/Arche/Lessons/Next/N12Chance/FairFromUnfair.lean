import Arche.Lessons.Next.N12Chance.Waiting

/-!
# A fair coin from an unfair one

Heads is `true`. The result `1` is `true` as well.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Chance.FairFromUnfair
open Finset Waiting
open scoped ENNReal

/-! ## The procedure and its ends -/

/-- The procedure stops after the word `w` with the result `r`: the last round is `r, !r`, and in
the rounds before it the two tosses agree. -/
inductive Stops : List Bool → Bool → Prop
  | last (r : Bool) : Stops [r, !r] r
  | again (a : Bool) (w : List Bool) (r : Bool) : Stops w r → Stops (a :: a :: w) r

/-- The word with the equal rounds `l` and the result `r`. -/
def word : List Bool → Bool → List Bool
  | [], r => [r, !r]
  | a :: l, r => a :: a :: word l r

theorem stops_iff (w : List Bool) (r : Bool) : Stops w r ↔ ∃ l, w = word l r := by
  constructor
  · intro h
    induction h with
    | last r => exact ⟨[], rfl⟩
    | again a w r _ ih =>
      obtain ⟨l, rfl⟩ := ih
      exact ⟨a :: l, rfl⟩
  · rintro ⟨l, rfl⟩
    induction l with
    | nil => exact Stops.last r
    | cons a l ih => exact Stops.again a _ r ih

theorem word_injective : ∀ (l l' : List Bool) (r r' : Bool), word l r = word l' r' → l = l' ∧ r = r'
  | [], [], r, r', h => by simpa [word] using h
  | [], a :: l', r, r', h => by simp [word] at h; grind
  | a :: l, [], r, r', h => by simp [word] at h; grind
  | a :: l, a' :: l', r, r', h => by
    simp only [word, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := word_injective l l' r r' h.2.2
    exact ⟨by rw [h.1], rfl⟩

theorem word_length (l : List Bool) (r : Bool) : (word l r).length = 2 * (l.length + 1) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [word, List.length_cons, ih]; ring

/-- The probability `p ^ h * q ^ t` of a word with `h` heads and `t` tails. -/
def wt (p : ℝ) (w : List Bool) : ℝ := p ^ w.count true * (1 - p) ^ w.count false

variable {p : ℝ} (h0 : 0 < p) (h1 : p < 1)

/-- The probability that both tosses of a round are `a`. -/
def pair (p : ℝ) (a : Bool) : ℝ≥0∞ := ENNReal.ofReal (if a then p ^ 2 else (1 - p) ^ 2)

/-- The probability of a round with a given result, `pq`. -/
def D (p : ℝ) : ℝ≥0∞ := ENNReal.ofReal (p * (1 - p))

/-- The probability `r = p² + q²` that the tosses of a round agree. -/
def R (p : ℝ) : ℝ≥0∞ := ENNReal.ofReal (p ^ 2 + (1 - p) ^ 2)

theorem wt_word (l : List Bool) (r : Bool) :
    ENNReal.ofReal (wt p (word l r)) = (l.map (pair p)).prod * D p := by
  induction l with
  | nil => cases r <;> simp [word, wt, D]
  | cons a l ih =>
    have : wt p (word (a :: l) r) = (if a then p ^ 2 else (1 - p) ^ 2) * wt p (word l r) := by
      cases a <;> simp [word, wt] <;> ring
    rw [this, ENNReal.ofReal_mul (by split <;> positivity), ih, List.map_cons, List.prod_cons,
      mul_assoc]
    rfl

theorem pair_sum : ∑ a, pair p a = R p := by
  rw [Fintype.sum_bool, pair, pair, ← ENNReal.ofReal_add (by simp; positivity) (by simp; positivity)]
  simp [R]

include h0 h1

theorem D_ne : D p ≠ 0 ∧ D p ≠ ∞ :=
  ⟨by simpa [D] using mul_pos h0 (sub_pos.mpr h1), ENNReal.ofReal_ne_top⟩

theorem one_sub : 1 - R p = 2 * D p := by
  rw [R, D, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity),
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

theorem geometric : ∑' m, R p ^ m = (2 * D p)⁻¹ := by
  rw [ENNReal.tsum_geometric, one_sub h0 h1]

theorem two_D : (2 * D p)⁻¹ * (2 * D p) = 1 :=
  ENNReal.inv_mul_cancel (mul_ne_zero (by simp) (D_ne h0 h1).1)
    (ENNReal.mul_ne_top (by simp) (D_ne h0 h1).2)

omit h0 h1 in
/-- Adding over all words for the equal rounds. -/
theorem collect (g : ℕ → ℝ≥0∞) (r : Bool) :
    ∑' l, ENNReal.ofReal (wt p (word l r)) * g l.length = ∑' m, R p ^ m * (D p * g m) := by
  simp_rw [wt_word, mul_assoc]
  rw [sum_words (pair p) fun m => D p * g m, pair_sum]

theorem each : ∑' l, ENNReal.ofReal (wt p (word l true)) = 2⁻¹ ∧
    ∑' l, ENNReal.ofReal (wt p (word l false)) = 2⁻¹ := by
  have (r : Bool) : ∑' l, ENNReal.ofReal (wt p (word l r)) = 2⁻¹ := by
    have := collect (p := p) (fun _ => 1) r
    simp only [mul_one] at this
    rw [this, ENNReal.tsum_mul_right, geometric h0 h1, ENNReal.mul_inv (by simp) (by simp),
      mul_assoc, ENNReal.inv_mul_cancel (D_ne h0 h1).1 (D_ne h0 h1).2, mul_one]
  exact ⟨this true, this false⟩

/-- The possible ends, each with the probability of its word. -/
def ends : Space (List Bool × Bool) where
  w e := ENNReal.ofReal (wt p (word e.1 e.2))
  total := by
    rw [tsum_prod (f := fun l r => ENNReal.ofReal (wt p (word l r)))]
    simp_rw [tsum_fintype, Fintype.sum_bool]
    rw [tsum_add, (each h0 h1).1, (each h0 h1).2, ENNReal.inv_two_add_inv_two]

/-- Step 1. -/
theorem result (r : Bool) : P (ends h0 h1) {e | e.2 = r} = 2⁻¹ := by
  have : P (ends h0 h1) {e | e.2 = r} =
      ∑' e : List Bool × Bool, if e.2 = r then ENNReal.ofReal (wt p (word e.1 e.2)) else 0 :=
    tsum_congr fun e => by simp [Set.indicator_apply, ends]
  rw [this, tsum_prod (f := fun l s => if s = r then ENNReal.ofReal (wt p (word l s)) else 0)]
  simp_rw [tsum_fintype, sum_ite_eq', mem_univ, ite_true]
  cases r
  · exact (each h0 h1).2
  · exact (each h0 h1).1

/-- More than `m` rounds are needed with the probability `r ^ m`. -/
theorem more (m : ℕ) : P (ends h0 h1) {e | m + 1 ≤ e.1.length + 1} = R p ^ m := by
  have : P (ends h0 h1) {e | m + 1 ≤ e.1.length + 1} =
      ∑' e : List Bool × Bool, ENNReal.ofReal (wt p (word e.1 e.2)) *
        (if m ≤ e.1.length then 1 else 0) :=
    tsum_congr fun e => by simp [Set.indicator_apply, ends]
  rw [this, tsum_prod (f := fun l s => ENNReal.ofReal (wt p (word l s)) *
    (if m ≤ l.length then 1 else 0))]
  simp_rw [tsum_fintype, Fintype.sum_bool]
  rw [tsum_add, collect (fun k => if m ≤ k then 1 else 0),
    collect (fun k => if m ≤ k then 1 else 0), ← two_mul]
  have (k : ℕ) : R p ^ k * (D p * if m ≤ k then 1 else 0) =
      if m ≤ k then R p ^ k * D p else 0 := by split <;> simp
  simp_rw [this]
  rw [sum_from (fun k => R p ^ k * D p)]
  simp_rw [pow_add, mul_assoc]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, geometric h0 h1]
  calc 2 * (R p ^ m * ((2 * D p)⁻¹ * D p)) = R p ^ m * ((2 * D p)⁻¹ * (2 * D p)) := by ring
    _ = _ := by rw [two_D h0 h1, mul_one]

theorem rounds : mean (ends h0 h1) (fun e => ((e.1.length + 1 : ℕ) : ℝ≥0∞)) = (2 * D p)⁻¹ := by
  rw [(tail_sum (ends h0 h1) fun e => e.1.length + 1).1]
  simp_rw [more]
  exact geometric h0 h1

/-- Step 2. -/
theorem tosses : mean (ends h0 h1) (fun e => ((word e.1 e.2).length : ℝ≥0∞)) =
    ENNReal.ofReal (1 / (p * (1 - p))) := by
  have : mean (ends h0 h1) (fun e => ((word e.1 e.2).length : ℝ≥0∞)) =
      2 * mean (ends h0 h1) (fun e => ((e.1.length + 1 : ℕ) : ℝ≥0∞)) := by
    simp_rw [mean, word_length]
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun e => ?_
    push_cast
    ring
  rw [this, rounds, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_mul, D, one_div,
    ENNReal.ofReal_inv_of_pos (mul_pos h0 (sub_pos.mpr h1))]

theorem least : 4 ≤ 1 / (p * (1 - p)) ∧ (1 / (p * (1 - p)) = 4 ↔ p = 1 / 2) := by
  have pos : 0 < p * (1 - p) := mul_pos h0 (sub_pos.mpr h1)
  have key : 4 * (p * (1 - p)) = 1 - (p - (1 - p)) ^ 2 := by ring
  constructor
  · rw [le_div_iff₀ pos, key]
    linarith [sq_nonneg (p - (1 - p))]
  · rw [div_eq_iff pos.ne', key]
    constructor
    · intro h
      have : (p - (1 - p)) ^ 2 = 0 := by linarith
      have := pow_eq_zero_iff (two_ne_zero) |>.mp this
      linarith
    · rintro rfl
      norm_num

omit h0 h1 in
/-- `prob.chance.fair-from-unfair.proof`. The ends are exactly the words after which the procedure
stops, and different ends have different words. -/
theorem fair_from_unfair (p : ℝ) (h0 : 0 < p) (h1 : p < 1) :
    ((∀ w r, Stops w r ↔ ∃ l, w = word l r) ∧
      ∀ l l' r r', word l r = word l' r' → l = l' ∧ r = r') ∧
    (∑' e : List Bool × Bool, ENNReal.ofReal (wt p (word e.1 e.2)) = 1 ∧
      P (ends h0 h1) {e | e.2 = true} = 2⁻¹ ∧ P (ends h0 h1) {e | e.2 = false} = 2⁻¹) ∧
    mean (ends h0 h1) (fun e => ((word e.1 e.2).length : ℝ≥0∞)) =
      ENNReal.ofReal (1 / (p * (1 - p))) ∧
    4 ≤ 1 / (p * (1 - p)) ∧ (1 / (p * (1 - p)) = 4 ↔ p = 1 / 2) :=
  ⟨⟨stops_iff, word_injective⟩, ⟨(ends h0 h1).total, result h0 h1 true, result h0 h1 false⟩,
    tosses h0 h1, least h0 h1⟩

end Arche.Lessons.Next.N12Chance.FairFromUnfair
