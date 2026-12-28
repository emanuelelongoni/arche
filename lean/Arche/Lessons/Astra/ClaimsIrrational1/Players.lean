import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.ClaimsIrrational1.Players

open Filter Topology Real

/-- The last place of block k. Block zero is the integer part. -/
def last (k : ℕ) := (k+1).factorial - 1

lemma enough (k : ℕ) : k ≤ last k := by
  unfold last
  have := (k+1).self_le_factorial
  omega

lemma jump (k : ℕ) : last k * (k+2) ≤ last (k+1) := by
  unfold last
  rw [Nat.factorial_succ (k+1), mul_comm]
  have := (k+1).factorial_pos
  rw [Nat.mul_sub, Nat.mul_one]
  omega

lemma increasing (k : ℕ) : last k ≤ last (k+1) :=
  le_trans (Nat.le_mul_of_pos_right _ (by omega)) (jump k)

def cut (k : ℕ) : ℝ := ⌊√2 * 10^last k⌋ / (10:ℝ)^last k

lemma cut_bounds (k : ℕ) :
    cut k ≤ √2 ∧ √2 - cut k < 1/(10:ℝ)^last k := by
  rw [cut, div_le_iff₀ (by positivity), sub_lt_iff_lt_add,
    ← add_div, lt_div_iff₀ (by positivity), add_comm]
  exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

lemma promote (k : ℕ) {x : ℝ} (h : ∃ a : ℤ, x * 10^last k = a) :
    ∃ a : ℤ, x * 10^last (k+1) = a := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a * 10^(last (k+1) - last k), ?_⟩
  push_cast
  rw [← ha, mul_assoc, ← pow_add, Nat.add_sub_of_le (increasing k)]

lemma whole (k : ℕ) : ∃ a : ℤ, cut k * 10^last k = a :=
  ⟨_, div_mul_cancel₀ _ (by positivity)⟩

lemma rise (k : ℕ) : cut k ≤ cut (k+1) := by
  obtain ⟨a,ha⟩ := promote k (whole k)
  unfold cut at ha ⊢
  rw [le_div_iff₀ (by positivity), ha, Int.cast_le, Int.le_floor]
  exact ha.ge.trans (mul_le_mul_of_nonneg_right (cut_bounds k).1 (by positivity))

/-- True gives u, false gives v. The increment for a block is the
difference of the two decimal truncations at its boundaries. -/
def part (b : Bool) : ℕ → ℝ
  | 0 => if b then 1 else 0
  | k+1 => part b k + if decide (Odd (k+1)) = b then cut (k+1) - cut k else 0

lemma up (b : Bool) : Monotone (part b) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [part]
  split <;> linarith [rise k]

lemma split_sum (k : ℕ) : part true k + part false k = cut k := by
  induction k with
  | zero =>
    have hf : ⌊√2⌋ = 1 := Int.floor_eq_iff.mpr (by
      norm_num
      constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2])
    norm_num [cut, last, part, hf]
  | succ k ih =>
    rw [part, part]
    cases decide (Odd (k+1)) <;> simp <;> linarith

lemma bounded (b : Bool) : BddAbove (Set.range (part b)) := by
  refine ⟨√2, ?_⟩
  rintro _ ⟨k,rfl⟩
  have hl (c : Bool) : 0 ≤ part c k :=
    le_trans (by cases c <;> simp [part]) (up c (Nat.zero_le k))
  cases b <;> linarith [(cut_bounds k).1, split_sum k, hl true, hl false]

def player (b : Bool) : ℝ := ⨆ k, part b k

lemma total : player true + player false = √2 := by
  have ht (b : Bool) : Tendsto (part b) atTop (𝓝 (player b)) :=
    tendsto_atTop_ciSup (up b) (bounded b)
  have hl : Tendsto (fun k => 1/(10:ℝ)^last k) atTop (𝓝 0) :=
    (tendsto_one_div_pow_atTop_nhds_zero_of_one_lt (by norm_num : (1:ℝ) < 10)).comp
      (tendsto_atTop_mono enough tendsto_id)
  apply tendsto_nhds_unique ((ht true).add (ht false))
  simpa only [split_sum, sub_zero] using
    (tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds.sub hl)
      (tendsto_const_nhds (x := √2)) (fun k => show √2 - 1/(10:ℝ)^last k ≤ cut k by
        linarith [(cut_bounds k).2]) (fun k => (cut_bounds k).1))

#check IsAlgebraic.of_pow
#check isAlgebraic_algebraMap
#check IsAlgebraic.intCast
#check transcendental_iff_not_isAlgebraic
#check Transcendental.of_restrictScalars
