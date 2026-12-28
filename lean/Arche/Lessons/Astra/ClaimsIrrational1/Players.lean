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
  rw [show k+1+1 = k+2 by rfl]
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
      norm_num)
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
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1:ℝ) < 10)).comp (tendsto_atTop_mono enough tendsto_id))
  apply tendsto_nhds_unique ((ht true).add (ht false))
  simp only [split_sum]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto (fun k => √2 - 1/(10:ℝ)^last k) atTop (𝓝 (√2)) by
      simpa using (tendsto_const_nhds (x := √2)).sub hl) tendsto_const_nhds
    (fun k => by linarith [(cut_bounds k).2]) (fun k => (cut_bounds k).1)

lemma integral (b : Bool) (k : ℕ) : ∃ a : ℤ, part b k * 10^last k = a := by
  induction k with
  | zero => cases b <;> [exact ⟨0, by simp [part]⟩; exact ⟨1, by simp [part,last]⟩]
  | succ k ih =>
    obtain ⟨a, ha⟩ := promote k ih
    obtain ⟨u, hu⟩ := whole (k+1)
    obtain ⟨v, hv⟩ := promote k (whole k)
    rw [part]
    split
    · exact ⟨a + (u-v), by push_cast; rw [add_mul, sub_mul, ha, hu, hv]⟩
    · exact ⟨a, by rwa [add_zero]⟩

lemma tail (b : Bool) (k : ℕ) :
    |player b - part b k| < 1/(10:ℝ)^last k := by
  have h (c : Bool) : part c k ≤ player c := le_ciSup (bounded c) k
  rw [abs_of_nonneg (sub_nonneg.mpr (h b))]
  cases b <;> linarith [total, split_sum k, h true, h false, (cut_bounds k).2]

lemma quick (b : Bool) (hi : Irrational (player b)) : Liouville (player b) := by
  intro n
  obtain ⟨k, hk, ho⟩ : ∃ k : ℕ, n+1 ≤ k ∧ decide (Odd (k+1)) ≠ b := by
    cases b
    · exact ⟨2*(n+1), by omega, by simp⟩
    · exact ⟨2*(n+1)+1, by omega, by simp [Nat.odd_iff]; omega⟩
  obtain ⟨a, ha⟩ := integral b k
  have he : part b (k+1) = (a : ℝ)/((10^last k : ℤ) : ℝ) := by
    simp only [part, ho, ↓reduceIte, add_zero]
    push_cast
    exact (eq_div_iff (by positivity)).mpr ha
  have hl : 0 < last k := by have := enough k; omega
  refine ⟨a, 10^last k, one_lt_pow₀ (by norm_num) hl.ne', ?_, ?_⟩
  · intro hh
    exact hi ⟨(a:ℚ)/((10^last k : ℤ) : ℚ), by push_cast at *; exact hh.symm⟩
  rw [← he]
  apply (tail b (k+1)).trans_le
  push_cast
  rw [← pow_mul]
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_right₀ (by norm_num) ((Nat.mul_le_mul_left _ (by omega : n ≤ k+2)).trans (jump k))

lemma rational (b : Bool) (ha : IsAlgebraic ℚ (player b)) : ∃ q : ℚ, (q:ℝ) = player b := by
  by_contra h
  exact (quick b h).transcendental ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr ha)

theorem certificate : player true + player false = √2 ∧
    Transcendental ℚ (player true) ∧ Transcendental ℚ (player false) := by
  have hr : IsAlgebraic ℚ (√2) := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [Real.sq_sqrt (by norm_num)]
    simpa using isAlgebraic_algebraMap (A := ℝ) (2 : ℚ)
  have hn (ha : IsAlgebraic ℚ (player true)) (hb : IsAlgebraic ℚ (player false)) : False := by
    obtain ⟨a, ha⟩ := rational _ ha
    obtain ⟨b, hb⟩ := rational _ hb
    exact irrational_sqrt_two ⟨a+b, by rw [Rat.cast_add, ha, hb, total]⟩
  refine ⟨total, fun ha => hn ha ?_, fun hb => hn ?_ hb⟩
  · rw [show player false = √2 - player true by linarith [total]]
    exact (hr.isIntegral.sub ha.isIntegral).isAlgebraic
  · rw [show player true = √2 - player false by linarith [total]]
    exact (hr.isIntegral.sub hb.isIntegral).isAlgebraic

end Arche.Lessons.Astra.ClaimsIrrational1.Players
