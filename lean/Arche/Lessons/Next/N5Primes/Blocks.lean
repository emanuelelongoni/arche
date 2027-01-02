import Mathlib
import Arche.Lessons.ArithmeticFunctions.ChebyshevOrder
import Arche.Lessons.ArithmeticFunctions.HarmonicSum

/-! Many primes in every long block, and the reciprocals of the primes once more. -/

noncomputable section
namespace Arche.Lessons.Next.N5Primes.Blocks
open Finset Real

/-- The primes `p` with `x < p ≤ 72x`. -/
def block (x : ℝ) : Finset ℕ := (Ioc ⌊x⌋₊ ⌊72 * x⌋₊).filter Nat.Prime

lemma mem_block {x : ℝ} (hx : 0 ≤ x) (p : ℕ) :
    p ∈ block x ↔ p.Prime ∧ x < p ∧ (p : ℝ) ≤ 72 * x := by
  rw [block, mem_filter, mem_Ioc, Nat.floor_lt hx, Nat.le_floor_iff (by positivity)]
  tauto

/-- The number of primes in the block is `π(72x) - π(x)`. -/
lemma card_block {x : ℝ} (hx : 0 ≤ x) :
    (#(block x) : ℝ) = Nat.primeCounting ⌊72 * x⌋₊ - Nat.primeCounting ⌊x⌋₊ := by
  have le : ⌊x⌋₊ ≤ ⌊72 * x⌋₊ := Nat.floor_le_floor (by linarith)
  have pi (n : ℕ) : Nat.primeCounting n = #((range (n + 1)).filter Nat.Prime) := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have e : (range (⌊72 * x⌋₊ + 1)).filter Nat.Prime =
      (range (⌊x⌋₊ + 1)).filter Nat.Prime ∪ block x := by
    ext p; simp only [block, mem_filter, mem_union, mem_range, mem_Ioc]
    constructor
    · rintro ⟨a, b⟩
      by_cases h : p < ⌊x⌋₊ + 1
      · exact .inl ⟨h, b⟩
      · exact .inr ⟨⟨by omega, by omega⟩, b⟩
    · rintro (⟨a, b⟩ | ⟨⟨-, a⟩, b⟩) <;> exact ⟨by omega, b⟩
  have d : Disjoint ((range (⌊x⌋₊ + 1)).filter Nat.Prime) (block x) :=
    disjoint_left.mpr fun p a b => by
      simp only [block, mem_filter, mem_range, mem_Ioc] at a b; omega
  rw [pi, pi, e, card_union_of_disjoint d]
  push_cast; ring

/-- Step 1. -/
lemma many {x : ℝ} (hx : 72 ≤ x) : x / log x ≤ #(block x) := by
  have x0 : 0 < x := by linarith
  have l0 : 0 < log x := log_pos (by linarith)
  have l : log (72 * x) ≤ 2 * log x := by
    rw [log_mul (by norm_num) x0.ne', two_mul]
    exact add_le_add_left (log_le_log (by norm_num) hx) _
  have l1 : 0 < log (72 * x) := log_pos (by linarith)
  have low := (ArithmeticFunctions.ChebyshevOrder.chebyshevOrder (72 * x) (by linarith)).1
  have high := (ArithmeticFunctions.ChebyshevOrder.chebyshevOrder x (by linarith)).2
  have low' : 1 / 6 * (72 * x / (2 * log x)) ≤ 1 / 6 * (72 * x / log (72 * x)) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) l1 l) (by norm_num)
  have calc_ : 1 / 6 * (72 * x / (2 * log x)) - 5 * (x / log x) = x / log x := by
    field_simp; norm_num
  rw [card_block x0.le]
  linarith

/-- Step 2: what the block from `72^k` to `72^(k+1)` contributes. -/
lemma contribution {k : ℕ} (hk : 1 ≤ k) :
    1 / (72 * log 72) * (1 / k) ≤ ∑ p ∈ block (72 ^ k), 1 / (p : ℝ) := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have l0 : 0 < log 72 := log_pos (by norm_num)
  have m := many (x := 72 ^ k) (le_self_pow₀ (by norm_num) (by omega))
  rw [log_pow] at m
  calc 1 / (72 * log 72) * (1 / k) = 72 ^ k / (k * log 72) * (1 / 72 ^ (k + 1)) := by
        rw [pow_succ]; field_simp
    _ ≤ #(block (72 ^ k)) * (1 / 72 ^ (k + 1)) := mul_le_mul_of_nonneg_right m (by positivity)
    _ = #(block (72 ^ k)) • ((1:ℝ) / 72 ^ (k + 1)) := (nsmul_eq_mul _ _).symm
    _ ≤ _ := card_nsmul_le_sum _ _ _ fun p hp => by
        obtain ⟨pp, -, le⟩ := (mem_block (by positivity) p).mp hp
        exact one_div_le_one_div_of_le (by exact_mod_cast pp.pos) (le.trans_eq (by ring))

/-- Step 2: different blocks have no prime in common. -/
lemma apart {k l : ℕ} (h : k < l) : Disjoint (block (72 ^ k)) (block (72 ^ l)) :=
  disjoint_left.mpr fun p a b => by
    have a := ((mem_block (by positivity) p).mp a).2.2
    have b := ((mem_block (by positivity) p).mp b).2.1
    have : (72:ℝ) * 72 ^ k ≤ 72 ^ l := by
      rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) h
    linarith

/-- Step 2: the blocks up to `k = K` together. -/
lemma together (K : ℕ) : 1 / (72 * log 72) * ∑ k ∈ Icc 1 K, 1 / (k : ℝ) ≤
    ∑ p ∈ (Icc 1 K).biUnion (fun k => block (72 ^ k)), 1 / (p : ℝ) := by
  rw [sum_biUnion fun k _ l _ ne => (lt_or_gt_of_ne ne).elim apart fun h => (apart h).symm, mul_sum]
  exact sum_le_sum fun k hk => contribution (mem_Icc.mp hk).1

/-- `x.nt.spread.blocks.solution`. (a) For real `x ≥ 72` the primes `p` with `x < p ≤ 72x` are
finitely many, and at least `x / ln x`. (b) The sums of the reciprocals of finitely many primes are
not bounded. -/
theorem blocks :
    (∀ x : ℝ, 72 ≤ x → ∃ F : Finset ℕ,
      (∀ p : ℕ, p ∈ F ↔ p.Prime ∧ x < p ∧ (p : ℝ) ≤ 72 * x) ∧ x / log x ≤ #F) ∧
    ∀ C : ℝ, ∃ T : Finset ℕ, (∀ p ∈ T, p.Prime) ∧ C < ∑ p ∈ T, 1 / (p : ℝ) := by
  refine ⟨fun x hx => ⟨block x, mem_block (by linarith), many hx⟩, fun C => ?_⟩
  have c0 : 0 < 1 / (72 * log 72) := by
    have : 0 < log 72 := log_pos (by norm_num)
    positivity
  obtain ⟨K, K1, hK⟩ := ((Filter.eventually_ge_atTop 1).and
    ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop
      (C / (1 / (72 * log 72))))).exists
  have H := (ArithmeticFunctions.HarmonicSum.harmonicBounds.1 K (by exact_mod_cast K1)).1
  simp only [ArithmeticFunctions.HarmonicSum.H, ArithmeticFunctions.HarmonicSum.h,
    Nat.floor_natCast] at H
  refine ⟨(Icc 1 K).biUnion fun k => block (72 ^ k), fun p hp => ?_, ?_⟩
  · obtain ⟨k, -, hp⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp hp).2
  · refine lt_of_lt_of_le ?_ (together K)
    have := (div_lt_iff₀' c0).mp (hK.trans_le H)
    exact this

end Arche.Lessons.Next.N5Primes.Blocks
