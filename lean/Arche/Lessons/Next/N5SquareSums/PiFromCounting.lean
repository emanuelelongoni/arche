import Arche.Lessons.QSeries.TwoSquares
import Arche.Lessons.LatticePoints.GaussCircle
import Arche.Lessons.Next.N5SquareSums.SharedA

/-! # Leibniz's series from the integer points of a disc -/

namespace Arche.Lessons.Next.N5SquareSums.PiFromCounting
open Finset Filter Topology SharedA
open LatticePoints.GaussCircle (center disc gauss)

/-- The number of the pairs of integers with `x² + y² = n`. -/
noncomputable def r (n : ℕ) : ℕ := Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 = n}

/-- The signs: `1`, `-1`, `0` for `d ≡ 1`, `d ≡ 3` modulo `4` and even `d`. -/
def χ (d : ℕ) : ℤ := if d % 4 = 1 then 1 else if d % 4 = 3 then -1 else 0

def σ (d : ℕ) : ℤ := if d % 4 ≤ 1 then 1 else -1

theorem alternates : Alternates χ σ := by
  constructor
  · intro d; unfold σ; split_ifs <;> simp
  · intro d
    have : d % 4 < 4 := Nat.mod_lt _ (by norm_num)
    unfold χ σ
    rw [Nat.add_mod]
    interval_cases d % 4 <;> simp

/-- By the theorem on two squares, `r(n)/4` is the sum of the signs of the divisors. -/
theorem r_eq (n : ℕ) (hn : 1 ≤ n) : (r n : ℤ) = 4 * ∑ d ∈ n.divisors, χ d := by
  rw [r, (QSeries.TwoSquares.two_squares n hn).2]
  unfold χ
  rw [sum_signs fun d a b => by omega]

/-- Step 1. -/
theorem step1 (N : ℕ) : ∑ n ∈ Icc 1 N, (r n : ℝ) / 4 = ∑ d ∈ Icc 1 N, (χ d : ℝ) * (N / d : ℕ) := by
  have := multiples χ N
  have e : ∑ n ∈ Icc 1 N, (r n : ℝ) / 4 = ((∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, χ d : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    refine sum_congr rfl fun n hn => ?_
    have : (r n : ℝ) = 4 * ((∑ d ∈ n.divisors, χ d : ℤ) : ℝ) := by
      exact_mod_cast r_eq n (mem_Icc.mp hn).1
    rw [this]; ring
  rw [e, this, Int.cast_sum]
  simp only [Int.cast_mul, Int.cast_natCast]

theorem mean_eq (N : ℕ) :
    ∑ n ∈ Icc 1 N, (r n : ℝ) / 4 = ((∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, χ d : ℤ) : ℝ) := by
  rw [step1, multiples, Int.cast_sum]
  simp only [Int.cast_mul, Int.cast_natCast]

/-- The partial sums of `∑ χ(d)/d` contain those of `1 - 1/3 + 1/5 - ⋯`. -/
theorem partial_sums (K : ℕ) :
    ∑ d ∈ Ico 1 (2 * K + 1), (χ d : ℝ) / d = ∑ k ∈ range K, (-1 : ℝ) ^ k / (2 * k + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ← ih, show 2 * (K + 1) + 1 = 2 * K + 1 + 1 + 1 by ring,
      sum_Ico_succ_top (by omega), sum_Ico_succ_top (by omega)]
    have a : χ (2 * K + 1 + 1) = 0 := by
      unfold χ; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have b : χ (2 * K + 1) = (-1) ^ K := by
      unfold χ
      rcases Nat.even_or_odd K with h | h
      · rw [h.neg_one_pow]; obtain ⟨l, rfl⟩ := h; rw [ite_eq_left (by omega)]
      · rw [h.neg_one_pow]; obtain ⟨l, rfl⟩ := h; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [a, b]; push_cast; ring

/-- The series converges, by the criterion for alternating series. -/
theorem converges : ∃ L : ℝ,
    Tendsto (fun M => ∑ k ∈ range M, (-1 : ℝ) ^ k / (2 * k + 1)) atTop (𝓝 L) := by
  have anti : Antitone fun k : ℕ => (2 * (k : ℝ) + 1)⁻¹ := fun a b h => by
    have : (a : ℝ) ≤ b := by exact_mod_cast h
    dsimp only
    gcongr
  have zero : Tendsto (fun k : ℕ => (2 * (k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)))
  simpa only [div_eq_mul_inv] using anti.tendsto_alternating_series_of_tendsto_zero zero

/-- The disc with the radius `R` contains `1 + ∑ r(n)` integer points, over `1 ≤ n ≤ R²`. -/
theorem disc_count (R : ℕ) : (disc R).ncard = 1 + ∑ n ∈ Icc 1 (R ^ 2), r n := by
  let f (p : ℤ × ℤ) : ℕ := p.1.natAbs ^ 2 + p.2.natAbs ^ 2
  have fz (p) : (f p : ℤ) = p.1 ^ 2 + p.2 ^ 2 := by simp [f]
  have level (n : ℕ) : {p | f p = n} = {p : ℤ × ℤ | p.1 ^ 2 + p.2 ^ 2 = n} := by
    ext p; simp only [Set.mem_ofPred_eq]; rw [← fz]; norm_cast
  have mem (R : ℕ) (p : ℤ × ℤ) : p ∈ disc R ↔ f p ≤ R ^ 2 := by
    change ‖center p‖ ≤ R ↔ _
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, Complex.sq_norm,
      Complex.normSq_apply]
    have : (f p : ℝ) = p.1 ^ 2 + p.2 ^ 2 := by exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (fz p)
    rw [← Nat.cast_le (α := ℝ), this]
    simp only [center]; push_cast; rw [← sq, ← sq]
  have fin (n : ℕ) : {p | f p = n}.Finite := by
    refine (LatticePoints.GaussCircle.finiteDisc n).subset fun p hp => (mem n p).mpr ?_
    rw [show f p = n from hp]; exact Nat.le_self_pow two_ne_zero n
  have e : disc R = {p | f p ≤ R ^ 2} := Set.ext (mem R)
  have origin : {p | f p = 0} = {(0, 0)} := by
    ext ⟨a, b⟩; simp [f]
  rw [e, (count f fin _).2, origin, Set.ncard_singleton]
  congr 1
  exact sum_congr rfl fun n _ => by rw [level]; rfl

/-- Gauss: the number of the points in the disc, divided by `R²`, tends to `π`. -/
theorem disc_mean : Tendsto (fun R : ℕ => ((disc R).ncard : ℝ) / (R : ℝ) ^ 2) atTop (𝓝 Real.pi) := by
  have inv := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have z : Tendsto (fun R : ℕ => √2 * Real.pi * (R : ℝ)⁻¹ + Real.pi / 2 * ((R : ℝ)⁻¹) ^ 2) atTop
      (𝓝 0) := by
    simpa using (inv.const_mul (√2 * Real.pi)).add ((inv.pow 2).const_mul (Real.pi / 2))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ z
  filter_upwards [eventually_gt_atTop 0] with R hR
  have r0 : (0 : ℝ) < R := by exact_mod_cast hR
  rw [Real.norm_eq_abs, show ((disc R).ncard : ℝ) / (R : ℝ) ^ 2 - Real.pi =
    ((disc R).ncard - Real.pi * (R : ℝ) ^ 2) / (R : ℝ) ^ 2 by field_simp, abs_div,
    abs_of_pos (by positivity : 0 < (R : ℝ) ^ 2), div_le_iff₀ (by positivity)]
  refine (gauss r0.le).trans (le_of_eq ?_)
  field_simp

/-- nt.counting-squares.pi-from-counting.proof. The sum `L` of the series exists, (a) and (b). -/
theorem pi_from_counting : ∃ L : ℝ,
    Tendsto (fun M => ∑ k ∈ range M, (-1 : ℝ) ^ k / (2 * k + 1)) atTop (𝓝 L) ∧
    (∀ N : ℕ, 1 ≤ N → |∑ n ∈ Icc 1 N, (r n : ℝ) / 4 - N * L| ≤ 3 * √N) ∧
    L = Real.pi / 4 := by
  obtain ⟨L, hL⟩ := converges
  -- Step 4: the three bounds
  have a (N : ℕ) : |∑ n ∈ Icc 1 N, (r n : ℝ) / 4 - N * L| ≤ 3 * √N := by
    rw [mean_eq]
    refine bound_limit alternates (g := fun K => 2 * K + 1)
      (tendsto_atTop_mono (fun K => by dsimp only [id]; omega) tendsto_id) ?_ N
    simpa only [partial_sums] using hL
  refine ⟨L, hL, fun N _ => a N, ?_⟩
  -- Step 5: the area
  have four := mean a 4
  have same (R : ℕ) : 1 + 4 * ∑ n ∈ Icc 1 (R ^ 2), (r n : ℝ) / 4 = ((disc R).ncard : ℝ) := by
    rw [disc_count, ← sum_div]; push_cast; ring
  simp only [same] at four
  linarith [tendsto_nhds_unique four disc_mean]

end Arche.Lessons.Next.N5SquareSums.PiFromCounting
