import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Arche.Lessons.Next.N5SquareSums.SharedA

/-! # The alternating sum over the numbers that three does not divide -/

namespace Arche.Lessons.Next.N5SquareSums.Hexagons
open Finset Filter Topology SharedA MeasureTheory

/-- The number of the pairs of integers with `x² + xy + y² = n`. -/
noncomputable def s (n : ℕ) : ℕ := Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = n}

/-- The region `x² + xy + y² ≤ 1`. -/
def region : Set (ℝ × ℝ) := {v | v.1 ^ 2 + v.1 * v.2 + v.2 ^ 2 ≤ 1}

/-- The signs: `1`, `-1`, `0` for `d ≡ 1`, `2`, `0` modulo `3`. -/
def ψ (d : ℕ) : ℤ := if d % 3 = 1 then 1 else if d % 3 = 2 then -1 else 0

def σ (d : ℕ) : ℤ := if d % 3 ≤ 1 then 1 else -1

theorem alternates : Alternates ψ σ := by
  constructor
  · intro d; unfold σ; split_ifs <;> simp
  · intro d
    have : d % 3 < 3 := Nat.mod_lt _ (by norm_num)
    unfold ψ σ
    rw [Nat.add_mod]
    interval_cases d % 3 <;> simp

/-- The denominators `1, 2, 4, 5, 7, 8, …` are `j + ⌊j/2⌋ + 1`. After `2K` terms of the series one
has the partial sum of `∑ ψ(d)/d` over `d ≤ 3K`. -/
theorem partial_sums (K : ℕ) : ∑ d ∈ Ico 1 (3 * K + 1), (ψ d : ℝ) / d =
    ∑ j ∈ range (2 * K), (-1 : ℝ) ^ j / ((j + j / 2 + 1 : ℕ) : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2 * (K + 1) = 2 * K + 1 + 1 by ring, sum_range_succ, sum_range_succ, ← ih,
      show 3 * (K + 1) + 1 = 3 * K + 1 + 1 + 1 + 1 by ring, sum_Ico_succ_top (by omega),
      sum_Ico_succ_top (by omega), sum_Ico_succ_top (by omega)]
    have a : ψ (3 * K + 1) = 1 := by unfold ψ; rw [ite_eq_left (by omega)]
    have b : ψ (3 * K + 1 + 1) = -1 := by unfold ψ; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have c : ψ (3 * K + 1 + 1 + 1) = 0 := by unfold ψ; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [a, b, c, show 2 * K + 2 * K / 2 + 1 = 3 * K + 1 by omega,
      show 2 * K + 1 + (2 * K + 1) / 2 + 1 = 3 * K + 1 + 1 by omega, pow_succ, pow_mul]
    push_cast
    norm_num
    ring

theorem converges : ∃ M : ℝ, Tendsto
    (fun J => ∑ j ∈ range J, (-1 : ℝ) ^ j / ((j + j / 2 + 1 : ℕ) : ℝ)) atTop (𝓝 M) := by
  have anti : Antitone fun j : ℕ => ((j + j / 2 + 1 : ℕ) : ℝ)⁻¹ := fun a b h => by
    dsimp only
    have : a + a / 2 + 1 ≤ b + b / 2 + 1 := by omega
    gcongr
  have zero : Tendsto (fun j : ℕ => ((j + j / 2 + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun j => by dsimp only [id]; omega) tendsto_id))
  simpa only [div_eq_mul_inv] using anti.tendsto_alternating_series_of_tendsto_zero zero

/-- Step 1, for the partial sums `S(N) = ∑ s(n)/6`. -/
theorem step1 (h : ∀ n : ℕ, 1 ≤ n → (s n : ℤ) =
      6 * #{d ∈ n.divisors | d % 3 = 1} - 6 * #{d ∈ n.divisors | d % 3 = 2}) {M : ℝ}
    (hM : Tendsto (fun J => ∑ j ∈ range J, (-1 : ℝ) ^ j / ((j + j / 2 + 1 : ℕ) : ℝ)) atTop (𝓝 M))
    (N : ℕ) : |∑ n ∈ Icc 1 N, (s n : ℝ) / 6 - N * M| ≤ 3 * √N := by
  have e : ∑ n ∈ Icc 1 N, (s n : ℝ) / 6 = ((∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, ψ d : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    refine sum_congr rfl fun n hn => ?_
    have a : (s n : ℤ) = 6 * ∑ d ∈ n.divisors, ψ d := by
      rw [h n (mem_Icc.mp hn).1]; unfold ψ
      rw [sum_signs fun d a b => by omega]; ring
    have : (s n : ℝ) = 6 * ((∑ d ∈ n.divisors, ψ d : ℤ) : ℝ) := by exact_mod_cast a
    rw [this]; ring
  rw [e]
  refine bound_limit alternates (g := fun K => 3 * K + 1)
    (tendsto_atTop_mono (fun K => by dsimp only [id]; omega) tendsto_id) ?_ N
  simp only [partial_sums]
  exact hM.comp (tendsto_atTop_mono (fun K => by dsimp only [id]; omega) tendsto_id)

/-- The disc `x² + y² ≤ 1` in coordinates has the area `π`. -/
theorem disc_area : volume {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 ≤ 1} = ENNReal.ofReal Real.pi := by
  have e : Complex.measurableEquivRealProd ⁻¹' {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 ≤ 1} =
      Metric.closedBall (0 : ℂ) 1 := by
    ext z
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm,
      Complex.normSq_apply, ← sq, ← sq]
    rfl
  rw [← Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_le (by fun_prop) (by fun_prop)).nullMeasurableSet, e, Complex.volume_closedBall]
  simp [ENNReal.ofReal, NNReal.pi, Real.toNNReal, Real.pi_pos.le]
  rfl

/-- The linear map `(x, y) ↦ (x + y/2, (√3/2) y)`. -/
noncomputable def T : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
  Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) !![1, 1 / 2; 0, √3 / 2]

theorem T_apply (v : ℝ × ℝ) : T v = (v.1 + v.2 / 2, √3 / 2 * v.2) := by
  rw [T, Matrix.toLin_finTwoProd_apply]; ext <;> simp; ring

theorem T_det : LinearMap.det T = √3 / 2 := by
  rw [T, LinearMap.det_toLin, Matrix.det_fin_two_of]; ring

/-- Step 2. The region is carried to the disc, so its area is `2π/√3`. -/
theorem step2 : volume.real region = 2 * Real.pi / √3 := by
  have pos : 0 < √3 := by positivity
  have e : region = T ⁻¹' {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 ≤ 1} := by
    ext v
    simp only [region, Set.mem_ofPred_eq, Set.mem_preimage, T_apply]
    rw [show (v.1 + v.2 / 2) ^ 2 + (√3 / 2 * v.2) ^ 2 = v.1 ^ 2 + v.1 * v.2 + v.2 ^ 2 by
      linear_combination (v.2 ^ 2 / 4) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [Measure.real, e, Measure.addHaar_preimage_linearMap _ (by rw [T_det]; positivity), T_det,
    disc_area, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    ENNReal.toReal_ofReal Real.pi_pos.le, abs_of_pos (by positivity)]
  field_simp

/-- The number of the pairs with `x² + xy + y² ≤ R²` is `1 + ∑ s(n)`. -/
theorem region_count (R : ℕ) :
    Nat.card {p : ℤ × ℤ // (p.1 : ℝ) ^ 2 + p.1 * p.2 + (p.2 : ℝ) ^ 2 ≤ (R : ℝ) ^ 2} =
      1 + ∑ n ∈ Icc 1 (R ^ 2), s n := by
  let f (p : ℤ × ℤ) : ℕ := (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2).toNat
  have nn (p : ℤ × ℤ) : 0 ≤ p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 := by
    nlinarith [sq_nonneg (p.1 + p.2), sq_nonneg p.1, sq_nonneg p.2]
  have fz (p) : (f p : ℤ) = p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 := Int.toNat_of_nonneg (nn p)
  have level (n : ℕ) : {p | f p = n} = {p : ℤ × ℤ | p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = n} := by
    ext p; simp only [Set.mem_ofPred_eq]; rw [← fz]; norm_cast
  have fin (n : ℕ) : {p | f p = n}.Finite := by
    refine ((Set.finite_Icc (-(2 * n : ℤ)) (2 * n)).prod
      (Set.finite_Icc (-(2 * n : ℤ)) (2 * n))).subset fun p hp => ?_
    rw [level] at hp
    have hp : p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = n := hp
    have small (u v : ℤ) (h : u ^ 2 + u * v + v ^ 2 = n) : u ∈ Set.Icc (-(2 * n : ℤ)) (2 * n) := by
      have a : 3 * u ^ 2 ≤ 4 * n := by nlinarith [sq_nonneg (u + 2 * v)]
      have b := Int.le_self_sq u
      have c := Int.le_self_sq (-u)
      rw [neg_sq] at c
      constructor <;> omega
    exact ⟨small _ _ hp, small p.2 p.1 (by linear_combination hp)⟩
  have origin : {p | f p = 0} = {(0, 0)} := by
    rw [level]
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · intro h
      push_cast at h
      exact ⟨by nlinarith [sq_nonneg (a + 2 * b), sq_nonneg a],
        by nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]⟩
    · rintro ⟨rfl, rfl⟩; norm_num
  have e : {p : ℤ × ℤ | (p.1 : ℝ) ^ 2 + p.1 * p.2 + (p.2 : ℝ) ^ 2 ≤ (R : ℝ) ^ 2} =
      {p | f p ≤ R ^ 2} := by
    ext p
    simp only [Set.mem_ofPred_eq]
    rw [← Int.ofNat_le, fz]
    push_cast
    exact_mod_cast Iff.rfl
  change Set.ncard {p : ℤ × ℤ | (p.1 : ℝ) ^ 2 + p.1 * p.2 + (p.2 : ℝ) ^ 2 ≤ (R : ℝ) ^ 2} = _
  rw [e, (count f fin _).2, origin, Set.ncard_singleton]
  congr 1
  exact sum_congr rfl fun n _ => by rw [level]; rfl

/-- x.nt.counting-squares.hexagons.solution. The hypotheses `first` and `second` are the two facts
that the problem allows. -/
theorem hexagons
    (first : ∀ n : ℕ, 1 ≤ n → (s n : ℤ) =
      6 * #{d ∈ n.divisors | d % 3 = 1} - 6 * #{d ∈ n.divisors | d % 3 = 2})
    (second : Tendsto (fun R : ℝ => (Nat.card
        {p : ℤ × ℤ // (p.1 : ℝ) ^ 2 + p.1 * p.2 + (p.2 : ℝ) ^ 2 ≤ R ^ 2} : ℝ) / R ^ 2)
      atTop (𝓝 (volume.real region))) :
    Tendsto (fun J => ∑ j ∈ range J, (-1 : ℝ) ^ j / ((j + j / 2 + 1 : ℕ) : ℝ)) atTop
      (𝓝 (Real.pi / (3 * √3))) := by
  obtain ⟨M, hM⟩ := converges
  -- Step 3
  have six := mean (step1 first hM) 6
  have same (R : ℕ) : 1 + 6 * ∑ n ∈ Icc 1 (R ^ 2), (s n : ℝ) / 6 = (Nat.card
      {p : ℤ × ℤ // (p.1 : ℝ) ^ 2 + p.1 * p.2 + (p.2 : ℝ) ^ 2 ≤ (R : ℝ) ^ 2} : ℝ) := by
    rw [region_count, ← sum_div]; push_cast; ring
  simp only [same] at six
  have value := tendsto_nhds_unique six (second.comp tendsto_natCast_atTop_atTop)
  rw [step2] at value
  have : M = Real.pi / (3 * √3) := by
    have pos : 0 < √3 := by positivity
    field_simp at value ⊢
    linarith
  rwa [← this]

end Arche.Lessons.Next.N5SquareSums.Hexagons
