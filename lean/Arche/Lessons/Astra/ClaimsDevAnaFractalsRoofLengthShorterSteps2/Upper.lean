import Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Slopes
import Arche.Lessons.Fractals.Box

/-! Projection bounds the dimension below by one. For the upper bound
sum a geometric Hölder estimate and approach the critical exponent from below. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Upper

open Set Metric Filter Topology
open scoped ENNReal NNReal
open Arche.Lessons.Fractals.Box
open Shared Slopes Arche.Developments.CoinsAndDebts.Claim8

abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {r α : ℝ} {f : ℝ → ℝ} {δ : ℝ}

lemma compact (h : Continuous f) : IsCompact (graph f) := by
  apply isCompact_Icc.image
  refine (PiLp.continuous_toLp _ _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_id
  · exact h

lemma projection (h : Continuous f) (pos : 0 < δ) :
    N δ (Icc (0:ℝ) 1) ≤ N δ (graph f) := by
  obtain ⟨U, cov, diam⟩ := covers_N (covers_of_bounded (compact h).isBounded pos)
  let proj : Plane → ℝ := fun z => z 0
  refine N_le ⟨fun i => proj '' U i, fun x hx => ?_, fun i => ediam_le ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.mp (cov ⟨x, hx, rfl⟩)
    exact mem_iUnion.mpr ⟨i, _, hi, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    refine le_trans ?_ ((edist_le_ediam_of_mem hx hy).trans (diam i))
    rw [edist_dist, edist_dist]
    exact ENNReal.ofReal_le_ofReal (PiLp.dist_apply_le x y 0)

lemma unit_lower (h : Continuous f) : 1 ≤ lowerBox (graph f) := by
  rw [← box_interval.1]
  refine liminf_le_liminf ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)]
    with δ h0 h1
  have pos : 0 < δ := h0
  apply EReal.coe_le_coe_iff.mpr
  apply div_le_div_of_nonneg_right _ (neg_nonneg.mpr (Real.log_neg pos h1).le)
  exact Real.log_le_log ((by positivity : 0 < 1 / δ).trans_le (N_interval pos).1)
    (Nat.cast_le.mpr (projection h pos))

lemma zigzag (hα : 0 < α) (ha : α ≤ 1) (u v : ℝ) :
    |s u - s v| ≤ |u-v| ^ α := by
  have lip : |s u - s v| ≤ |u-v| :=
    abs_sub_le_iff.mpr ⟨s_sub_le _ _, by rw [abs_sub_comm u v]; exact s_sub_le _ _⟩
  by_cases z : |u-v| = 0
  · exact lip.trans (z.le.trans (by positivity))
  rcases le_total |u-v| 1 with h | h
  · exact lip.trans ((Real.rpow_one _).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne (abs_nonneg _) (Ne.symm z)) h ha))
  · have le : |s u - s v| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [s_le u, s_le v, s_nonneg u, s_nonneg v]
    exact le.trans (Real.one_le_rpow h hα.le)

lemma holder (h0 : 0 ≤ r) (h1 : r < 1) (hα : 0 < α) (ha : α ≤ 1)
    (small : 2^α*r < 1) (x y : ℝ) :
    |roof r x - roof r y| ≤ (1-2^α*r)⁻¹ * |x-y| ^ α := by
  have g := (hasSum_geometric_of_lt_one (show 0 ≤ 2^α*r by positivity) small).mul_right
    (|x-y| ^ α)
  have le (k : ℕ) : ‖term r k x - term r k y‖ ≤ (2^α*r)^k * |x-y| ^ α := by
    rw [Real.norm_eq_abs, term, term, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg h0 _)]
    refine (mul_le_mul_of_nonneg_left (zigzag hα ha _ _) (pow_nonneg h0 _)).trans_eq ?_
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < (2:ℝ)^k),
      Real.mul_rpow (by positivity) (abs_nonneg _), ← Real.rpow_natCast_mul (by norm_num),
      mul_comm (k:ℝ), Real.rpow_mul_natCast (by norm_num), mul_pow]
    ring
  have sm := g.summable.of_nonneg_of_le (fun k => norm_nonneg _) le
  rw [roof, roof, ← (summable h0 h1 x).tsum_sub (summable h0 h1 y), ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm sm).trans ((sm.tsum_le_tsum le g.summable).trans_eq g.tsum_eq)

lemma upper (h0 : 0 < r) (h1 : r < 1) (hα : 0 < α) (ha : α ≤ 1)
    (h : 2^α*r ≤ 1) : upperBox (graph (roof r)) ≤ ((2-α : ℝ) : EReal) := by
  have t : Tendsto (fun b : ℝ => ((2-b:ℝ) : EReal)) (𝓝[<] α) (𝓝 ((2-α:ℝ) : EReal)) :=
    (continuous_coe_real_ereal.comp (continuous_const.sub continuous_id)).continuousWithinAt
  apply ge_of_tendsto t
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hα)] with b hb pos
  have lt : b < α := hb
  have small := (mul_lt_mul_of_pos_right (Real.rpow_lt_rpow_of_exponent_lt
    (show (1:ℝ) < 2 by norm_num) lt) h0).trans_le h
  exact (graph_box (show 0 < b from pos) (lt.le.trans ha)
    (fun x _ y _ => holder h0.le h1 pos (lt.le.trans ha) small x y)).1

end Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Upper
