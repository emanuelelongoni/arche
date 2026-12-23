import Arche.Lessons.Fractals.Frostman
import Arche.Lessons.Fractals.Mass
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Set Metric MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal NNReal Topology
namespace Arche.Lessons.Fractals.Projections
noncomputable section

lemma rpow_anti {t : ℝ} (ht : 0 ≤ t) {a b : ℝ≥0∞} (h : a ≤ b) : b ^ (-t) ≤ a ^ (-t) := by
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow h ht)

section energy
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- `I_t(μ)`; pairs with `x = y` count as infinite. -/
def energy (t : ℝ) (μ : Measure X) : ℝ≥0∞ := ∫⁻ x, ∫⁻ y, edist x y ^ (-t) ∂μ ∂μ

/-! ### Step 1 -/

/-- A measure with `μ(U) ≤ c |U|^s` has bounded potentials for `t < s`. -/
lemma potential {μ : Measure X} (fin : μ univ ≠ ∞) {c : ℝ≥0} {s t : ℝ} (ht : 0 < t) (hts : t < s)
    (hμ : ∀ U, MeasurableSet U → μ U ≤ c * ediam U ^ s) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ x, ∫⁻ y, edist x y ^ (-t) ∂μ ≤ B := by
  have hs : 0 < s := ht.trans hts
  let e (k : ℕ) : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ k
  have e0 (k) : e k ≠ 0 := pow_ne_zero _ (by simp)
  have e1 (k) : e k ≠ ∞ := ENNReal.pow_ne_top (by simp)
  let B : ℝ≥0∞ := μ univ + ∑' k, e (k+1) ^ (-t) * (c * (2 * e k) ^ s)
  refine ⟨B, ?_, fun x => ?_⟩
  · -- a geometric series with the ratio `2 ^ (t - s)`
    let q : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ (s - t)
    have hq : q < 1 := ENNReal.rpow_lt_one (by simp) (by linarith)
    have term (k : ℕ) : e (k+1) ^ (-t) * (c * (2 * e k) ^ s) =
        ((2 : ℝ≥0∞)⁻¹ ^ (-t) * (c * 2 ^ s)) * q ^ k := by
      have h2 : (2 : ℝ≥0∞)⁻¹ ≠ 0 := by simp
      have h2' : (2 : ℝ≥0∞)⁻¹ ≠ ∞ := by simp
      have a : e (k+1) ^ (-t) = (2 : ℝ≥0∞)⁻¹ ^ (-t) * (e k) ^ (-t) := by
        simp only [e]
        rw [pow_succ', ENNReal.mul_rpow_of_ne_top h2' (e1 k)]
      have b : q ^ k = e k ^ (-t) * e k ^ s := by
        rw [← ENNReal.rpow_add _ _ (e0 k) (e1 k)]
        simp only [q, e]
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        congr 1; ring
      rw [a, b, ENNReal.mul_rpow_of_nonneg _ _ hs.le]; ring
    simp only [B, term]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    refine ENNReal.add_ne_top.mpr ⟨fin, ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.rpow_ne_top_of_nonneg hs.le (by simp)))) ?_⟩
    · exact ENNReal.rpow_ne_top_of_ne_zero (by simp) (by simp)
    · exact ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hq).ne'
  -- the point `x` has the mass 0
  have px : μ {x} = 0 := by
    have := hμ {x} (measurableSet_singleton x)
    rw [ediam_singleton, ENNReal.zero_rpow_of_pos hs, mul_zero] at this
    exact nonpos_iff_eq_zero.mp this
  -- divide by the size of the distance
  have split : ∀ᵐ y ∂μ, edist x y ^ (-t) ≤
      1 + ∑' k, (closedEBall x (e k)).indicator (fun _ => e (k+1) ^ (-t)) y := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp px] with y hy
    have pos : edist x y ≠ 0 := fun h => hy (edist_eq_zero.mp h).symm
    rcases le_or_gt (edist x y) 1 with le | gt
    · obtain ⟨k, h1, h2⟩ : ∃ k, e (k+1) ≤ edist x y ∧ edist x y ≤ e k := by
        classical
        have ex : ∃ k, e (k+1) ≤ edist x y := by
          have lim : Tendsto e atTop (𝓝 0) :=
            ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by simp)
          have := (((tendsto_add_atTop_iff_nat 1).mpr lim).eventually
            (Iio_mem_nhds (pos_iff_ne_zero.mpr pos))).exists
          exact this.imp fun k hk => le_of_lt hk
        refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
        rcases h : Nat.find ex with _ | m
        · simpa [e] using le
        · exact le_of_not_ge (Nat.find_min ex (by omega))
      refine le_trans ?_ (le_add_self.trans' (ENNReal.le_tsum k))
      rw [indicator_of_mem (by rwa [mem_closedEBall, edist_comm])]
      exact rpow_anti (by linarith) h1
    · refine le_trans ?_ le_self_add
      rw [ENNReal.rpow_neg]
      exact ENNReal.inv_le_one.mpr (ENNReal.one_le_rpow gt.le ht)
  calc ∫⁻ y, edist x y ^ (-t) ∂μ
      ≤ ∫⁻ y, 1 + ∑' k, (closedEBall x (e k)).indicator (fun _ => e (k+1) ^ (-t)) y ∂μ :=
        lintegral_mono_ae split
    _ = μ univ + ∑' k, e (k+1) ^ (-t) * μ (closedEBall x (e k)) := by
        rw [lintegral_add_left measurable_const, lintegral_one, lintegral_tsum fun k =>
          (measurable_const.indicator isClosed_closedEBall.measurableSet).aemeasurable]
        congr 1
        exact tsum_congr fun k => lintegral_indicator_const isClosed_closedEBall.measurableSet _
    _ ≤ B := by
        refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun k => ?_)
        gcongr
        refine (hμ _ isClosed_closedEBall.measurableSet).trans ?_
        gcongr
        exact ediam_closedEBall_le

/-! ### Step 2 -/

/-- Finite energy bounds the dimension from below. -/
theorem dim_of_energy {F : Set X} [SecondCountableTopology X] (hF : MeasurableSet F)
    {ν : Measure X} [IsFiniteMeasure ν] (pos : 0 < ν F) {t : ℝ≥0} (ht : 0 < t)
    (fin : energy t ν ≠ ∞) : (t : ℝ≥0∞) ≤ dimH F := by
  let φ (x : X) : ℝ≥0∞ := ∫⁻ y, edist x y ^ (-(t : ℝ)) ∂ν
  have mφ : Measurable φ := by
    have : Measurable fun p : X × X => edist p.1 p.2 ^ (-(t : ℝ)) :=
      measurable_edist.pow_const _
    exact this.lintegral_prod_right'
  have ae : ∀ᵐ x ∂ν, φ x < ∞ := ae_lt_top mφ fin
  -- for some `M` the set `φ ≤ M` has positive mass
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 0 < ν (F ∩ {x | φ x ≤ M}) := by
    by_contra! H
    have null : ν (⋃ M : ℕ, F ∩ {x | φ x ≤ M}) = 0 :=
      measure_iUnion_null fun M => nonpos_iff_eq_zero.mp (H M)
    have sub : F ⊆ (⋃ M : ℕ, F ∩ {x | φ x ≤ M}) ∪ {x | ¬ φ x < ∞} := by
      intro x hx
      by_cases h : φ x < ∞
      · obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt h.ne
        exact .inl (mem_iUnion.mpr ⟨M, hx, hM.le⟩)
      · exact .inr h
    exact pos.ne' (measure_mono_null sub (measure_union_null null (ae_iff.mp ae)))
  let F' := F ∩ {x | φ x ≤ M}
  have mF' : MeasurableSet F' := hF.inter (mφ measurableSet_Iic)
  have t0 : (0 : ℝ) < t := by exact_mod_cast ht
  have growth : ∀ U : Set X, IsClosed U → ediam U ≤ ((1 : ℝ≥0) : ℝ≥0∞) →
      ν.restrict F' U ≤ ((M + 1 : ℝ≥0) : ℝ≥0∞) * ediam U ^ (t : ℝ) := by
    intro U hU hd
    rcases (U ∩ F').eq_empty_or_nonempty with h | ⟨x, hxU, hx⟩
    · rw [Measure.restrict_apply hU.measurableSet, h, measure_empty]; exact zero_le
    have key : ediam U ^ (-(t : ℝ)) * ν.restrict F' U ≤ M := by
      calc _ = ∫⁻ _y in U, ediam U ^ (-(t : ℝ)) ∂ν.restrict F' := by rw [setLIntegral_const]
        _ ≤ ∫⁻ y in U, edist x y ^ (-(t : ℝ)) ∂ν.restrict F' :=
          setLIntegral_mono' hU.measurableSet fun y hy =>
            rpow_anti (by linarith) (edist_le_ediam_of_mem hxU hy)
        _ ≤ φ x := (setLIntegral_le_lintegral _ _).trans (lintegral_mono' restrict_le_self le_rfl)
        _ ≤ M := hx.2
    have hM1 : (M : ℝ≥0∞) ≤ ((M + 1 : ℝ≥0) : ℝ≥0∞) := by push_cast; exact le_self_add
    rcases eq_or_ne (ediam U) 0 with z | z
    · -- a point has the mass 0, since otherwise `φ = ∞` there
      rw [z, ENNReal.zero_rpow_of_neg (by linarith)] at key
      have : ν.restrict F' U = 0 := by
        by_contra hne
        rw [ENNReal.top_mul hne] at key
        exact (ENNReal.natCast_ne_top M) (top_le_iff.mp key)
      rw [this]; exact zero_le
    · have z' : ediam U ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top hd
      have one : ediam U ^ (t : ℝ) * ediam U ^ (-(t : ℝ)) = 1 := by
        rw [← ENNReal.rpow_add _ _ z z']; simp
      calc ν.restrict F' U = ediam U ^ (t : ℝ) * (ediam U ^ (-(t : ℝ)) * ν.restrict F' U) := by
            rw [← mul_assoc, one, one_mul]
        _ ≤ ediam U ^ (t : ℝ) * ((M + 1 : ℝ≥0) : ℝ≥0∞) := by gcongr; exact key.trans hM1
        _ = _ := mul_comm _ _
  have self : ν.restrict F' F' = ν F' := Measure.restrict_apply_self _ _
  have h := Mass.mass (ν.restrict F') mF' (by rw [self]; exact hM)
    (by rw [self]; exact measure_lt_top _ _) t (M + 1) (by positivity) 1 one_pos growth
  exact h.2.2.trans (dimH_mono inter_subset_left)

end energy

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Frostman's lemma after scaling into the unit square. -/
lemma frostman_scaled {E : Set Plane} (hE : IsCompact E) {s : ℝ} (hs : 0 < s) (h : 0 < μH[s] E) :
    ∃ (μ : Measure Plane) (c : ℝ≥0), 0 < μ E ∧ μ univ < ∞ ∧ μ Eᶜ = 0 ∧
      ∀ U, MeasurableSet U → μ U ≤ c * ediam U ^ s := by
  obtain ⟨R, R0, hR⟩ := hE.isBounded.subset_ball_lt 0 0
  let v : Plane := WithLp.toLp 2 fun _ => R
  let φ : Plane → Plane := fun x => (2 * R)⁻¹ • (x + v)
  let ψ : Plane → Plane := fun y => (2 * R) • y - v
  have R2 : 2 * R ≠ 0 := by positivity
  have ψφ (x) : ψ (φ x) = x := by
    simp only [φ, ψ, smul_smul, mul_inv_cancel₀ R2, one_smul, add_sub_cancel_right]
  have φψ (y) : φ (ψ y) = y := by
    simp only [φ, ψ, smul_smul, inv_mul_cancel₀ R2, one_smul, sub_add_cancel]
  have cφ : Continuous φ := by fun_prop
  have cψ : Continuous ψ := by fun_prop
  have lφ : LipschitzWith (2 * R)⁻¹.toNNReal φ := LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_smul₀, dist_add_right, Real.norm_of_nonneg (by positivity),
      Real.coe_toNNReal _ (by positivity)]
  have lψ : LipschitzWith (2 * R).toNNReal ψ := LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_sub_right, dist_smul₀, Real.norm_of_nonneg (by positivity),
      Real.coe_toNNReal _ (by positivity)]
  have back : ψ '' (φ '' E) = E := by rw [← image_comp]; simp [Function.comp_def, ψφ]
  have pos : 0 < μH[s] (φ '' E) := by
    by_contra! z
    have := lψ.hausdorffMeasure_image_le hs.le (φ '' E)
    rw [back, nonpos_iff_eq_zero.mp z, mul_zero] at this
    exact h.not_ge this
  obtain ⟨μ, c, m0, m1, m2, m3⟩ := Frostman.frostman (hE.image cφ) (by
    rintro _ ⟨x, hx, rfl⟩ i
    have hx : ‖x‖ < R := by simpa using hR hx
    have := abs_le.mp ((PiLp.norm_apply_le x i).trans hx.le)
    have e : φ x i = (x i + R) / (2 * R) := by simp [φ, v]; ring
    rw [e]
    constructor
    · apply div_nonneg <;> linarith [this.1]
    · rw [div_le_one (by positivity)]; linarith [this.2]) hs pos
  have pre (U : Set Plane) : ψ ⁻¹' U = φ '' U := by
    ext y; exact ⟨fun hy => ⟨ψ y, hy, φψ y⟩, by rintro ⟨x, hx, rfl⟩; simpa [ψφ] using hx⟩
  have mE := (hE.image cφ).measurableSet
  refine ⟨μ.map ψ, c * (2 * R)⁻¹.toNNReal ^ s, ?_, ?_, ?_, fun U hU => ?_⟩
  · rw [Measure.map_apply cψ.measurable hE.measurableSet, pre]; exact m0
  · rw [Measure.map_apply cψ.measurable .univ, preimage_univ,
      ← measure_add_measure_compl mE, m2, add_zero]
    exact m1
  · rw [Measure.map_apply cψ.measurable hE.measurableSet.compl, preimage_compl, pre]; exact m2
  · rw [Measure.map_apply cψ.measurable hU, pre]
    refine (m3 _ (by rw [← pre]; exact cψ.measurable hU)).trans ?_
    rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ hs.le, mul_assoc,
      ← ENNReal.mul_rpow_of_nonneg _ _ hs.le]
    gcongr
    exact lφ.ediam_image_le U

/-- Step 1. A compact set of a dimension above `t` carries a measure of finite energy. -/
theorem finite_energy {E : Set Plane} (hE : IsCompact E) {t : ℝ≥0} (ht : 0 < t) (h : t < dimH E) :
    ∃ μ : Measure Plane, 0 < μ E ∧ μ univ < ∞ ∧ μ Eᶜ = 0 ∧ energy t μ ≠ ∞ := by
  obtain ⟨s, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
  have hts : (t : ℝ) < s := by exact_mod_cast h1
  have t0 : (0 : ℝ) < t := by exact_mod_cast ht
  have pos : 0 < μH[(s : ℝ)] E := by rw [hausdorffMeasure_of_lt_dimH h2]; exact ENNReal.zero_lt_top
  obtain ⟨μ, c, m0, m1, m2, m3⟩ := frostman_scaled hE (t0.trans hts) pos
  obtain ⟨B, hB, bound⟩ := potential m1.ne t0 hts m3
  refine ⟨μ, m0, m1, m2, ne_top_of_le_ne_top (ENNReal.mul_ne_top hB m1.ne) ?_⟩
  exact (lintegral_mono bound).trans_eq (lintegral_const B)

/-! ### Step 3 -/

/-- The projection to the direction `θ`. -/
def p (θ : ℝ) (x : Plane) : ℝ := x 0 * Real.cos θ + x 1 * Real.sin θ

lemma p_continuous : Continuous fun q : ℝ × Plane => p q.1 q.2 := by unfold p; fun_prop

lemma p_polar (x y : Plane) : ∃ β, ∀ θ, edist (p θ x) (p θ y) =
    edist x y * ENNReal.ofReal |Real.cos (θ - β)| := by
  let z : ℂ := ⟨x 0 - y 0, x 1 - y 1⟩
  have hz : ‖z‖ = dist x y := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Complex.norm_eq_sqrt_sq_add_sq,
      Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  refine ⟨z.arg, fun θ => ?_⟩
  have c : ‖z‖ * Real.cos z.arg = x 0 - y 0 := Complex.norm_mul_cos_arg z
  have s : ‖z‖ * Real.sin z.arg = x 1 - y 1 := Complex.norm_mul_sin_arg z
  have e : p θ x - p θ y = ‖z‖ * Real.cos (θ - z.arg) := by
    rw [Real.cos_sub]
    unfold p
    linear_combination (-Real.cos θ) * c - Real.sin θ * s
  rw [edist_dist, edist_dist x y, ← ENNReal.ofReal_mul dist_nonneg, Real.dist_eq, e, abs_mul,
    abs_norm, hz]

def weight (t : ℝ) (θ : ℝ) : ℝ≥0∞ := ENNReal.ofReal |Real.cos θ| ^ (-t)

def κ (t : ℝ) : ℝ≥0∞ := ∫⁻ θ in Ioc 0 Real.pi, weight t θ

lemma weight_measurable (t : ℝ) : Measurable (weight t) :=
  (ENNReal.measurable_ofReal.comp (Real.continuous_cos.abs.measurable)).pow_const _

/-- The integral over a period does not depend on a shift. -/
lemma shift (t β : ℝ) : ∫⁻ θ in Ioc 0 Real.pi, weight t (θ - β) = κ t := by
  have per (θ : ℝ) : weight t (θ + Real.pi) = weight t θ := by
    simp [weight, Real.cos_add_pi]
  have h1 : ∫⁻ θ in Ioc 0 Real.pi, weight t (θ - β) =
      ∫⁻ θ in Ioc (-β) (-β + Real.pi), weight t θ := by
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
      ← lintegral_sub_right_eq_self ((Ioc (-β) (-β + Real.pi)).indicator (weight t)) β]
    refine lintegral_congr fun θ => ?_
    by_cases h : θ ∈ Ioc 0 Real.pi
    · rw [indicator_of_mem h, indicator_of_mem (show θ - β ∈ Ioc (-β) (-β + Real.pi) from
        ⟨by linarith [h.1], by linarith [h.2]⟩)]
    · rw [indicator_of_notMem h, indicator_of_notMem fun h' =>
        h ⟨by linarith [h'.1], by linarith [h'.2]⟩]
  rw [h1, κ]
  have inv (g : AddSubgroup.zmultiples Real.pi) (θ : ℝ) : weight t (g +ᵥ θ) = weight t θ := by
    obtain ⟨_, n, rfl⟩ := g
    change weight t (n • Real.pi + θ) = _
    rw [add_comm]
    exact (show Function.Periodic (weight t) Real.pi from per).zsmul n θ
  have := (isAddFundamentalDomain_Ioc Real.pi_pos (-β)).setLIntegral_eq
    (isAddFundamentalDomain_Ioc Real.pi_pos 0) (weight t) inv
  rwa [zero_add] at this

lemma κ_finite {t : ℝ} (ht : 0 < t) (ht1 : t < 1) : κ t ≠ ∞ := by
  -- a period around the zero `π/2` of the cosine is given already; there `|cos θ| ≥ 2|θ - π/2|/π`
  let μ : Measure ℝ := volume.restrict (Ioc 0 Real.pi)
  have hμ : ∀ U, MeasurableSet U → μ U ≤ (1 : ℝ≥0) * ediam U ^ (1 : ℝ) := fun U _ => by
    rw [ENNReal.coe_one, one_mul, ENNReal.rpow_one]
    exact (restrict_apply_le _ _).trans (Real.volume_le_diam U)
  obtain ⟨B, hB, bound⟩ := potential (μ := μ) (by simp [μ]) ht ht1 hμ
  let C : ℝ≥0∞ := ENNReal.ofReal (2 / Real.pi) ^ (-t)
  have hC : C ≠ ∞ := ENNReal.rpow_ne_top_of_ne_zero
    (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hC hB) ?_
  calc κ t ≤ ∫⁻ θ in Ioc 0 Real.pi, C * edist (Real.pi / 2) θ ^ (-t) := by
        refine setLIntegral_mono' measurableSet_Ioc fun θ hθ => ?_
        rw [weight, ← ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top (edist_ne_top _ _),
          edist_dist, ← ENNReal.ofReal_mul (by positivity), Real.dist_eq]
        refine rpow_anti (by linarith) (ENNReal.ofReal_le_ofReal ?_)
        rw [← Real.sin_pi_div_two_sub]
        exact Real.mul_abs_le_abs_sin (abs_le.mpr ⟨by linarith [hθ.2], by linarith [hθ.1]⟩)
    _ = C * ∫⁻ θ in Ioc 0 Real.pi, edist (Real.pi / 2) θ ^ (-t) :=
        lintegral_const_mul _ ((measurable_const.edist measurable_id).pow_const _)
    _ ≤ C * B := by gcongr; exact bound _

lemma κ_pos {t : ℝ} (ht : 0 < t) : κ t ≠ 0 := by
  have one : volume (Ioc 0 Real.pi) ≤ κ t := by
    rw [κ, ← setLIntegral_one]
    refine lintegral_mono fun θ => ?_
    simp only [weight, ENNReal.rpow_neg]
    refine ENNReal.one_le_inv.mpr (ENNReal.rpow_le_one ?_ ht.le)
    exact ENNReal.ofReal_le_one.mpr (Real.abs_cos_le_one θ)
  refine ((?_ : 0 < volume (Ioc 0 Real.pi)).trans_le one).ne'
  simp [Real.pi_pos]

/-- The integrand for the direction `θ`. -/
def K (t θ : ℝ) (x y : Plane) : ℝ≥0∞ := edist (p θ x) (p θ y) ^ (-t)

lemma K_measurable (t : ℝ) : Measurable fun q : (ℝ × Plane) × Plane => K t q.1.1 q.1.2 q.2 := by
  have h1 : Continuous fun q : (ℝ × Plane) × Plane => p q.1.1 q.1.2 :=
    p_continuous.comp (by fun_prop : Continuous fun q : (ℝ × Plane) × Plane => (q.1.1, q.1.2))
  have h2 : Continuous fun q : (ℝ × Plane) × Plane => p q.1.1 q.2 :=
    p_continuous.comp (by fun_prop : Continuous fun q : (ℝ × Plane) × Plane => (q.1.1, q.2))
  exact (h1.edist h2).measurable.pow_const _

lemma K_section (t : ℝ) (x : Plane) : Measurable (Function.uncurry fun θ y => K t θ x y) := by
  have h1 : Continuous fun q : ℝ × Plane => p q.1 x := by unfold p; fun_prop
  have h2 : Continuous fun q : ℝ × Plane => p q.1 q.2 := p_continuous
  exact (h1.edist h2).measurable.pow_const _

lemma energy_map (t θ : ℝ) (μ : Measure Plane) [IsFiniteMeasure μ] :
    energy t (μ.map (p θ)) = ∫⁻ x, ∫⁻ y, K t θ x y ∂μ ∂μ := by
  have cp : Continuous (p θ) := by unfold p; fun_prop
  have m2 : Measurable fun q : ℝ × ℝ => edist q.1 q.2 ^ (-t) := measurable_edist.pow_const _
  rw [energy, lintegral_map m2.lintegral_prod_right' cp.measurable]
  refine lintegral_congr fun x => ?_
  exact lintegral_map (m2.comp (measurable_prodMk_left (x := p θ x))) cp.measurable

/-- One pair of points; on the diagonal both sides are infinite. -/
lemma pair {t : ℝ} (ht : 0 < t) (x y : Plane) :
    ∫⁻ θ in Ioc 0 Real.pi, K t θ x y = κ t * edist x y ^ (-t) := by
  obtain ⟨β, hβ⟩ := p_polar x y
  rcases eq_or_ne x y with rfl | hne
  · simp only [K, edist_self, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr ht)]
    rw [ENNReal.mul_top (κ_pos ht), setLIntegral_const, ENNReal.top_mul]
    simp [Real.pi_pos]
  · have (θ : ℝ) : K t θ x y = edist x y ^ (-t) * weight t (θ - β) := by
      simp only [K, hβ, weight]
      exact ENNReal.mul_rpow_of_ne_top (edist_ne_top x y) ENNReal.ofReal_ne_top _
    simp only [this]
    rw [lintegral_const_mul (f := fun θ => weight t (θ - β)) _
        ((weight_measurable t).comp (measurable_id.sub_const β)), shift, mul_comm]

lemma mean_measurable (t : ℝ) (μ : Measure Plane) [IsFiniteMeasure μ] :
    Measurable fun q : ℝ × Plane => ∫⁻ y, K t q.1 q.2 y ∂μ :=
  (K_measurable t).lintegral_prod_right'

/-- The mean of the energies of the projections. -/
theorem mean_energy {t : ℝ} (ht : 0 < t) (μ : Measure Plane) [IsFiniteMeasure μ] :
    (Measurable fun θ => energy t (μ.map (p θ))) ∧
    ∫⁻ θ in Ioc 0 Real.pi, energy t (μ.map (p θ)) = κ t * energy t μ := by
  simp only [energy_map]
  refine ⟨(mean_measurable t μ).lintegral_prod_right', ?_⟩
  have m3 : Measurable fun q : Plane × Plane => edist q.1 q.2 ^ (-t) := measurable_edist.pow_const _
  -- exchange the integrals
  calc ∫⁻ θ in Ioc 0 Real.pi, ∫⁻ x, ∫⁻ y, K t θ x y ∂μ ∂μ
      = ∫⁻ x, (∫⁻ θ in Ioc 0 Real.pi, ∫⁻ y, K t θ x y ∂μ) ∂μ :=
        lintegral_lintegral_swap (mean_measurable t μ).aemeasurable
    _ = ∫⁻ x, ∫⁻ y, (∫⁻ θ in Ioc 0 Real.pi, K t θ x y) ∂μ ∂μ :=
        lintegral_congr fun x => lintegral_lintegral_swap (K_section t x).aemeasurable
    _ = ∫⁻ x, κ t * ∫⁻ y, edist x y ^ (-t) ∂μ ∂μ := by
        refine lintegral_congr fun x => ?_
        simp only [pair ht]
        have m : Measurable fun y : Plane => edist x y ^ (-t) :=
          (measurable_const.edist measurable_id).pow_const _
        exact lintegral_const_mul _ m
    _ = κ t * energy t μ := lintegral_const_mul _ m3.lintegral_prod_right'

/-! ### Step 4 -/

lemma p_lipschitz (θ : ℝ) : LipschitzWith 1 (p θ) := fun x y => by
  obtain ⟨β, hβ⟩ := p_polar x y
  rw [hβ, ENNReal.coe_one, one_mul]
  exact mul_le_of_le_one_right zero_le (ENNReal.ofReal_le_one.mpr (Real.abs_cos_le_one _))

/-- ana.fractals.projections.proof. Marstrand's theorem by Kaufman's method. -/
theorem marstrand {E : Set Plane} (hE : IsCompact E) :
    ∀ᵐ θ ∂volume.restrict (Ico 0 Real.pi), dimH (p θ '' E) = min (dimH E) 1 := by
  have upper (θ : ℝ) : dimH (p θ '' E) ≤ min (dimH E) 1 :=
    le_min ((p_lipschitz θ).dimH_image_le E) ((dimH_mono (subset_univ _)).trans_eq Real.dimH_univ)
  have each (t : ℝ≥0) (ht : 0 < t) (h : (t : ℝ≥0∞) < min (dimH E) 1) :
      ∀ᵐ θ ∂volume.restrict (Ioc 0 Real.pi), (t : ℝ≥0∞) ≤ dimH (p θ '' E) := by
    have t0 : (0 : ℝ) < t := by exact_mod_cast ht
    have t1 : (t : ℝ) < 1 := by exact_mod_cast h.trans_le (min_le_right _ _)
    obtain ⟨μ, m0, m1, m2, fin⟩ := finite_energy hE ht (h.trans_le (min_le_left _ _))
    have : IsFiniteMeasure μ := ⟨m1⟩
    obtain ⟨meas, mean⟩ := mean_energy t0 μ
    have ae := ae_lt_top meas (mean.trans_ne (ENNReal.mul_ne_top (κ_finite t0 t1) fin))
    filter_upwards [ae] with θ hθ
    have cp : Continuous (p θ) := (p_lipschitz θ).continuous
    have mE := (hE.image cp).measurableSet
    refine dim_of_energy mE (ν := μ.map (p θ)) ?_ ht hθ.ne
    rw [Measure.map_apply cp.measurable mE]
    exact m0.trans_le (measure_mono (subset_preimage_image _ _))
  rw [restrict_congr_set Ico_ae_eq_Ioc]
  -- a sequence of numbers `t`
  have all : ∀ᵐ θ ∂volume.restrict (Ioc 0 Real.pi), ∀ q : ℚ,
      0 < Real.toNNReal q → (Real.toNNReal q : ℝ≥0∞) < min (dimH E) 1 →
        (Real.toNNReal q : ℝ≥0∞) ≤ dimH (p θ '' E) := by
    refine ae_all_iff.mpr fun q => ?_
    by_cases h1 : 0 < Real.toNNReal q
    · by_cases h2 : (Real.toNNReal q : ℝ≥0∞) < min (dimH E) 1
      · filter_upwards [each _ h1 h2] with θ hθ _ _ using hθ
      · exact .of_forall fun _ _ h => (h2 h).elim
    · exact .of_forall fun _ h => (h1 h).elim
  filter_upwards [all] with θ hθ
  refine le_antisymm (upper θ) (le_of_forall_lt fun a ha => ?_)
  obtain ⟨q, _, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.mp ha
  exact h1.trans_le (hθ q (by exact_mod_cast (zero_le (a := a)).trans_lt h1) h2)

end
end Arche.Lessons.Fractals.Projections
