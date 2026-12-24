import Arche.Lessons.LebesgueMeasure.Maximal
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.InfiniteEndpoint

/-!
# Fractional integration on the line

Step 4 of `ana.restriction.stein-tomas.proof`. All functions have values in `[0, ∞]`.
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology

namespace Arche.Lessons.Multipliers.Fractional
noncomputable section

/-- The maximal function. -/
def M (g : ℝ → ℂ) (x : ℝ) : ℝ≥0∞ :=
  ⨆ r : ℝ, ⨆ _ : 0 < r, (∫⁻ y in ball x r, ‖g y‖ₑ) / volume (ball x r)

lemma M_eq (g : ℝ → ℂ) : M g =
    LebesgueMeasure.Maximal.maximal volume (volume.withDensity fun x => ‖g x‖ₑ) := by
  ext x
  simp only [M, LebesgueMeasure.Maximal.maximal, withDensity_apply _ measurableSet_ball]

lemma M_meas (g : ℝ → ℂ) : Measurable (M g) := by
  refine measurable_of_Ioi fun t => ?_
  rcases eq_or_ne t ⊤ with rfl | ht
  · simp
  · rw [M_eq]; exact (LebesgueMeasure.Maximal.level_open _ _ ht).measurableSet

lemma ball_le (g : ℝ → ℂ) (x : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫⁻ y in ball x r, ‖g y‖ₑ ≤ ENNReal.ofReal (2 * r) * M g x := by
  have := le_iSup₂ (f := fun (r : ℝ) (_ : 0 < r) =>
    (∫⁻ y in ball x r, ‖g y‖ₑ) / volume (ball x r)) r hr
  rw [Real.volume_ball, ENNReal.div_le_iff (by simpa using hr) ENNReal.ofReal_ne_top, mul_comm] at this
  exact this

/-- The bound for the maximal function, by `ana.sobolev.marcinkiewicz`. -/
lemma M_bound : ∃ C : ℝ≥0, ∀ g : ℝ → ℂ, AEMeasurable g volume →
    ∫⁻ x, M g x ^ (6 / 5 : ℝ) ≤ C * ∫⁻ x, ‖g x‖ₑ ^ (6 / 5 : ℝ) := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ≥0, (A : ℝ≥0∞) = LebesgueMeasure.Maximal.factor ℝ :=
    ⟨3, by simp [LebesgueMeasure.Maximal.factor]⟩
  refine ⟨Real.toNNReal ((6 / 5) * (1 / 2 : ℝ) ^ (1 - 6 / 5 : ℝ) / (6 / 5 - 1)) *
    (Real.toNNReal (1 / 2)⁻¹ * A), fun g hg => ?_⟩
  have := TauCeti.lintegral_rpow_le_of_mul_meas_lt_le_of_le_eLpNormEssSup (T := M) (v := g)
    (μ := volume) (ν := volume) (A := A) (p := 6 / 5) (b := 1) (c := 1 / 2) (d := 1 / 2) hg
    (M_meas g).aemeasurable (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun g h mg _ => .of_forall fun x => ?_) (fun g mg s => ?_) (fun g _ => .of_forall fun x => ?_)
  · simpa only [ENNReal.coe_mul, ENNReal.ofReal] using this
  · refine iSup₂_le fun r hr => ?_
    refine le_trans ?_ (add_le_add
      (le_iSup₂ (f := fun (r : ℝ) (_ : 0 < r) => (∫⁻ y in ball x r, ‖g y‖ₑ) / volume (ball x r)) r hr)
      (le_iSup₂ (f := fun (r : ℝ) (_ : 0 < r) => (∫⁻ y in ball x r, ‖h y‖ₑ) / volume (ball x r)) r hr))
    rw [← ENNReal.add_div, ← lintegral_add_left' mg.eNorm.restrict]
    gcongr with y
    exact eNorm_add_le _ _
  · rcases eq_or_ne s 0 with rfl | s0
    · simp
    rcases eq_or_ne s ⊤ with rfl | st
    · simp
    by_cases hi : ∫⁻ x, ‖g x‖ₑ = ⊤
    · have : (A : ℝ≥0∞) ≠ 0 := by rw [hA]; simp [LebesgueMeasure.Maximal.factor]
      rw [hi, ENNReal.mul_top this]; exact le_top
    · have int : Integrable g := ⟨mg.aestronglyMeasurable, lt_top_iff_ne_top.2 hi⟩
      have := (LebesgueMeasure.Maximal.maximal_inequality (μ := volume) int
        (pos_iff_ne_zero.2 s0) st).2
      rw [hA]
      calc s * volume {y | s < M g y} ≤ s * (LebesgueMeasure.Maximal.factor ℝ *
            ((∫⁻ y, ‖g y‖ₑ) / s)) := by gcongr; exact this
        _ = LebesgueMeasure.Maximal.factor ℝ * (s * ((∫⁻ y, ‖g y‖ₑ) / s)) := by ring
        _ = _ := by rw [ENNReal.mul_div_cancel s0 st]
  · rw [ENNReal.ofReal_one, one_mul]
    refine iSup₂_le fun r hr => ?_
    refine ENNReal.div_le_of_le_mul ?_
    calc ∫⁻ y in ball x r, ‖g y‖ₑ ≤ ∫⁻ _y in ball x r, eLpNormEssSup g volume :=
          lintegral_mono_ae (ae_restrict_of_ae ae_le_eLpNormEssSup)
      _ = _ := by rw [setLIntegral_const]

/-- The kernel `|t|^(-1/3)`. -/
def w (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (|t| ^ (-(1 / 3) : ℝ))

lemma w_meas : Measurable w := by unfold w; fun_prop

/-- `J(t) = ∫ |t - t'|^(-1/3) a(t') dt'`. -/
def J (a : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ := ∫⁻ s, w (t - s) * a s

/-- The part near `t`, cut into shells. -/
lemma near : ∃ c : ℝ, 0 < c ∧ ∀ (g : ℝ → ℂ) (t r : ℝ), 0 < r →
    ∫⁻ s in ball t r, w (t - s) * ‖g s‖ₑ ≤ ENNReal.ofReal (c * r ^ (2 / 3 : ℝ)) * M g t := by
  let q : ℝ := (1 / 2) ^ (2 / 3 : ℝ)
  have q0 : 0 < q := by positivity
  have q1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  let b : ℝ := 4 * 2 ^ (1 / 3 : ℝ)
  refine ⟨b * (1 - q)⁻¹, by have := sub_pos.2 q1; positivity, fun g t r hr => ?_⟩
  let U (i : ℕ) : Set ℝ := {s | (1 / 2 : ℝ) ^ (i + 1) * r < |t - s| ∧ |t - s| ≤ (1 / 2 : ℝ) ^ i * r}
  have cover : ball t r ⊆ {t} ∪ ⋃ i, U i := by
    intro s hs
    rcases eq_or_ne s t with rfl | ne
    · exact .inl rfl
    right
    have h0 : 0 < |t - s| := abs_pos.2 (sub_ne_zero.2 ne.symm)
    have h1 : |t - s| < r := by rwa [mem_ball, dist_comm, Real.dist_eq] at hs
    obtain ⟨i, h2, h3⟩ := exists_nat_pow_near_of_lt_one (x := |t - s| / r) (y := 1 / 2)
      (by positivity) ((div_le_one hr).2 h1.le) (by norm_num) (by norm_num)
    exact mem_iUnion.2 ⟨i, (lt_div_iff₀ hr).1 h2, (div_le_iff₀ hr).1 h3⟩
  have part (i : ℕ) : ∫⁻ s in U i, w (t - s) * ‖g s‖ₑ ≤
      ENNReal.ofReal (b * r ^ (2 / 3 : ℝ) * q ^ i) * M g t := by
    let ρ : ℝ := (1 / 2) ^ i * r
    have ρ0 : 0 < ρ := by positivity
    have e : (1 / 2 : ℝ) ^ (i + 1) * r = ρ / 2 := by simp only [ρ, pow_succ]; ring
    have num : (ρ / 2) ^ (-(1 / 3) : ℝ) * (2 * (2 * ρ)) = b * r ^ (2 / 3 : ℝ) * q ^ i := by
      have h1 : (ρ / 2) ^ (-(1 / 3) : ℝ) = 2 ^ (1 / 3 : ℝ) * ρ ^ (-(1 / 3) : ℝ) := by
        rw [Real.div_rpow ρ0.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul, mul_comm]
      have h2 : ρ ^ (-(1 / 3) : ℝ) * ρ = ρ ^ (2 / 3 : ℝ) := by
        nth_rw 2 [← Real.rpow_one ρ]; rw [← Real.rpow_add ρ0]; norm_num
      have h3 : ρ ^ (2 / 3 : ℝ) = r ^ (2 / 3 : ℝ) * q ^ i := by
        simp only [ρ, q]
        rw [Real.mul_rpow (by positivity) hr.le, ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm (i : ℝ), mul_comm]
      rw [h1]
      calc _ = 4 * 2 ^ (1 / 3 : ℝ) * (ρ ^ (-(1 / 3) : ℝ) * ρ) := by ring
        _ = _ := by rw [h2, h3]; ring
    have sub : U i ⊆ ball t (2 * ρ) := fun s hs => by
      rw [mem_ball, dist_comm, Real.dist_eq]
      exact hs.2.trans_lt (by change ρ < 2 * ρ; linarith)
    have mU : MeasurableSet (U i) := by
      have c : Continuous fun s : ℝ => |t - s| := by fun_prop
      exact (measurableSet_lt measurable_const c.measurable).inter
        (measurableSet_le c.measurable measurable_const)
    calc ∫⁻ s in U i, w (t - s) * ‖g s‖ₑ
        ≤ ∫⁻ s in U i, ENNReal.ofReal ((ρ / 2) ^ (-(1 / 3) : ℝ)) * ‖g s‖ₑ := by
          refine setLIntegral_mono' mU fun s hs => ?_
          gcongr
          refine ENNReal.ofReal_le_ofReal ?_
          have := hs.1
          rw [e] at this
          exact Real.rpow_le_rpow_of_nonpos (by positivity) this.le (by norm_num)
      _ = ENNReal.ofReal ((ρ / 2) ^ (-(1 / 3) : ℝ)) * ∫⁻ s in U i, ‖g s‖ₑ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((ρ / 2) ^ (-(1 / 3) : ℝ)) * (ENNReal.ofReal (2 * (2 * ρ)) * M g t) := by
          gcongr
          exact (lintegral_mono_set sub).trans (ball_le g t (by positivity))
      _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), num]
  have geo : HasSum (fun i : ℕ => b * r ^ (2 / 3 : ℝ) * q ^ i) (b * r ^ (2 / 3 : ℝ) * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one q0.le q1).mul_left _
  calc ∫⁻ s in ball t r, w (t - s) * ‖g s‖ₑ
      ≤ ∫⁻ s in {t} ∪ ⋃ i, U i, w (t - s) * ‖g s‖ₑ := lintegral_mono_set cover
    _ ≤ ∫⁻ s in ⋃ i, U i, w (t - s) * ‖g s‖ₑ := by
        refine (lintegral_union_le _ _ _).trans ?_
        simp
    _ ≤ ∑' i, ∫⁻ s in U i, w (t - s) * ‖g s‖ₑ := lintegral_iUnion_le _ _
    _ ≤ ∑' i, ENNReal.ofReal (b * r ^ (2 / 3 : ℝ) * q ^ i) * M g t := tsum_le_tsum part
    _ = _ := by
        rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity)
          geo.summable, geo.tsum_eq]
        congr 2; ring

/-- `∫ |s|^(-2)` over `|s| ≥ r` is `2/r`. -/
lemma tail {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ∫⁻ s in (ball t r)ᶜ, w (t - s) ^ (6 : ℝ) = ENNReal.ofReal (2 / r) := by
  have p (s : ℝ) (hs : 0 < s) : w s ^ (6 : ℝ) = ENNReal.ofReal (s ^ (-2 : ℝ)) := by
    rw [w, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_mul (abs_nonneg _),
      abs_of_pos hs]
    norm_num
  have even (s) : w (-s) = w s := by simp [w]
  have one : ∫⁻ s in Ioi r, w s ^ (6 : ℝ) = ENNReal.ofReal (1 / r) := by
    rw [setLIntegral_congr_fun measurableSet_Ioi fun s hs => p s (hr.trans hs),
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt (by norm_num) hr)
        ((ae_restrict_mem measurableSet_Ioi).mono fun s hs =>
          Real.rpow_nonneg (hr.trans hs).le _),
      integral_Ioi_rpow_of_lt (by norm_num) hr]
    congr 1
    rw [show (-2 + 1 : ℝ) = -1 by norm_num, Real.rpow_neg_one]; ring
  have right : ∫⁻ s in Iic (t - r), w (t - s) ^ (6 : ℝ) = ENNReal.ofReal (1 / r) := by
    rw [← one, ← setLIntegral_congr (Ioi_ae_eq_Ici (a := r)).symm]
    have := (Measure.measurePreserving_sub_left volume t).setLIntegral_comp_preimage
      (s := Ici r) measurableSet_Ici (f := fun s => w s ^ (6 : ℝ)) (w_meas.pow_const _)
    rw [← this]
    congr 2
    ext s; simp only [mem_Iic, mem_preimage, mem_Ici]; constructor <;> intro h <;> linarith
  have left : ∫⁻ s in Ici (t + r), w (t - s) ^ (6 : ℝ) = ENNReal.ofReal (1 / r) := by
    rw [← one, ← setLIntegral_congr (Ioi_ae_eq_Ici (a := r)).symm]
    have := (measurePreserving_sub_right volume t).setLIntegral_comp_preimage
      (s := Ici r) measurableSet_Ici (f := fun s => w s ^ (6 : ℝ)) (w_meas.pow_const _)
    rw [← this]
    simp_rw [← even (t - _), neg_sub]
    congr 2
    ext s; simp only [mem_preimage, mem_Ici]; constructor <;> intro h <;> linarith
  have split : (ball t r)ᶜ = Iic (t - r) ∪ Ici (t + r) := by
    ext s
    simp only [mem_compl_iff, mem_ball, Real.dist_eq, not_lt, mem_union, mem_Iic, mem_Ici, le_abs]
    constructor <;> rintro (h | h)
    · right; linarith
    · left; linarith
    · right; linarith
    · left; linarith
  rw [split, lintegral_union measurableSet_Ici, right, left, ← ENNReal.ofReal_add (by positivity)
    (by positivity)]
  · congr 1; ring
  · exact Set.disjoint_left.2 fun s (h : s ≤ t - r) (h' : t + r ≤ s) => by linarith

/-- The part far from `t`, by Hölder's inequality. -/
lemma far {a : ℝ → ℝ≥0∞} (ha : Measurable a) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ∫⁻ s in (ball t r)ᶜ, w (t - s) * a s ≤
      ENNReal.ofReal ((2 / r) ^ (1 / 6 : ℝ)) * (∫⁻ s, a s ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ) := by
  have := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (ball t r)ᶜ) (p := 6) (q := 6 / 5)
    (by constructor <;> norm_num) (f := fun s => w (t - s)) (g := a)
    (w_meas.comp (measurable_const.sub measurable_id)).aemeasurable ha.aemeasurable
  refine this.trans ?_
  rw [tail hr, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    show (1 / (6 / 5) : ℝ) = 5 / 6 by norm_num]
  gcongr
  exact Measure.restrict_le_self

/-- The choice of `r`: the bound for `J` at one point. -/
lemma point : ∃ K : ℝ≥0, ∀ g : ℝ → ℂ, Measurable g → ∀ N : ℝ≥0∞, N = ∫⁻ s, ‖g s‖ₑ ^ (6 / 5 : ℝ) →
    N ≠ 0 → N ≠ ⊤ → ∀ t, J (fun s => ‖g s‖ₑ) t ^ (6 : ℝ) ≤
      K * N ^ (4 : ℝ) * M g t ^ (6 / 5 : ℝ) := by
  obtain ⟨c, c0, hc⟩ := near
  refine ⟨Real.toNNReal ((c + 2 ^ (1 / 6 : ℝ)) ^ (6 : ℝ)), fun g mg N hN N0 Nt t => ?_⟩
  have K0 : 0 < (c + 2 ^ (1 / 6 : ℝ)) ^ (6 : ℝ) := by positivity
  rcases eq_or_ne (M g t) ⊤ with Mt | Mt
  · rw [Mt, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.mul_top]
    · exact le_top
    · exact mul_ne_zero (by simpa using K0) (by simp [N0])
  have M0 : M g t ≠ 0 := fun h => by
    refine N0 (hN.trans ?_)
    have z (i : ℕ) : ∀ᵐ s ∂volume.restrict (ball t (i + 1)), ‖g s‖ₑ = 0 := by
      have := ball_le g t (r := i + 1) (by positivity)
      rw [h, mul_zero, nonpos_iff_eq_zero, lintegral_eq_zero_iff mg.eNorm] at this
      exact this
    have u : (⋃ i : ℕ, ball t ((i : ℝ) + 1)) = univ := eq_univ_of_forall fun s => by
      obtain ⟨i, hi⟩ := exists_nat_gt (dist s t)
      exact mem_iUnion.2 ⟨i, by rw [mem_ball]; linarith⟩
    have := (ae_restrict_iUnion_iff _ _).2 z
    rw [u, Measure.restrict_univ] at this
    rw [lintegral_congr_ae (this.mono fun s hs => by rw [hs])]
    simp
  let m := (M g t).toReal
  let l := N.toReal
  have m0 : 0 < m := ENNReal.toReal_pos M0 Mt
  have l0 : 0 < l := ENNReal.toReal_pos N0 Nt
  have em : M g t = ENNReal.ofReal m := (ENNReal.ofReal_toReal Mt).symm
  have el : N = ENNReal.ofReal l := (ENNReal.ofReal_toReal Nt).symm
  let r : ℝ := l / m ^ (6 / 5 : ℝ)
  have r0 : 0 < r := by positivity
  have e1 : r ^ (2 / 3 : ℝ) * m = l ^ (2 / 3 : ℝ) * m ^ (1 / 5 : ℝ) := by
    simp only [r]
    rw [Real.div_rpow l0.le (by positivity), ← Real.rpow_mul m0.le, div_mul_eq_mul_div, mul_div_assoc]
    congr 1
    nth_rw 1 [← Real.rpow_one m]; rw [← Real.rpow_sub m0]; norm_num
  have e2 : (2 / r) ^ (1 / 6 : ℝ) * l ^ (5 / 6 : ℝ) =
      2 ^ (1 / 6 : ℝ) * (l ^ (2 / 3 : ℝ) * m ^ (1 / 5 : ℝ)) := by
    have : 2 / r = 2 * m ^ (6 / 5 : ℝ) * l ^ (-1 : ℝ) := by
      simp only [r]; rw [Real.rpow_neg_one]; field_simp
    rw [this, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity)
      (by positivity), ← Real.rpow_mul m0.le, ← Real.rpow_mul l0.le, mul_assoc,
      ← Real.rpow_add l0]
    norm_num; ring
  have h : J (fun s => ‖g s‖ₑ) t ≤
      ENNReal.ofReal ((c + 2 ^ (1 / 6 : ℝ)) * (l ^ (2 / 3 : ℝ) * m ^ (1 / 5 : ℝ))) := by
    calc J (fun s => ‖g s‖ₑ) t = (∫⁻ s in ball t r, w (t - s) * ‖g s‖ₑ) +
          ∫⁻ s in (ball t r)ᶜ, w (t - s) * ‖g s‖ₑ := (lintegral_add_compl _ measurableSet_ball).symm
      _ ≤ ENNReal.ofReal (c * r ^ (2 / 3 : ℝ)) * M g t +
          ENNReal.ofReal ((2 / r) ^ (1 / 6 : ℝ)) * N ^ (5 / 6 : ℝ) := by
          rw [hN]; exact add_le_add (hc g t r r0) (far mg.eNorm r0 t)
      _ = _ := by
          rw [em, el, ENNReal.ofReal_rpow_of_pos l0, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity), e2, mul_assoc, e1]
          congr 1; ring
  refine (ENNReal.rpow_le_rpow h (by norm_num)).trans_eq ?_
  rw [em, el, ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_rpow_of_pos l0,
    ENNReal.ofReal_rpow_of_pos m0]
  change _ = ENNReal.ofReal _ * _ * _
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul l0.le, ← Real.rpow_mul m0.le]
  norm_num; ring

/-- Step 4: `‖J‖₆ ≤ C ‖a‖_(6/5)`, written for the integrals of the powers. -/
theorem frac : ∃ C : ℝ≥0, ∀ a : ℝ → ℝ≥0∞, Measurable a →
    ∫⁻ t, J a t ^ (6 : ℝ) ≤ C * (∫⁻ s, a s ^ (6 / 5 : ℝ)) ^ (5 : ℝ) := by
  obtain ⟨K, hK⟩ := point
  obtain ⟨A, hA⟩ := M_bound
  refine ⟨K * A + 1, fun a ha => ?_⟩
  set N := ∫⁻ s, a s ^ (6 / 5 : ℝ) with hN
  rcases eq_or_ne N ⊤ with Nt | Nt
  · rw [Nt, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.mul_top (by simp)]; exact le_top
  have ap : Measurable fun s => a s ^ (6 / 5 : ℝ) := ha.pow_const _
  rcases eq_or_ne N 0 with N0 | N0
  · have z : a =ᵐ[volume] 0 := ((lintegral_eq_zero_iff ap).1 N0).mono fun s hs =>
      (ENNReal.rpow_eq_zero_iff_of_pos (by norm_num)).1 hs
    have : ∀ t, J a t = 0 := fun t => by
      rw [J, lintegral_congr_ae (g := fun _ => 0) (z.mono fun s hs => by
        simp only [hs, Pi.zero_apply, mul_zero]), lintegral_zero]
    simp [this]
  let g : ℝ → ℂ := fun s => ((a s).toReal : ℂ)
  have mg : Measurable g := Complex.measurable_ofReal.comp ha.ennreal_toReal
  have fin : ∀ᵐ s, a s ≠ ⊤ := (ae_lt_top ap Nt).mono fun s hs h => by simp [h] at hs
  have eq : ∀ᵐ s, ‖g s‖ₑ = a s := fin.mono fun s hs => by
    rw [← ofReal_norm]; simp [g, ENNReal.ofReal_toReal hs]
  have eN : N = ∫⁻ s, ‖g s‖ₑ ^ (6 / 5 : ℝ) := lintegral_congr_ae (eq.mono fun s hs => by simp only [hs])
  have eJ (t) : J a t = J (fun s => ‖g s‖ₑ) t := lintegral_congr_ae (eq.mono fun s hs => by simp only [hs])
  calc ∫⁻ t, J a t ^ (6 : ℝ) ≤ ∫⁻ t, K * N ^ (4 : ℝ) * M g t ^ (6 / 5 : ℝ) :=
        lintegral_mono fun t => by rw [eJ]; exact hK g mg N eN N0 Nt t
    _ = K * N ^ (4 : ℝ) * ∫⁻ t, M g t ^ (6 / 5 : ℝ) := lintegral_const_mul _ ((M_meas g).pow_const _)
    _ ≤ K * N ^ (4 : ℝ) * (A * N) := by
        gcongr; rw [eN]; exact hA g mg.aemeasurable
    _ = (K * A : ℝ≥0) * N ^ (5 : ℝ) := by
        have : N ^ (5 : ℝ) = N ^ (4 : ℝ) * N := by
          nth_rw 3 [← ENNReal.rpow_one N]; rw [← ENNReal.rpow_add _ _ N0 Nt]; norm_num
        rw [this]; push_cast; ring
    _ ≤ _ := by gcongr; exact le_self_add

end
end Arche.Lessons.Multipliers.Fractional
