import Arche.Lessons.Conformal.Star
import Arche.Lessons.HardySpaces.Zeros
import Arche.Lessons.HardySpaces.Series

open MeasureTheory Filter Topology Set Metric Complex ComplexConjugate
open scoped ENNReal Real

namespace Arche.Lessons.HardySpaces.Means
noncomputable section
open Zeros Series

variable {f : ℂ → ℂ} {p R : ℝ}

lemma factor_sq (a z : ℂ) (R : ℝ) : ‖(R : ℂ) ^ 2 - conj a * z‖ ^ 2 =
    (R * ‖z - a‖) ^ 2 + (R ^ 2 - ‖a‖ ^ 2) * (R ^ 2 - ‖z‖ ^ 2) := by
  rw [mul_pow]
  simp only [← normSq_eq_norm_sq, normSq_apply, ← ofReal_pow, sub_re, sub_im, mul_re, mul_im,
    conj_re, conj_im, ofReal_re, ofReal_im]
  ring

lemma factor_le {a z : ℂ} (hR : 0 < R) (ha : ‖a‖ ≤ R) (hz : ‖z‖ ≤ R) :
    ‖z - a‖ ≤ ‖((R : ℂ) ^ 2 - conj a * z) / R‖ := by
  rw [norm_div, norm_real, Real.norm_of_nonneg hR.le, le_div_iff₀ hR, mul_comm]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [factor_sq]
  have h1 : 0 ≤ R ^ 2 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have h2 : 0 ≤ R ^ 2 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  nlinarith [mul_nonneg h1 h2]

lemma factor_eq {a z : ℂ} (hR : 0 < R) (hz : ‖z‖ = R) :
    ‖z - a‖ = ‖((R : ℂ) ^ 2 - conj a * z) / R‖ := by
  rw [norm_div, norm_real, Real.norm_of_nonneg hR.le, eq_div_iff hR.ne', mul_comm]
  rw [← sq_eq_sq₀ (by positivity) (norm_nonneg _), factor_sq, hz]
  ring

/-- Step 1. The factor `k = f / C` has a logarithm `l` on a disc a little larger than `|z| ≤ R`. -/
lemma frame_at (hf : DifferentiableOn ℂ f D) (nz : ∃ z ∈ D, f z ≠ 0) {ι : Type*} {a : ι → ℂ}
    (L : Lists a f) (h0 : 0 < R) (h1 : R < 1) (no : ∀ z, ‖z‖ = R → f z ≠ 0) :
    ∃ ρ > R, ∃ l : ℂ → ℂ, DifferentiableOn ℂ l (ball 0 ρ) ∧
      (∀ z, ‖z‖ ≤ R → ‖f z‖ ≤ ‖exp (l z)‖) ∧ (∀ z, ‖z‖ = R → ‖f z‖ = ‖exp (l z)‖) ∧
      ‖f 0‖ = (∏ i ∈ (finite_index hf nz L h1).toFinset, ‖a i‖ / R) * ‖exp (l 0)‖ := by
  let s := (finite_index hf nz L h1).toFinset
  have ms : ∀ i, i ∈ s ↔ ‖a i‖ ≤ R := fun i => by simp [s]
  obtain ⟨g, dg, eq, ord⟩ := divide hf nz L s
  let k : ℂ → ℂ := fun z => (∏ i ∈ s, ((R : ℂ) ^ 2 - conj (a i) * z) / R) * g z
  have dk : DifferentiableOn ℂ k D := by
    refine DifferentiableOn.mul ?_ dg
    exact DifferentiableOn.fun_finsetProd fun i _ => by fun_prop
  have small : ∀ i, ‖a i‖ ≤ R → ‖a i‖ < R := fun i h =>
    lt_of_le_of_ne h fun e => no _ e ((zero_iff hf L (L.1 i)).mpr ⟨i, rfl⟩)
  have kn : ∀ z, ‖z‖ ≤ R → k z ≠ 0 := by
    intro z hz
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i hi => ?_)
      (quotient_ne_zero hf nz L dg (mem_D.mpr (hz.trans_lt h1)) (ord z (mem_D.mpr (hz.trans_lt h1)))
        fun i hi => (ms i).mpr (hi ▸ hz))
    refine div_ne_zero (fun h => ?_) (by exact_mod_cast h0.ne')
    have := congrArg norm (sub_eq_zero.mp h)
    rw [norm_pow, norm_real, Real.norm_of_nonneg h0.le, norm_mul, RCLike.norm_conj] at this
    nlinarith [small i ((ms i).mp hi), norm_nonneg z, norm_nonneg (a i)]
  have oU : IsOpen (D ∩ k ⁻¹' {0}ᶜ) := dk.continuousOn.isOpen_inter_preimage openD isOpen_compl_singleton
  obtain ⟨δ, δ0, hδ⟩ := (isCompact_closedBall (0 : ℂ) R).exists_thickening_subset_open oU fun z hz => by
    have hz := mem_closedBall_zero_iff.mp hz
    exact ⟨mem_D.mpr (hz.trans_lt h1), kn z hz⟩
  rw [thickening_closedBall δ0 h0.le] at hδ
  obtain ⟨l, dl, hl⟩ := Conformal.Star.logarithm (f := k) isOpen_ball
    (mem_ball_self (by positivity : 0 < δ + R))
    ((convex_ball (0 : ℂ) (δ + R)).starConvex (mem_ball_self (by positivity)))
    (dk.mono fun z hz => (hδ hz).1) fun z hz => (hδ hz).2
  refine ⟨δ + R, by linarith, l, dl, fun z hz => ?_, fun z hz => ?_, ?_⟩
  · rw [← hl z (mem_ball_zero_iff.mpr (by linarith)), eq z, norm_mul, norm_mul, norm_prod, norm_prod]
    gcongr with i hi
    exact factor_le h0 ((ms i).mp hi) hz
  · rw [← hl z (mem_ball_zero_iff.mpr (by linarith)), eq z, norm_mul, norm_mul, norm_prod, norm_prod]
    congr 1
    exact Finset.prod_congr rfl fun i _ => factor_eq h0 hz
  · rw [← hl 0 (mem_ball_self (by positivity)), eq 0, norm_mul, norm_mul, norm_prod, norm_prod,
      ← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [zero_sub, norm_neg, mul_zero, sub_zero, norm_div, norm_pow, norm_real,
      Real.norm_of_nonneg h0.le]
    field_simp

lemma frame (hf : DifferentiableOn ℂ f D) (nz : ∃ z ∈ D, f z ≠ 0) (h0 : 0 < R) (h1 : R < 1)
    (no : ∀ z, ‖z‖ = R → f z ≠ 0) :
    ∃ ρ > R, ∃ l : ℂ → ℂ, DifferentiableOn ℂ l (ball 0 ρ) ∧
      (∀ z, ‖z‖ ≤ R → ‖f z‖ ≤ ‖exp (l z)‖) ∧ ∀ z, ‖z‖ = R → ‖f z‖ = ‖exp (l z)‖ := by
  obtain ⟨ι, a, L⟩ := exists_lists hf nz
  obtain ⟨ρ, hρ, l, dl, le, eq, -⟩ := frame_at hf nz L h0 h1 no
  exact ⟨ρ, hρ, l, dl, le, eq⟩

lemma exp_half (w : ℂ) (p : ℝ) : ‖exp (p / 2 * w)‖ ^ 2 = ‖exp w‖ ^ p := by
  rw [norm_exp, norm_exp, ← Real.exp_mul, ← Real.exp_natCast_mul]
  congr 1
  have : ((p : ℂ) / 2 * w).re = p / 2 * w.re := by
    rw [show (p : ℂ) / 2 = ((p / 2 : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]
  rw [this]; push_cast; ring

/-- Step 1. The function `h = k^(p/2)`. -/
lemma majorant (hp : 0 < p) (hf : DifferentiableOn ℂ f D) (nz : ∃ z ∈ D, f z ≠ 0) (h0 : 0 < R)
    (h1 : R < 1) (no : ∀ z, ‖z‖ = R → f z ≠ 0) :
    ∃ ρ > R, ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 ρ) ∧
      (∀ z, ‖z‖ ≤ R → ‖f z‖ ^ p ≤ ‖h z‖ ^ 2) ∧ ∀ z, ‖z‖ = R → ‖f z‖ ^ p = ‖h z‖ ^ 2 := by
  obtain ⟨ρ, hρ, l, dl, le, eq⟩ := frame hf nz h0 h1 no
  refine ⟨ρ, hρ, fun z => exp (p / 2 * l z), by fun_prop, fun z hz => ?_, fun z hz => ?_⟩
  · rw [exp_half]; exact Real.rpow_le_rpow (norm_nonneg _) (le z hz) hp.le
  · rw [exp_half, eq z hz]

/-- The radii `R` of the circles without zeros. -/
def Good (f : ℂ → ℂ) (R : ℝ) : Prop := R ∈ Ioo (0 : ℝ) 1 ∧ ∀ z, ‖z‖ = R → f z ≠ 0

lemma good_dense (hf : DifferentiableOn ℂ f D) (nz : ∃ z ∈ D, f z ≠ 0) {r R : ℝ} (h0 : 0 ≤ r)
    (h : r < R) (h1 : R ≤ 1) : ∃ t ∈ Ioo r R, Good f t := by
  obtain ⟨q, q1, q2⟩ := exists_between h
  have fin := (finite_zeros hf nz (q2.trans_le h1)).image norm
  obtain ⟨t, ht, hn⟩ := ((Ioo_infinite q1).sdiff fin).nonempty
  refine ⟨t, ⟨ht.1, ht.2.trans q2⟩, ⟨h0.trans_lt ht.1, (ht.2.trans q2).trans_le h1⟩, fun z hz hz0 => ?_⟩
  exact hn ⟨z, ⟨hz ▸ ht.2.le, hz0⟩, hz⟩

lemma good_tendsto (hf : DifferentiableOn ℂ f D) (nz : ∃ z ∈ D, f z ≠ 0) (R : ℝ) (h0 : 0 < R)
    (h1 : R ≤ 1) : ∃ u : ℕ → ℝ, (∀ n, u n < R ∧ Good f (u n)) ∧ Tendsto u atTop (𝓝[<] R) := by
  have : ∃ᶠ t in 𝓝[<] R, t < R ∧ Good f t := by
    rw [frequently_iff]
    intro U hU
    obtain ⟨l, hl, sub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).mp hU
    obtain ⟨t, ht, g⟩ := good_dense hf nz (le_max_right l 0) (max_lt hl h0) h1
    exact ⟨t, sub ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩, ht.2, g⟩
  obtain ⟨u, hu, g⟩ := exists_seq_forall_of_frequently this
  exact ⟨u, g, hu⟩

/-- The mean `∫ |f_r|^p dm`. -/
def mean (p : ℝ) (f : ℂ → ℂ) (r : ℝ) : ℝ := ∫ ζ, ‖dil f r ζ‖ ^ p ∂m

lemma cont_pow (hp : 0 < p) (hf : ContinuousOn f D) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    Continuous fun ζ => ‖dil f r ζ‖ ^ p :=
  (cont_dil hf hr).norm.rpow_const fun _ => Or.inr hp.le

lemma mean_cont (hp : 0 < p) (hf : ContinuousOn f D) : ContinuousOn (mean p f) (Ico 0 1) := by
  have h : ContinuousOn (Real.circleAverage (fun z => ‖f z‖ ^ p) 0) (Ico 0 1) := by
    refine Real.ContinuousOn.circleAverage ?_ fun r hr => hr.1
    refine (hf.norm.rpow_const fun _ _ => Or.inr hp.le).mono fun z hz => ?_
    simpa [mem_D] using hz.2
  refine h.congr fun r _ => ?_
  exact integral_m_circle (fun z => ‖f z‖ ^ p) r

lemma circ_norm {r : ℝ} (h : 0 ≤ r) (ζ : Circle) : ‖(r : ℂ) * ζ‖ = r := by
  simp [abs_of_nonneg h]

/-- Step 2, for the circles without zeros. -/
lemma mono_good (hp : 0 < p) (hf : DifferentiableOn ℂ f D) (nz : ∃ z ∈ D, f z ≠ 0) (g : Good f R)
    {r : ℝ} (h0 : 0 ≤ r) (hr : r ≤ R) : mean p f r ≤ mean p f R := by
  obtain ⟨ρ, hρ, h, dh, le, eq⟩ := majorant hp hf nz g.1.1 g.1.2 g.2
  have ch : ∀ t, 0 ≤ t → t ≤ R → Continuous (dil h t) := fun t t0 t1 =>
    dh.continuousOn.comp_continuous (by fun_prop) fun ζ => by
      rw [mem_ball_zero_iff, circ_norm t0]; linarith
  have S := fun t (t0 : 0 ≤ t) (t1 : t ≤ R) =>
    square_mean (fun z hz => tc_sum dh hz) t0 (t1.trans_lt hρ) (ch t t0 t1)
  calc mean p f r ≤ ∫ ζ, ‖dil h r ζ‖ ^ 2 ∂m :=
        integral_mono (cont_int (cont_pow hp hf.continuousOn ⟨h0, hr.trans_lt g.1.2⟩))
          (cont_int ((ch r h0 hr).norm.pow 2)) fun ζ => le _ (by rwa [circ_norm h0])
    _ ≤ ∫ ζ, ‖dil h R ζ‖ ^ 2 ∂m :=
        hasSum_le (fun n => by gcongr) (S r h0 hr) (S R g.1.1.le le_rfl)
    _ = mean p f R := integral_congr_ae (ae_of_all _ fun ζ => (eq _ (circ_norm g.1.1.le ζ)).symm)

/-- Step 2. Hardy's theorem on the means. -/
lemma mono (hp : 0 < p) (hf : DifferentiableOn ℂ f D) {r : ℝ} (h0 : 0 ≤ r) (hr : r ≤ R)
    (h1 : R < 1) : mean p f r ≤ mean p f R := by
  by_cases nz : ∃ z ∈ D, f z ≠ 0
  swap
  · push Not at nz
    have : ∀ t ∈ Ico (0 : ℝ) 1, mean p f t = 0 := fun t ht => by
      simp [mean, dil, fun ζ => nz _ (rcirc ht ζ), Real.zero_rpow hp.ne']
    rw [this r ⟨h0, hr.trans_lt h1⟩, this R ⟨h0.trans hr, h1⟩]
  rcases hr.eq_or_lt with rfl | hr
  · exact le_rfl
  obtain ⟨u, hu, tu⟩ := good_tendsto hf nz R (h0.trans_lt hr) h1.le
  have lim : Tendsto (fun n => mean p f (u n)) atTop (𝓝 (mean p f R)) :=
    ((mean_cont hp hf.continuousOn) R ⟨h0.trans hr.le, h1⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨tu.mono_right nhdsWithin_le_nhds,
        Eventually.of_forall fun n => ⟨(hu n).2.1.1.le, (hu n).2.1.2⟩⟩)
  refine ge_of_tendsto lim ?_
  filter_upwards [(tu.mono_right nhdsWithin_le_nhds).eventually (lt_mem_nhds hr)] with n hn
  exact mono_good hp hf nz (hu n).2 h0 hn.le

/-- The means and the norm in `ℝ≥0∞`. -/
lemma mean_enn (hp : 0 < p) (hf : ContinuousOn f D) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    eLpNorm (dil f r) (ENNReal.ofReal p) m ^ p = ENNReal.ofReal (mean p f r) := by
  have c := cont_dil hf hr
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top
    c.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp.ne', ENNReal.rpow_one, mean,
    ofReal_integral_eq_lintegral_ofReal (cont_int (cont_pow hp hf hr)) (ae_of_all _ fun _ => by positivity)]
  refine lintegral_congr fun ζ => ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

lemma mean_le (hp : 0 < p) (hf : ContinuousOn f D) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    ENNReal.ofReal (mean p f r) ≤ hnorm (ENNReal.ofReal p) f ^ p := by
  rw [← mean_enn hp hf hr]
  exact ENNReal.rpow_le_rpow (le_iSup₂ (f := fun (r : ℝ) (_ : r ∈ Ico (0 : ℝ) 1) =>
    eLpNorm (dil f r) (ENNReal.ofReal p) m) r hr) hp.le

/-- The supremum in the norm is a limit. -/
lemma limit (hp : 0 < p) (hf : DifferentiableOn ℂ f D) :
    Tendsto (fun r => eLpNorm (dil f r) (ENNReal.ofReal p) m) (𝓝[<] 1)
      (𝓝 (hnorm (ENNReal.ofReal p) f)) := by
  have mo : MonotoneOn (fun r => eLpNorm (dil f r) (ENNReal.ofReal p) m) (Ico 0 1) := by
    intro r hr s hs h
    have := ENNReal.ofReal_le_ofReal (mono hp hf hr.1 h hs.2)
    rw [← mean_enn hp hf.continuousOn hr, ← mean_enn hp hf.continuousOn hs] at this
    exact (ENNReal.rpow_le_rpow_iff hp).mp this
  refine tendsto_order.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨r, hr⟩ := lt_iSup_iff.mp hx
    obtain ⟨hr, h⟩ := lt_iSup_iff.mp hr
    filter_upwards [Ioo_mem_nhdsLT hr.2] with s hs
    exact h.trans_le (mo hr ⟨hr.1.trans hs.1.le, hs.2⟩ hs.1.le)
  · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with s hs
    exact (le_iSup₂ (f := fun (r : ℝ) (_ : r ∈ Ico (0 : ℝ) 1) =>
      eLpNorm (dil f r) (ENNReal.ofReal p) m) s hs).trans_lt hx

/-- Step 3, for the circles without zeros. -/
lemma point_good (hp : 0 < p) (hf : DifferentiableOn ℂ f D) (nz : ∃ z ∈ D, f z ≠ 0) (g : Good f R)
    {z : ℂ} (hz : z ∈ D) : ‖f (R * z)‖ ^ p ≤ mean p f R / (1 - ‖z‖ ^ 2) := by
  obtain ⟨ρ, hρ, h, dh, le, eq⟩ := majorant hp hf nz g.1.1 g.1.2 g.2
  have h0 := g.1.1
  have z1 := mem_D.mp hz
  have ch : Continuous (dil h R) := dh.continuousOn.comp_continuous (by fun_prop) fun ζ => by
      rw [mem_ball_zero_iff, circ_norm h0.le]; exact hρ
  have S := square_mean (fun z hz => tc_sum dh hz) h0.le hρ ch
  have E : ∫ ζ, ‖dil h R ζ‖ ^ 2 ∂m = mean p f R :=
    integral_congr_ae (ae_of_all _ fun ζ => (eq _ (circ_norm h0.le ζ)).symm)
  rw [E] at S
  have nRz : ‖(R : ℂ) * z‖ = R * ‖z‖ := by rw [norm_mul, norm_real, Real.norm_of_nonneg h0.le]
  have G : HasSum (fun n => (‖z‖ ^ n) ^ 2) (1 - ‖z‖ ^ 2)⁻¹ := by
    have := hasSum_geometric_of_lt_one (sq_nonneg ‖z‖) (by nlinarith [norm_nonneg z] : ‖z‖ ^ 2 < 1)
    simpa only [← pow_mul, mul_comm] using this
  have T := tc_sum dh (z := R * z) (by rw [mem_ball_zero_iff, nRz]; nlinarith [norm_nonneg z])
  -- the inequality of Cauchy and Schwarz
  have S' : HasSum (fun n => (‖tc h n‖ * R ^ n) ^ 2) (mean p f R) := by
    simpa only [mul_pow, ← pow_mul, mul_comm] using S
  have CS := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg (p := 2) (q := 2) .two_two
    (f := fun n => ‖tc h n‖ * R ^ n) (g := fun n => ‖z‖ ^ n) (fun n => by positivity)
    (fun n => by positivity) (by simpa using S'.summable) (by simpa using G.summable)
  have tn : ∀ n, ‖tc h n * (R * z) ^ n‖ = ‖tc h n‖ * R ^ n * ‖z‖ ^ n := fun n => by
    rw [norm_mul, norm_pow, nRz, mul_pow, mul_assoc]
  have B : ‖h (R * z)‖ ≤ (mean p f R) ^ (1 / 2 : ℝ) * ((1 - ‖z‖ ^ 2)⁻¹) ^ (1 / 2 : ℝ) := by
    rw [← T.tsum_eq]
    refine (norm_tsum_le_tsum_norm (by simpa only [tn] using CS.1)).trans ?_
    simp only [tn]
    simpa [S'.tsum_eq, G.tsum_eq] using CS.2
  have m0 : 0 ≤ mean p f R := S'.nonneg fun n => by positivity
  have z0 : 0 ≤ (1 - ‖z‖ ^ 2)⁻¹ := G.nonneg fun n => by positivity
  calc ‖f (R * z)‖ ^ p ≤ ‖h (R * z)‖ ^ 2 := le _ (by rw [nRz]; nlinarith [norm_nonneg z])
    _ ≤ ((mean p f R) ^ (1 / 2 : ℝ) * ((1 - ‖z‖ ^ 2)⁻¹) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = _ := by
      rw [mul_pow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sq_sqrt m0, Real.sq_sqrt z0,
        div_eq_mul_inv]

/-- Step 3. The bound for the value at a point. -/
lemma point (hp : 0 < p) (hf : DifferentiableOn ℂ f D) {z : ℂ} (hz : z ∈ D) :
    ENNReal.ofReal (‖f z‖ ^ p) ≤ hnorm (ENNReal.ofReal p) f ^ p / ENNReal.ofReal (1 - ‖z‖ ^ 2) := by
  by_cases nz : ∃ z ∈ D, f z ≠ 0
  swap
  · push Not at nz
    simp [nz z hz, Real.zero_rpow hp.ne']
  have pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, mem_D.mp hz]
  obtain ⟨u, hu, tu⟩ := good_tendsto hf nz 1 one_pos le_rfl
  have tu := tu.mono_right nhdsWithin_le_nhds
  have t1 : Tendsto (fun n => ((u n : ℝ) : ℂ) * z) atTop (𝓝 z) := by
    simpa using ((continuous_ofReal.tendsto 1).comp tu).mul_const z
  have lim : Tendsto (fun n => ENNReal.ofReal (‖f (u n * z)‖ ^ p)) atTop
      (𝓝 (ENNReal.ofReal (‖f z‖ ^ p))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      (((hf.continuousOn.continuousAt (openD.mem_nhds hz)).tendsto.comp t1).norm.rpow_const
        (Or.inr hp.le))
  refine le_of_tendsto lim (Eventually.of_forall fun n => ?_)
  refine (ENNReal.ofReal_le_ofReal (point_good hp hf nz (hu n).2 hz)).trans ?_
  rw [ENNReal.ofReal_div_of_pos pos]
  gcongr
  exact mean_le hp hf.continuousOn ⟨(hu n).2.1.1.le, (hu n).2.1.2⟩

/-- ana.hardy.means.proof. (a) The means grow with the radius, and the supremum in `‖f‖_p` is a
limit. (b) The bound for `|f(z)|^p`. -/
theorem means (hp : 0 < p) :
    (∀ f : ℂ → ℂ, DifferentiableOn ℂ f D →
      (∀ r R : ℝ, 0 ≤ r → r ≤ R → R < 1 →
        ∫ ζ, ‖dil f r ζ‖ ^ p ∂m ≤ ∫ ζ, ‖dil f R ζ‖ ^ p ∂m) ∧
      Tendsto (fun r => eLpNorm (dil f r) (ENNReal.ofReal p) m) (𝓝[<] 1)
        (𝓝 (hnorm (ENNReal.ofReal p) f))) ∧
    ∀ f : ℂ → ℂ, MemH (ENNReal.ofReal p) f → ∀ z ∈ D,
      ‖f z‖ ^ p ≤ (hnorm (ENNReal.ofReal p) f).toReal ^ p / (1 - ‖z‖ ^ 2) := by
  refine ⟨fun f hf => ⟨fun r R h0 h h1 => mono hp hf h0 h h1, limit hp hf⟩, fun f hf z hz => ?_⟩
  have pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, mem_D.mp hz]
  have h := point hp hf.1 hz
  have e : hnorm (ENNReal.ofReal p) f ^ p / ENNReal.ofReal (1 - ‖z‖ ^ 2)
      = ENNReal.ofReal ((hnorm (ENNReal.ofReal p) f).toReal ^ p / (1 - ‖z‖ ^ 2)) := by
    rw [ENNReal.ofReal_div_of_pos pos, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le,
      ENNReal.ofReal_toReal hf.2.ne]
  rw [e] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

end
end Arche.Lessons.HardySpaces.Means
