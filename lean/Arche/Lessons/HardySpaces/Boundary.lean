import Arche.Lessons.HardySpaces.Blaschke
import Mathlib.Analysis.Complex.CoveringMap

/-! # Boundary values of functions in Hardy spaces -/

open MeasureTheory Filter Topology Set Metric Complex ComplexConjugate
open scoped ENNReal NNReal Real

namespace Arche.Lessons.HardySpaces.Boundary
noncomputable section
open Series Kernel Approach BlaschkeProduct Blaschke

variable {f : ℂ → ℂ} {fs g : Circle → ℂ} {p : ℝ≥0∞} {q : ℝ}

/-! ### Fatou's lemma with a moving majorant -/

/-- If `0 ≤ F_r ≤ G_r`, `F_r → 0`, `G_r → G` and `∫ G_r → ∫ G < ∞`, then `∫ F_r → 0`: Fatou's lemma
for `G_r - F_r`. -/
lemma moving {l : Filter ℝ} [l.IsCountablyGenerated] {F G : ℝ → Circle → ℝ≥0∞}
    {G0 : Circle → ℝ≥0∞} (mF : ∀ᶠ r in l, AEMeasurable (F r) m) (mG : ∀ᶠ r in l, AEMeasurable (G r) m)
    (le : ∀ᶠ r in l, ∀ᵐ ζ ∂m, F r ζ ≤ G r ζ) (lF : ∀ᵐ ζ ∂m, Tendsto (fun r => F r ζ) l (𝓝 0))
    (lG : ∀ᵐ ζ ∂m, Tendsto (fun r => G r ζ) l (𝓝 (G0 ζ)))
    (li : Tendsto (fun r => ∫⁻ ζ, G r ζ ∂m) l (𝓝 (∫⁻ ζ, G0 ζ ∂m))) (fin : ∫⁻ ζ, G0 ζ ∂m ≠ ∞) :
    Tendsto (fun r => ∫⁻ ζ, F r ζ ∂m) l (𝓝 0) := by
  classical
  rcases l.eq_or_neBot with rfl | ne
  · exact tendsto_bot
  let K : ℝ → Circle → ℝ≥0∞ := fun r =>
    if AEMeasurable (fun ζ => G r ζ - F r ζ) m then fun ζ => G r ζ - F r ζ else 0
  have mK : ∀ r, AEMeasurable (K r) m := fun r => by
    by_cases h : AEMeasurable (fun ζ => G r ζ - F r ζ) m
    · simp only [K, ite_eq_left h]; exact h
    · simp only [K, ite_eq_right h]; exact aemeasurable_const
  have eK : ∀ᶠ r in l, K r = fun ζ => G r ζ - F r ζ := by
    filter_upwards [mF, mG] with r h1 h2
    exact ite_eq_left (h2.sub h1)
  have fa : ∫⁻ ζ, G0 ζ ∂m ≤ liminf (fun r => ∫⁻ ζ, K r ζ ∂m) l := by
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (lintegral_liminf_le' mK)
    filter_upwards [lF, lG] with ζ h1 h2
    have := ENNReal.Tendsto.sub h2 h1 (Or.inr ENNReal.zero_ne_top)
    rw [tsub_zero] at this
    exact ((this.congr' (eK.mono fun r h => by rw [h])).liminf_eq).symm
  set c := ∫⁻ ζ, G0 ζ ∂m
  have lm : Tendsto (fun r => min (∫⁻ ζ, K r ζ ∂m) c) l (𝓝 c) := by
    refine tendsto_order.mpr ⟨fun y hy => ?_, fun y hy => ?_⟩
    · exact (eventually_lt_of_lt_liminf (hy.trans_le fa)).mono fun r h => lt_min h hy
    · exact Eventually.of_forall fun r => (min_le_right _ _).trans_lt hy
  have key := ENNReal.Tendsto.sub li lm (Or.inl fin)
  rw [tsub_self] at key
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds key
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [mF, le, eK, li.eventually (gt_mem_nhds (lt_top_iff_ne_top.mpr fin))]
    with r h1 h2 h3 h4
  have s : ∫⁻ ζ, F r ζ ∂m + ∫⁻ ζ, K r ζ ∂m = ∫⁻ ζ, G r ζ ∂m := by
    rw [← lintegral_add_left' h1]
    refine lintegral_congr_ae ?_
    filter_upwards [h2] with ζ h
    rw [h3]; exact add_tsub_cancel_of_le h
  have k : ∫⁻ ζ, K r ζ ∂m ≠ ∞ := ((s ▸ le_add_self).trans_lt h4).ne
  exact (ENNReal.le_sub_of_add_le_right k s.le).trans (tsub_le_tsub_left (min_le_left _ _) _)

/-- The same for `|A_r - A|`: the integrals converge. -/
lemma moving' {l : Filter ℝ} [l.IsCountablyGenerated] {A G : ℝ → Circle → ℝ≥0∞}
    {A0 G0 : Circle → ℝ≥0∞} (mA : ∀ᶠ r in l, AEMeasurable (A r) m) (mA0 : AEMeasurable A0 m)
    (mG : ∀ᶠ r in l, AEMeasurable (G r) m) (mG0 : AEMeasurable G0 m)
    (le : ∀ᶠ r in l, ∀ᵐ ζ ∂m, A r ζ ≤ G r ζ) (le0 : ∀ᵐ ζ ∂m, A0 ζ ≤ G0 ζ)
    (lA : ∀ᵐ ζ ∂m, Tendsto (fun r => A r ζ) l (𝓝 (A0 ζ))) (fA : ∀ᵐ ζ ∂m, A0 ζ ≠ ∞)
    (lG : ∀ᵐ ζ ∂m, Tendsto (fun r => G r ζ) l (𝓝 (G0 ζ)))
    (li : Tendsto (fun r => ∫⁻ ζ, G r ζ ∂m) l (𝓝 (∫⁻ ζ, G0 ζ ∂m))) (fin : ∫⁻ ζ, G0 ζ ∂m ≠ ∞) :
    Tendsto (fun r => ∫⁻ ζ, A r ζ ∂m) l (𝓝 (∫⁻ ζ, A0 ζ ∂m)) := by
  have F := moving (F := fun r ζ => (A r ζ - A0 ζ) + (A0 ζ - A r ζ)) (G := fun r ζ => G r ζ + G0 ζ)
    (G0 := fun ζ => G0 ζ + G0 ζ) (l := l)
    (mA.mono fun r h => (h.sub mA0).add (mA0.sub h)) (mG.mono fun r h => h.add mG0)
    (by filter_upwards [le] with r h
        filter_upwards [h, le0] with ζ h1 h2
        exact add_le_add (tsub_le_self.trans h1) (tsub_le_self.trans h2))
    (by filter_upwards [lA, fA] with ζ h1 h2
        have a := ENNReal.Tendsto.sub h1 (tendsto_const_nhds (x := A0 ζ)) (Or.inl h2)
        have b := ENNReal.Tendsto.sub (tendsto_const_nhds (x := A0 ζ)) h1 (Or.inl h2)
        simpa using a.add b)
    (by filter_upwards [lG] with ζ h; exact h.add tendsto_const_nhds)
    (by rw [lintegral_add_left' mG0]
        exact (li.add tendsto_const_nhds).congr fun r => (lintegral_add_right' _ mG0).symm)
    (by rw [lintegral_add_left' mG0]; exact ENNReal.add_ne_top.mpr ⟨fin, fin⟩)
  have up := (tendsto_const_nhds (x := ∫⁻ ζ, A0 ζ ∂m)).add F
  have a0 : ∫⁻ ζ, A0 ζ ∂m ≠ ∞ := ((lintegral_mono_ae le0).trans_lt (lt_top_iff_ne_top.mpr fin)).ne
  have dn := ENNReal.Tendsto.sub (tendsto_const_nhds (x := ∫⁻ ζ, A0 ζ ∂m)) F (Or.inl a0)
  rw [add_zero] at up
  rw [tsub_zero] at dn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' dn up ?_ ?_
  · filter_upwards [mA] with r h
    rw [tsub_le_iff_right, ← lintegral_add_left' h]
    refine lintegral_mono fun ζ => ?_
    calc A0 ζ ≤ A r ζ + (A0 ζ - A r ζ) := le_add_tsub
      _ ≤ _ := by gcongr; exact le_add_self
  · filter_upwards with r
    rw [← lintegral_add_left' mA0]
    refine lintegral_mono fun ζ => ?_
    calc A r ζ ≤ A0 ζ + (A r ζ - A0 ζ) := le_add_tsub
      _ ≤ _ := by gcongr; exact le_self_add

/-! ### Step 1 -/

lemma bdry_of_ae (h : ∀ᵐ ζ ∂m, ∃ w, Rad f ζ w) : ∃ fs, IsBdry f fs :=
  ⟨fun ζ => limUnder (𝓝[<] 1) fun r => dil f r ζ, h.mono fun ζ ⟨w, hw⟩ => by
    have e : limUnder (𝓝[<] 1) (fun r => dil f r ζ) = w := hw.limUnder_eq
    change Rad f ζ (limUnder (𝓝[<] 1) fun r => dil f r ζ)
    rw [e]; exact hw⟩

lemma bdry_unique {gs : Circle → ℂ} (h : IsBdry f fs) (k : IsBdry f gs) : fs =ᵐ[m] gs := by
  filter_upwards [h, k] with ζ a b
  exact tendsto_nhds_unique a b

lemma bdry_meas (hf : ContinuousOn f D) (h : IsBdry f fs) : AEStronglyMeasurable fs m := by
  have t : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this
    · have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      exact sub_lt_self (1 : ℝ) this
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun (n : ℕ) => dil f (1 - 1 / ((n : ℝ) + 1))) (fun n => ?_)
    (h.mono fun ζ hζ => hζ.comp t)
  refine (cont_dil hf ⟨?_, sub_lt_self _ (by positivity)⟩).aestronglyMeasurable
  rw [sub_nonneg, div_le_one (by positivity)]
  linarith [n.cast_nonneg (α := ℝ)]

/-- If `exp ∘ w` has a limit different from `0`, the continuous logarithm `w` has a limit. -/
lemma log_lim {w : ℝ → ℂ} (cw : ContinuousOn w (Ico 0 1)) {c : ℂ} (hc : c ≠ 0)
    (h : Tendsto (fun r => exp (w r)) (𝓝[<] 1) (𝓝 c)) : ∃ l, Tendsto w (𝓝[<] 1) (𝓝 l) := by
  have h1 : Tendsto (fun r => exp (w r) / c) (𝓝[<] 1) (𝓝 1) := by
    simpa [div_self hc] using h.div_const c
  obtain ⟨t, t1, ht⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).mp
    ((h1.eventually (isOpen_slitPlane.mem_nhds one_mem_slitPlane)).and near)
  let d : ℝ → ℂ := fun r => w r - log (exp (w r) / c)
  have cd : ContinuousOn d (Ioo t 1) := by
    have c1 := cw.mono fun r hr => (ht hr).2
    exact c1.sub (ContinuousOn.clog (c1.cexp.div_const c) fun r hr => (ht hr).1)
  have ed : ∀ r, exp (d r) = c := fun r => by
    rw [exp_sub, exp_log (div_ne_zero (exp_ne_zero _) hc)]
    field_simp [exp_ne_zero]
  obtain ⟨s, hs⟩ := exists_between (show t < 1 from t1)
  have const : ∀ r ∈ Ioo t 1, d r = d s := fun r hr =>
    isCoveringMap_exp.constOn_of_comp isPreconnected_Ioo cd
      (fun a _ b _ => Subtype.ext ((ed a).trans (ed b).symm)) hr hs
  refine ⟨d s + 0, ?_⟩
  have l0 : Tendsto (fun r => log (exp (w r) / c)) (𝓝[<] 1) (𝓝 0) := by
    simpa using h1.clog one_mem_slitPlane
  refine ((tendsto_const_nhds (x := d s)).add l0).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT t1] with r hr
  rw [← const r hr]; simp [d]

lemma rad_cont (ζ : Circle) : ContinuousOn (fun r : ℝ => (r : ℂ) * ζ) (Ico 0 1) := by fun_prop

lemma of_real_pow {x y : ℂ} (hq : 0 < q) (h : ‖x‖ ^ q ≤ ‖y‖ ^ 2) : ‖x‖ₑ ^ q ≤ ‖y‖ₑ ^ (2 : ℝ) := by
  rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two]
  exact ENNReal.ofReal_le_ofReal (by simpa using h)

lemma mlp {u : Circle → ℂ} (h : eLpNorm u p m < ∞) : MemLp u p m :=
  memLp_iff_eLpNorm_of_isFiniteMeasure.mpr h

lemma pw {u : Circle → ℂ} (hq : 0 < q) (hu : AEStronglyMeasurable u m) :
    eLpNorm u (ENNReal.ofReal q) m ^ q = ∫⁻ ζ, ‖u ζ‖ₑ ^ q ∂m := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hq) ENNReal.ofReal_ne_top hu,
    ENNReal.toReal_ofReal hq.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]

/-- Step 1. The limits exist, and `|f|^q ≤ |h|^2` with `h ∈ H^2`. -/
lemma core (hq : 0 < q) (hf : MemH (ENNReal.ofReal q) f) (nz : ∃ z ∈ D, f z ≠ 0) :
    ∃ fs h hs, IsBdry f fs ∧ MemH 2 h ∧ MemLp hs 2 m ∧ IsBdry h hs ∧ eLpNorm hs 2 m = hnorm 2 h ∧
      ∀ z ∈ D, ‖f z‖ ^ q ≤ ‖h z‖ ^ 2 := by
  have q0 : ENNReal.ofReal q ≠ 0 := by simpa using hq
  obtain ⟨-, part⟩ := Blaschke.blaschke.{0, 0}.2 _ q0 f hf nz
  obtain ⟨ι, a, L⟩ := Zeros.exists_lists hf.1 nz
  obtain ⟨hs, g, hg, gn, eq, -⟩ := part ι a L
  obtain ⟨-, -, Ble, -, -, Bu⟩ := Blaschke.blaschke.{0, 0}.1 ι a L.1 hs
  obtain ⟨k, _, dk, _, hk⟩ := (Conformal.Star.star openD (c := 0) (by simp [D])
    ((convex_ball (0 : ℂ) 1).starConvex (by simp)) hg.1).2 gn
  let h : ℂ → ℂ := fun z => exp (q / 2 * k z)
  have dh : DifferentiableOn ℂ h D := (dk.const_mul _).cexp
  have sq : ∀ z ∈ D, ‖h z‖ ^ 2 = ‖g z‖ ^ q := fun z hz => by
    rw [(hk z hz).1]; exact Means.exp_half _ _
  have e2 : ENNReal.ofReal 2 = 2 := by simp
  have Hh : MemH 2 h := by
    refine ⟨dh, lt_of_le_of_lt (b := (hnorm (ENNReal.ofReal q) g ^ q) ^ (2 : ℝ)⁻¹)
      (iSup₂_le fun r hr => ?_) ?_⟩
    · have m1 := Means.mean_enn two_pos dh.continuousOn hr
      have m2 := Means.mean_enn hq hg.1.continuousOn hr
      have : Means.mean 2 h r = Means.mean q g r := integral_congr_ae (ae_of_all _ fun ζ => by
        simpa [dil] using sq _ (rcirc hr ζ))
      rw [this, ← m2, e2] at m1
      rw [← ENNReal.rpow_rpow_inv (two_ne_zero (α := ℝ)) (eLpNorm (dil h r) 2 m), m1]
      gcongr
      exact dil_le_hnorm _ _ hr
    · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
        (ENNReal.rpow_lt_top_of_nonneg hq.le hg.2.ne).ne
  obtain ⟨hst, mh, -, -, -, bh, -, nh⟩ := Poisson.square Hh (tcs dh)
  have ex : ∀ᵐ ζ ∂m, ∃ w, Rad f ζ w := by
    filter_upwards [bh, Bu] with ζ h1 ⟨u, _, h2⟩
    suffices ∃ v, Rad g ζ v by
      obtain ⟨v, hv⟩ := this
      exact ⟨u * v, (h2.mul hv).congr' (near.mono fun r hr => (eq _ (rcirc hr ζ)).symm)⟩
    by_cases h0 : hst ζ = 0
    · refine ⟨0, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
      have t : Tendsto (fun r => (‖dil h r ζ‖ ^ 2) ^ q⁻¹) (𝓝[<] 1) (𝓝 0) := by
        have := ((h1.norm.pow 2).rpow_const (p := q⁻¹) (Or.inr (by positivity)))
        rwa [h0, norm_zero, zero_pow two_ne_zero, Real.zero_rpow (by positivity)] at this
      refine t.congr' (near.mono fun r hr => ?_)
      simp only [dil]
      rw [sq _ (rcirc hr ζ), Real.rpow_rpow_inv (norm_nonneg _) hq.ne']
    · obtain ⟨l, hl⟩ := log_lim (w := fun r => q / 2 * k (r * ζ))
        (continuousOn_const.mul (dk.continuousOn.comp (rad_cont ζ) fun r hr => rcirc hr ζ)) h0 h1
      have q2 : (q / 2 : ℂ) ≠ 0 := div_ne_zero (by exact_mod_cast hq.ne') two_ne_zero
      refine ⟨exp ((q / 2 : ℂ)⁻¹ * l), ((hl.const_mul (q / 2 : ℂ)⁻¹).cexp).congr'
        (near.mono fun r hr => ?_)⟩
      simp only [dil]
      rw [(hk _ (rcirc hr ζ)).1, inv_mul_cancel_left₀ q2]
  obtain ⟨fs, bf⟩ := bdry_of_ae ex
  refine ⟨fs, h, hst, bf, Hh, mh, bh, nh, fun z hz => ?_⟩
  rw [sq z hz, eq z hz, norm_mul]
  gcongr
  exact mul_le_of_le_one_left (norm_nonneg _) (Ble z hz)

/-! ### Steps 2 and 3 -/

lemma add_rpow (hq : 0 < q) (x y : ℝ≥0∞) : (x + y) ^ q ≤ 2 ^ q * (x ^ q + y ^ q) := by
  have h : x + y ≤ 2 * max x y := by rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
  refine (ENNReal.rpow_le_rpow h hq.le).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  gcongr
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact le_add_self
  · rw [max_eq_left h]; exact le_self_add

lemma finite_exp (hq : 0 < q) (hf : MemH (ENNReal.ofReal q) f) (bf : IsBdry f fs) :
    Tendsto (fun r => ∫⁻ ζ, ‖dil f r ζ - fs ζ‖ₑ ^ q ∂m) (𝓝[<] 1) (𝓝 0) ∧
      eLpNorm fs (ENNReal.ofReal q) m = hnorm (ENNReal.ofReal q) f := by
  have cf := hf.1.continuousOn
  have mfs := bdry_meas cf bf
  by_cases nz : ∃ z ∈ D, f z ≠ 0
  swap
  · push Not at nz
    have f0 : fs =ᵐ[m] fun _ => 0 := by
      refine bdry_unique bf (ae_of_all _ fun ζ => ?_)
      exact tendsto_const_nhds.congr' (near.mono fun r hr => (nz _ (rcirc hr ζ)).symm)
    have d0 : ∀ r ∈ Ico (0 : ℝ) 1, dil f r = 0 := fun r hr => funext fun ζ => nz _ (rcirc hr ζ)
    constructor
    · refine tendsto_const_nhds.congr' (near.mono fun r hr => ?_)
      change 0 = ∫⁻ ζ, ‖dil f r ζ - fs ζ‖ₑ ^ q ∂m
      rw [lintegral_congr_ae (g := fun _ => 0), lintegral_zero]
      filter_upwards [f0] with ζ h
      rw [h, d0 r hr]; simp [hq]
    · rw [eLpNorm_congr_ae f0, hnorm]
      refine Eq.trans (b := 0) (by simp) (Eq.symm ?_)
      simp only [ENNReal.iSup_eq_zero]
      intro r hr; rw [d0 r hr]; simp
  obtain ⟨fs', h, hs, bf', Hh, mh, bh, nh, le⟩ := core hq hf nz
  have ch := Hh.1.continuousOn
  have le1 : ∀ r ∈ Ico (0 : ℝ) 1, ∀ ζ, ‖dil f r ζ‖ₑ ^ q ≤ ‖dil h r ζ‖ₑ ^ (2 : ℝ) := fun r hr ζ =>
    of_real_pow hq (le _ (rcirc hr ζ))
  have lA : ∀ᵐ ζ ∂m, Tendsto (fun r => ‖dil f r ζ‖ₑ ^ q) (𝓝[<] 1) (𝓝 (‖fs ζ‖ₑ ^ q)) := by
    filter_upwards [bf] with ζ h; exact (h.eNorm).ennrpow_const q
  have lG : ∀ᵐ ζ ∂m, Tendsto (fun r => ‖dil h r ζ‖ₑ ^ (2 : ℝ)) (𝓝[<] 1) (𝓝 (‖hs ζ‖ₑ ^ (2 : ℝ))) := by
    filter_upwards [bh] with ζ h; exact (h.eNorm).ennrpow_const 2
  have le0 : ∀ᵐ ζ ∂m, ‖fs ζ‖ₑ ^ q ≤ ‖hs ζ‖ₑ ^ (2 : ℝ) := by
    filter_upwards [lA, lG] with ζ h1 h2
    exact le_of_tendsto_of_tendsto h1 h2 (near.mono fun r hr => le1 r hr ζ)
  have mA : ∀ᶠ r in 𝓝[<] (1 : ℝ), AEMeasurable (fun ζ => ‖dil f r ζ‖ₑ ^ q) m := near.mono fun r hr =>
    (cont_dil cf hr).aestronglyMeasurable.eNorm.pow_const q
  have mG : ∀ᶠ r in 𝓝[<] (1 : ℝ), AEMeasurable (fun ζ => ‖dil h r ζ‖ₑ ^ (2 : ℝ)) m :=
    near.mono fun r hr => (cont_dil ch hr).aestronglyMeasurable.eNorm.pow_const 2
  have mG0 : AEMeasurable (fun ζ => ‖hs ζ‖ₑ ^ (2 : ℝ)) m :=
    mh.aestronglyMeasurable.eNorm.pow_const 2
  have e2 : ENNReal.ofReal 2 = 2 := by simp
  have li : Tendsto (fun r => ∫⁻ ζ, ‖dil h r ζ‖ₑ ^ (2 : ℝ) ∂m) (𝓝[<] 1)
      (𝓝 (∫⁻ ζ, ‖hs ζ‖ₑ ^ (2 : ℝ) ∂m)) := by
    have := (Means.limit two_pos Hh.1).ennrpow_const 2
    rw [e2, ← nh] at this
    rw [← pw two_pos mh.aestronglyMeasurable, e2]
    refine this.congr' (near.mono fun r hr => ?_)
    change _ = ∫⁻ ζ, ‖dil h r ζ‖ₑ ^ (2 : ℝ) ∂m
    rw [← pw two_pos (cont_dil ch hr).aestronglyMeasurable, e2]
  have fin : ∫⁻ ζ, ‖hs ζ‖ₑ ^ (2 : ℝ) ∂m ≠ ∞ := by
    rw [← pw two_pos mh.aestronglyMeasurable, e2]
    exact (ENNReal.rpow_lt_top_of_nonneg zero_le_two mh.eLpNorm_ne_top).ne
  have t2 : (2 : ℝ≥0∞) ^ q ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hq.le (by simp)
  constructor
  · refine moving (G := fun r ζ => 2 ^ q * (‖dil h r ζ‖ₑ ^ (2 : ℝ) + ‖hs ζ‖ₑ ^ (2 : ℝ)))
      (G0 := fun ζ => 2 ^ q * (‖hs ζ‖ₑ ^ (2 : ℝ) + ‖hs ζ‖ₑ ^ (2 : ℝ)))
      (near.mono fun r hr => ((cont_dil cf hr).aestronglyMeasurable.sub mfs).eNorm.pow_const q)
      (mG.mono fun r h => (h.add mG0).const_mul _) ?_ ?_ ?_ ?_ ?_
    · filter_upwards [near] with r hr
      filter_upwards [le0] with ζ h0
      calc ‖dil f r ζ - fs ζ‖ₑ ^ q ≤ (‖dil f r ζ‖ₑ + ‖fs ζ‖ₑ) ^ q :=
            ENNReal.rpow_le_rpow eNorm_sub_le hq.le
        _ ≤ 2 ^ q * (‖dil f r ζ‖ₑ ^ q + ‖fs ζ‖ₑ ^ q) := add_rpow hq _ _
        _ ≤ _ := by
          exact mul_le_mul_right (add_le_add (le1 r hr ζ) h0) _
    · filter_upwards [bf] with ζ h
      have := ((h.sub_const (fs ζ)).eNorm).ennrpow_const q
      simpa [hq] using this
    · filter_upwards [lG] with ζ h
      exact ENNReal.Tendsto.const_mul (h.add tendsto_const_nhds) (Or.inr t2)
    · rw [lintegral_const_mul' _ _ t2, lintegral_add_left' mG0]
      refine (ENNReal.Tendsto.const_mul (li.add tendsto_const_nhds) (Or.inr t2)).congr' ?_
      filter_upwards [mG] with r h
      rw [lintegral_const_mul' _ _ t2, lintegral_add_left' h]
    · rw [lintegral_const_mul' _ _ t2, lintegral_add_left' mG0]
      exact ENNReal.mul_ne_top t2 (ENNReal.add_ne_top.mpr ⟨fin, fin⟩)
  · have t := moving' mA (mfs.eNorm.pow_const q) mG mG0
      (near.mono fun r hr => ae_of_all _ (le1 r hr)) le0 lA
      (ae_of_all _ fun ζ => ENNReal.rpow_ne_top_of_nonneg hq.le eNorm_ne_top) lG li fin
    rw [← pw hq mfs] at t
    have t' := (Means.limit hq hf.1).ennrpow_const q
    have := tendsto_nhds_unique (t.congr' (near.mono fun r hr =>
      (pw hq (cont_dil cf hr).aestronglyMeasurable).symm)) t'
    exact (ENNReal.rpow_left_injective hq.ne') this

lemma exists_bdry (hp : p ≠ 0) (hf : MemH p f) : ∃ fs, IsBdry f fs := by
  obtain ⟨q, hq, qp⟩ := expo hp
  by_cases nz : ∃ z ∈ D, f z ≠ 0
  · obtain ⟨fs, -, -, h, -⟩ := core hq (memH_mono qp hf) nz
    exact ⟨fs, h⟩
  · push Not at nz
    exact ⟨0, ae_of_all _ fun ζ => tendsto_const_nhds.congr' (near.mono fun r hr =>
      (nz _ (rcirc hr ζ)).symm)⟩

/-! ### Step 4 -/

lemma PI_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : ℂ} (hz : z ∈ D) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ ∀ g : Circle → E,
    ‖PI g z‖ₑ ≤ c * ∫⁻ ζ, ‖g ζ‖ₑ ∂m := by
  obtain ⟨c, hc⟩ := isCompact_univ.exists_bound_of_continuousOn (cont_P hz).continuousOn
  refine ⟨ENNReal.ofReal c, ENNReal.ofReal_ne_top, fun g => (enn_le g hz).trans ?_⟩
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ζ => ?_
  gcongr
  exact (le_abs_self _).trans (hc ζ (mem_univ _))

lemma L1_lim (hf : MemH 1 f) (bf : IsBdry f fs) : Integrable fs m ∧
    Tendsto (fun r => ∫⁻ ζ, ‖dil f r ζ - fs ζ‖ₑ ∂m) (𝓝[<] 1) (𝓝 0) := by
  have h := finite_exp one_pos (by simpa using hf) bf
  simp only [ENNReal.ofReal_one, ENNReal.rpow_one] at h
  exact ⟨memLp_one_iff_integrable.mp (mlp (h.2 ▸ hf.2)), h.1⟩

lemma poisson_of (hf : MemH 1 f) (bf : IsBdry f fs) {z : ℂ} (hz : z ∈ D) : f z = PI fs z := by
  obtain ⟨ifs, lim⟩ := L1_lim hf bf
  have cf := hf.1.continuousOn
  have t1 : Tendsto (fun r : ℝ => f (r * z)) (𝓝[<] 1) (𝓝 (f z)) := by
    have c : ContinuousAt f z := cf.continuousAt (openD.mem_nhds hz)
    refine c.tendsto.comp ?_
    have : Continuous fun r : ℝ => (r : ℂ) * z := by fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique t1 (tendsto_iff_eNorm_sub_tendsto_zero.mpr ?_)
  obtain ⟨c, hc, bd⟩ := PI_bound (E := ℂ) hz
  have t2 := ENNReal.Tendsto.const_mul (a := c) lim (Or.inr hc)
  rw [mul_zero] at t2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t2
    (Eventually.of_forall fun _ => zero_le) (near.mono fun r hr => ?_)
  rw [reproduce hf.1 hr hz, ← PI_sub (cont_int (cont_dil cf hr)) ifs hz]
  exact bd _

lemma coeff_lim (hf : MemH 1 f) (bf : IsBdry f fs) (n : ℤ) :
    Tendsto (fun r => coeff (dil f r) n) (𝓝[<] 1) (𝓝 (coeff fs n)) := by
  obtain ⟨ifs, lim⟩ := L1_lim hf bf
  have cf := hf.1.continuousOn
  have im : ∀ {u : Circle → ℂ}, Integrable u m → Integrable (fun ζ => u ζ * (ζ : ℂ) ^ (-n)) m :=
    fun h => h.mul_bdd (c := 1) (cont_zpow _).aestronglyMeasurable
      (ae_of_all _ fun ζ => (norm_zpow ζ _).le)
  refine tendsto_integral_of_L1 _ (im ifs).aestronglyMeasurable
    (near.mono fun r hr => im (cont_int (cont_dil cf hr))) (lim.congr fun r => ?_)
  refine lintegral_congr fun ζ => ?_
  rw [← sub_mul, eNorm_mul, ← ofReal_norm ((ζ : ℂ) ^ (-n)), norm_zpow]; simp

lemma coeff_of (hf : MemH 1 f) (bf : IsBdry f fs) {a : ℕ → ℂ}
    (ha : ∀ z ∈ D, HasSum (fun n => a n * z ^ n) (f z)) :
    (∀ n : ℕ, coeff fs n = a n) ∧ ∀ n : ℤ, n < 0 → coeff fs n = 0 := by
  have h := fun n => (coeff_lim hf bf n).congr' (near.mono fun r hr => coeff_dil ha hr.1 hr.2 n)
  constructor
  · intro n
    refine tendsto_nhds_unique (h n) ?_
    simp only [up_nat]
    have : Continuous fun r : ℝ => a n * (r : ℂ) ^ n := by fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  · intro n hn
    refine tendsto_nhds_unique (h n) ?_
    simp only [up_neg _ hn]
    exact tendsto_const_nhds

/-- A power series that converges on the disc is holomorphic. -/
lemma ps_diff {c : ℕ → ℂ} (S : ∀ z ∈ D, HasSum (fun n : ℕ => c n * z ^ n) (f z)) :
    DifferentiableOn ℂ f D := by
  have F : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ c) 0 1 := by
    refine HasFPowerSeriesOnBall.mk ?_ one_pos fun {y} hy => ?_
    · refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
      have hr' : (r : ℝ) < 1 := by exact_mod_cast hr
      refine FormalMultilinearSeries.le_radius_of_summable_norm _ ?_
      have := (S r (by simpa [mem_D] using hr')).summable.norm
      refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) this
      rw [norm_mul, norm_pow]
      gcongr
      · exact (FormalMultilinearSeries.ofScalars_norm ..).le
      · simp
    · have hy' : y ∈ D := by
        rw [mem_D]; simpa [← ofReal_norm] using hy
      simpa [FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using S y hy'
  have := F.differentiableOn
  rwa [show eball (0 : ℂ) 1 = D by ext; simp [mem_D, ← ofReal_norm]] at this

/-- The Poisson integral of a function without negative coefficients is holomorphic. -/
lemma holo (hg : Integrable g m) (h : ∀ n : ℤ, n < 0 → coeff g n = 0) :
    (∀ z ∈ D, HasSum (fun n : ℕ => coeff g n * z ^ n) (PI g z)) ∧ DifferentiableOn ℂ (PI g) D := by
  have S : ∀ z ∈ D, HasSum (fun n : ℕ => coeff g n * z ^ n) (PI g z) := fun z hz => by
    have := (up_sum fun n hn => by rw [h n hn, mul_zero]).mpr (series_fun hg hz)
    simpa [kn_nat, mul_comm] using this
  exact ⟨S, ps_diff S⟩

/-- `ana.hardy.boundary.proof`. Let `0 < p ≤ ∞` and `f ∈ H^p`. Part (a): the radial limits exist
almost everywhere; for every function `fs` that agrees with them almost everywhere, `fs ∈ L^p`,
`‖fs‖_p = ‖f‖_p`, and `fs = 0` a.e. only for `f = 0`. Part (b): `∫ |f_r - fs|^p dm → 0` for
`p < ∞`. Part (c): for `p ≥ 1`, `f = P[fs]`, the coefficients of `fs` are those of `f`, and every
`g ∈ L^p` without negative coefficients is the boundary function of exactly one `f ∈ H^p`. -/
theorem boundary (p : ℝ≥0∞) (hp : p ≠ 0) :
    (∀ f, MemH p f → (∃ fs, IsBdry f fs) ∧ ∀ fs, IsBdry f fs →
      (MemLp fs p m ∧ eLpNorm fs p m = hnorm p f ∧ ((∀ᵐ ζ ∂m, fs ζ = 0) → ∀ z ∈ D, f z = 0)) ∧
      (p ≠ ∞ → Tendsto (fun r => ∫⁻ ζ, ‖dil f r ζ - fs ζ‖ₑ ^ p.toReal ∂m) (𝓝[<] 1) (𝓝 0)) ∧
      (1 ≤ p → (∀ z ∈ D, f z = PI fs z) ∧
        ∀ a : ℕ → ℂ, (∀ z ∈ D, HasSum (fun n => a n * z ^ n) (f z)) →
          (∀ n : ℕ, coeff fs n = a n) ∧ ∀ n : ℤ, n < 0 → coeff fs n = 0)) ∧
    (1 ≤ p → ∀ g, MemLp g p m → (∀ n : ℤ, n < 0 → coeff g n = 0) →
      (∃ f, MemH p f ∧ IsBdry f g) ∧
        ∀ f₁ f₂, MemH p f₁ → IsBdry f₁ g → MemH p f₂ → IsBdry f₂ g → EqOn f₁ f₂ D) := by
  refine ⟨fun f hf => ⟨exists_bdry hp hf, fun fs bf => ?_⟩, fun p1 g hg h0 => ⟨?_, ?_⟩⟩
  · have cf := hf.1.continuousOn
    have mfs := bdry_meas cf bf
    have nm : eLpNorm fs p m = hnorm p f := by
      rcases eq_or_ne p ∞ with rfl | ht
      · apply le_antisymm
        · rw [eLpNorm_exponent_top mfs]
          refine essSup_le_of_ae_le _ ?_
          filter_upwards [bf] with ζ h
          refine le_of_tendsto h.eNorm (near.mono fun r hr => ?_)
          rw [hnorm_top cf]
          exact le_iSup₂_of_le ((r : ℂ) * ζ) (rcirc hr ζ) le_rfl
        · by_cases fin : eLpNorm fs ∞ m = ∞
          · rw [fin]; exact le_top
          refine iSup₂_le fun r hr => ?_
          rw [show dil f r = dil (PI fs) r from funext fun ζ =>
            poisson_of (memH_mono le_top hf) bf (rcirc hr ζ)]
          exact contraction le_top (mlp (lt_top_iff_ne_top.mpr fin)) hr
      · have q := ENNReal.toReal_pos hp ht
        have := (finite_exp (f := f) (fs := fs) q (by rwa [ENNReal.ofReal_toReal ht]) bf).2
        rwa [ENNReal.ofReal_toReal ht] at this
    refine ⟨⟨mlp (nm ▸ hf.2), nm, fun z0 => ?_⟩, fun ht => ?_, fun p1 => ?_⟩
    · rw [eLpNorm_congr_ae (show fs =ᵐ[m] fun _ => 0 from z0)] at nm
      have n0 : hnorm p f = 0 := by rw [← nm]; simp
      intro z hz
      obtain ⟨q, hq, qp⟩ := expo hp
      have n1 : hnorm (ENNReal.ofReal q) f = 0 := le_antisymm ((hnorm_mono qp).trans n0.le) zero_le
      have := Means.point hq hf.1 hz
      rw [n1, ENNReal.zero_rpow_of_pos hq, ENNReal.zero_div, nonpos_iff_eq_zero,
        ENNReal.ofReal_eq_zero] at this
      by_contra h
      exact absurd (Real.rpow_pos_of_pos (norm_pos_iff.mpr h) q) (not_lt.mpr this)
    · have q := ENNReal.toReal_pos hp ht
      exact (finite_exp q (by rwa [ENNReal.ofReal_toReal ht]) bf).1
    · exact ⟨fun z hz => poisson_of (memH_mono p1 hf) bf hz, fun a ha => coeff_of (memH_mono p1 hf) bf ha⟩
  · have ig := hg.integrable p1
    exact ⟨PI g, ⟨(holo ig h0).2, lt_of_le_of_lt (iSup₂_le fun r hr => contraction p1 hg hr)
      hg.eLpNorm_lt_top⟩, Radial.boundary ig⟩
  · intro f₁ f₂ h1 b1 h2 b2 z hz
    rw [poisson_of (memH_mono p1 h1) b1 hz, poisson_of (memH_mono p1 h2) b2 hz]

end
end Arche.Lessons.HardySpaces.Boundary
