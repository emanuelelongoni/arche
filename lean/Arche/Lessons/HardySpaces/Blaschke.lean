import Arche.Lessons.HardySpaces.BlaschkeProduct
import Mathlib.Analysis.Meromorphic.NormalForm

/-! # Blaschke products and the zeros of functions in Hardy spaces -/

open MeasureTheory Filter Topology Set Metric Complex ComplexConjugate
open scoped ENNReal NNReal Real

namespace Arche.Lessons.HardySpaces.Blaschke
noncomputable section
open Kernel Zeros BlaschkeProduct

variable {ι : Type*} {a : ι → ℂ} {f g : ℂ → ℂ} {p : ℝ≥0∞}

lemma expo (hp : p ≠ 0) : ∃ q : ℝ, 0 < q ∧ ENNReal.ofReal q ≤ p := by
  rcases eq_or_ne p ∞ with rfl | ht
  · exact ⟨1, one_pos, le_top⟩
  · exact ⟨p.toReal, ENNReal.toReal_pos hp ht, ENNReal.ofReal_toReal_le⟩

lemma near : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ico (0 : ℝ) 1 := Ico_mem_nhdsLT zero_lt_one

lemma dil_le_hnorm (p : ℝ≥0∞) (f : ℂ → ℂ) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    eLpNorm (dil f r) p m ≤ hnorm p f :=
  le_iSup₂ (f := fun (r : ℝ) (_ : r ∈ Ico (0 : ℝ) 1) => eLpNorm (dil f r) p m) r hr

/-- The means grow with the radius (for `p = ∞` by the maximum principle), so a bound near the
circle is a bound for the norm. -/
lemma hnorm_le_of_near (hp : p ≠ 0) (hf : DifferentiableOn ℂ f D) {c : ℝ≥0∞}
    (h : ∀ᶠ r in 𝓝[<] (1 : ℝ), eLpNorm (dil f r) p m ≤ c) : hnorm p f ≤ c := by
  rcases eq_or_ne p ∞ with rfl | ht
  · rcases eq_or_ne c ∞ with rfl | hc
    · exact le_top
    rw [hnorm_top hf.continuousOn]
    refine iSup₂_le fun z hz => ?_
    obtain ⟨R, ⟨hR, h0⟩, h1⟩ := ((h.and near).and (Ioo_mem_nhdsLT (mem_D.mp hz))).exists
    rw [sup_dil (cont_dil hf.continuousOn h0)] at hR
    have sub : closedBall (0 : ℂ) R ⊆ D := closedBall_subset_ball h0.2
    have R0 : 0 < R := (norm_nonneg z).trans_lt h1.1
    have key := Complex.norm_le_of_forall_mem_frontier_norm_le (f := f) (C := c.toReal)
      (isBounded_ball (x := (0 : ℂ)) (r := R))
      ((hf.mono (by rwa [closure_ball _ R0.ne'])).diffContOnCl) (fun w hw => ?_)
      (subset_closure (by simpa using h1.1 : z ∈ ball (0 : ℂ) R))
    · rw [← ofReal_norm, ← ENNReal.ofReal_toReal hc]
      exact ENNReal.ofReal_le_ofReal key
    · rw [frontier_ball _ R0.ne', mem_sphere_zero_iff_norm] at hw
      let ζ : Circle := ⟨w / R, by simp [Submonoid.unitSphere, hw, abs_of_pos R0, R0.ne']⟩
      have e : (R : ℂ) * ζ = w := by
        have : (R : ℂ) ≠ 0 := by exact_mod_cast R0.ne'
        change (R : ℂ) * (w / R) = w
        field_simp
      have := (le_iSup (fun ζ => ‖dil f R ζ‖ₑ) ζ).trans hR
      rw [dil, e, ← ofReal_norm] at this
      exact (ENNReal.ofReal_le_iff_le_toReal hc).mp this
  · have := Means.limit (ENNReal.toReal_pos hp ht) hf
    rw [ENNReal.ofReal_toReal ht] at this
    exact le_of_tendsto this h

/-- Step 3, for `f(0) ≠ 0`: Jensen's formula and the concavity of the logarithm. -/
lemma sum_of_ne {q : ℝ} (hq : 0 < q) (hf : MemH (ENNReal.ofReal q) f) (L : Lists a f)
    (f0 : f 0 ≠ 0) : Summable fun i => 1 - ‖a i‖ := by
  have nz : ∃ z ∈ D, f z ≠ 0 := ⟨0, by simp [D], f0⟩
  let M := (hnorm (ENNReal.ofReal q) f).toReal
  have M0 : 0 ≤ M := ENNReal.toReal_nonneg
  have an : ∀ i, 0 < ‖a i‖ := fun i => norm_pos_iff.mpr fun h =>
    f0 ((zero_iff hf.1 L (by simp [D])).mpr ⟨i, h⟩)
  have E : ∀ R, Means.Good f R → ∀ T : Finset ι, (∀ i ∈ T, ‖a i‖ ≤ R) →
      ∑ i ∈ T, (1 - ‖a i‖ / R) ≤ - Real.log (‖f 0‖ / M) := by
    intro R hR T hT
    have R0 := hR.1.1
    obtain ⟨ρ, hρ, l, dl, -, eq, val⟩ := Means.frame_at hf.1 nz L R0 hR.1.2 hR.2
    set s := (finite_index hf.1 nz L hR.1.2).toFinset with hs
    have cl : Continuous (dil l R) := dl.continuousOn.comp_continuous (by fun_prop) fun ζ => by
      rw [mem_ball_zero_iff, Means.circ_norm R0.le]; exact hρ
    have mv : (l 0).re = ∫ ζ, (dil l R ζ).re ∂m := by
      have h1 : ∫ ζ : Circle, l (R * ζ) ∂m = l 0 := by
        rw [integral_m_circle]
        refine DiffContOnCl.circleAverage (c := (0 : ℂ)) (DifferentiableOn.diffContOnCl ?_)
        rw [abs_of_pos R0, closure_ball _ R0.ne']
        exact dl.mono (closedBall_subset_ball hρ)
      rw [← h1]
      exact (integral_re (cont_int cl)).symm
    have le : ‖exp (l 0)‖ ≤ M := by
      have j : Real.exp (∫ ζ, q * (dil l R ζ).re ∂m) ≤ ∫ ζ, Real.exp (q * (dil l R ζ).re) ∂m := by
        have c1 : Continuous fun ζ => q * (dil l R ζ).re := by fun_prop
        exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
          (ae_of_all _ fun _ => mem_univ _) (cont_int c1) (cont_int (Real.continuous_exp.comp c1))
      have j2 : ∫ ζ, Real.exp (q * (dil l R ζ).re) ∂m = Means.mean q f R := by
        refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
        simp only [dil]
        rw [eq _ (Means.circ_norm R0.le ζ), norm_exp, ← Real.exp_mul, mul_comm]
      have j3 : Means.mean q f R ≤ M ^ q := by
        have := Means.mean_le hq hf.1.continuousOn ⟨R0.le, hR.1.2⟩
        rw [← ENNReal.ofReal_toReal hf.2.ne, ENNReal.ofReal_rpow_of_nonneg M0 hq.le] at this
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp this
      rw [integral_const_mul, ← mv, j2] at j
      have : ‖exp (l 0)‖ ^ q ≤ M ^ q := by
        rw [norm_exp, ← Real.exp_mul, mul_comm]; exact j.trans j3
      exact (Real.rpow_le_rpow_iff (norm_nonneg _) M0 hq).mp this
    have ms : ∀ i, i ∈ s ↔ ‖a i‖ ≤ R := fun i => by simp [s]
    have xp : ∀ i, 0 < ‖a i‖ / R := fun i => div_pos (an i) R0
    have pp : 0 < ∏ i ∈ s, ‖a i‖ / R := Finset.prod_pos fun i _ => xp i
    have f0' := norm_pos_iff.mpr f0
    have Mp : 0 < M := (norm_pos_iff.mpr (exp_ne_zero _)).trans_le le
    calc ∑ i ∈ T, (1 - ‖a i‖ / R) ≤ ∑ i ∈ s, (1 - ‖a i‖ / R) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => (ms i).mpr (hT i hi))
            fun i hi _ => ?_
          rw [sub_nonneg, div_le_one R0]; exact (ms i).mp hi
      _ ≤ ∑ i ∈ s, -Real.log (‖a i‖ / R) := Finset.sum_le_sum fun i _ => by
          linarith [Real.log_le_sub_one_of_pos (xp i)]
      _ = -Real.log (∏ i ∈ s, ‖a i‖ / R) := by
          rw [Finset.sum_neg_distrib, Real.log_prod fun i _ => (xp i).ne']
      _ ≤ _ := by
          rw [neg_le_neg_iff]
          refine Real.log_le_log (div_pos f0' Mp) ?_
          rw [div_le_iff₀ Mp, val]
          gcongr
  obtain ⟨u, hu, lim⟩ := Means.good_tendsto hf.1 nz 1 one_pos le_rfl
  refine summable_of_sum_le (fun i => sub_nonneg.mpr (mem_D.mp (L.1 i)).le) (c := - Real.log (‖f 0‖ / M))
    fun T => ?_
  have lim' : Tendsto u atTop (𝓝 1) := lim.mono_right nhdsWithin_le_nhds
  have t : Tendsto (fun n => ∑ i ∈ T, (1 - ‖a i‖ / u n)) atTop (𝓝 (∑ i ∈ T, (1 - ‖a i‖ / 1))) :=
    tendsto_finsetSum _ fun i _ => tendsto_const_nhds.sub (tendsto_const_nhds.div lim' one_ne_zero)
  simp only [div_one] at t
  refine le_of_tendsto t ?_
  have : ∀ᶠ n in atTop, ∀ i ∈ T, ‖a i‖ ≤ u n := (Finset.eventually_all T).mpr fun i _ =>
    (lim'.eventually (lt_mem_nhds (mem_D.mp (L.1 i)))).mono fun _ h => h.le
  exact this.mono fun n hn => E _ (hu n).2 T hn

/-- Step 3. The zeros satisfy the Blaschke condition. -/
lemma summable_zeros (hp : p ≠ 0) (hf : MemH p f) (nz : ∃ z ∈ D, f z ≠ 0) (L : Lists a f) :
    Summable fun i => 1 - ‖a i‖ := by
  classical
  obtain ⟨q, hq, qp⟩ := expo hp
  have D0 : (0 : ℂ) ∈ D := by simp [D]
  let s := (finite_fiber hf.1 nz L D0).toFinset
  have ms : ∀ i, i ∈ s ↔ a i = 0 := fun i => by simp [s]
  obtain ⟨g, dg, eq, ord⟩ := divide hf.1 nz L s
  have g0 : g 0 ≠ 0 := quotient_ne_zero hf.1 nz L dg D0 (ord 0 D0) fun i h => (ms i).mpr h
  have eq' : ∀ z, f z = z ^ s.card * g z := fun z => by
    rw [eq z, Finset.prod_congr rfl fun i hi => by rw [(ms i).mp hi, sub_zero], Finset.prod_const]
  have Lg : Lists (rest a s) g := by
    refine ⟨fun i => L.1 i, fun z hz => ?_⟩
    have pre : {i | rest a s i = z} = (Subtype.val : ((s : Set ι)ᶜ : Set ι) → ι) ⁻¹'
        ({i | a i = z} \ s) := by
      ext i; have := i.2; simp_all [rest]
    rw [pre, Set.encard_preimage_of_injective_subset_range Subtype.val_injective
      (by rw [Subtype.range_val]; exact fun i hi => hi.2)]
    by_cases h : z = 0
    · subst h
      rw [(anal dg 0 hz).analyticOrderAt_eq_zero.mpr g0]
      have : {i | a i = 0} \ (s : Set ι) = ∅ := by ext i; simp [ms]
      rw [this, encard_empty]
    · have e1 : {i | i ∈ s ∧ a i = z} = ∅ := by
        ext i
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, ms]
        rintro h1 h2; exact h (h2 ▸ h1)
      have e2 : {i | a i = z} \ (s : Set ι) = {i | a i = z} := by
        ext i
        simp only [Set.mem_sdiff, mem_ofPred_eq, Finset.mem_coe, ms, and_iff_left_iff_imp]
        rintro h1 h2; exact h (h1 ▸ h2)
      rw [e2, ← L.2 z hz, ord z hz, e1, encard_empty, zero_add]
  have q0 : ENNReal.ofReal q ≠ 0 := by simpa using hq
  have Hg : MemH (ENNReal.ofReal q) g := by
    refine ⟨dg, lt_of_le_of_lt (hnorm_le_of_near (c := ENNReal.ofReal (2 ^ s.card) *
      hnorm (ENNReal.ofReal q) f) q0 dg ?_) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (memH_mono qp hf).2)⟩
    filter_upwards [near, Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with r hr h2
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := dil f r) (c := 2 ^ s.card)
      (cont_dil dg.continuousOn hr).aestronglyMeasurable (ae_of_all _ fun ζ => ?_) _).trans
      (mul_le_mul_right (dil_le_hnorm _ f hr) _)
    simp only [dil]
    rw [eq', norm_mul, norm_pow, Means.circ_norm hr.1, ← mul_assoc, ← mul_pow]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by linarith [h2.1]))
  exact (Finset.summable_compl_iff s).mp (sum_of_ne hq Hg Lg g0)

/-- Two functions with the same zeros and orders differ by a factor without zeros. -/
lemma quot {b : ℂ → ℂ} (hf : DifferentiableOn ℂ f D) (hb : DifferentiableOn ℂ b D)
    (nz : ∃ z ∈ D, b z ≠ 0) (ord : ∀ z ∈ D, analyticOrderAt f z = analyticOrderAt b z) :
    ∃ g, DifferentiableOn ℂ g D ∧ (∀ z ∈ D, g z ≠ 0) ∧ ∀ z ∈ D, f z = b z * g z := by
  have M : MeromorphicOn (f / b) D := fun z hz =>
    (anal hf z hz).meromorphicAt.div (anal hb z hz).meromorphicAt
  let g := toMeromorphicNFOn (f / b) D
  have O : ∀ z ∈ D, meromorphicOrderAt g z = 0 := fun z hz => by
    rw [meromorphicOrderAt_toMeromorphicNFOn M hz, meromorphicOrderAt_div
      (anal hf z hz).meromorphicAt (anal hb z hz).meromorphicAt, (anal hf z hz).meromorphicOrderAt_eq,
      (anal hb z hz).meromorphicOrderAt_eq, ord z hz]
    have := order_ne_top hb nz hz
    lift analyticOrderAt b z to ℕ using this with n
    rw [ENat.map_natCast]
    exact_mod_cast sub_self (n : ℤ)
  have N : MeromorphicNFOn g D := meromorphicNFOn_toMeromorphicNFOn _ _
  have A : ∀ z ∈ D, AnalyticAt ℂ g z := fun z hz =>
    (N hz).meromorphicOrderAt_nonneg_iff_analyticAt.mp (O z hz).ge
  refine ⟨g, fun z hz => (A z hz).differentiableAt.differentiableWithinAt,
    fun z hz => (N hz).meromorphicOrderAt_eq_zero_iff.mp (O z hz), fun z hz => ?_⟩
  have e1 := M.toMeromorphicNFOn_eq_self_on_nhdsNE hz
  have e2 : ∀ᶠ w in 𝓝[≠] z, b w ≠ 0 := by
    rcases (anal hb z hz).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact absurd (analyticOrderAt_eq_top.mpr h) (order_ne_top hb nz hz)
    · exact h
  have e3 : f =ᶠ[𝓝[≠] z] fun w => b w * g w := by
    filter_upwards [e1, e2] with w h1 h2
    change f w = b w * toMeromorphicNFOn (f / b) D w
    rw [h1, Pi.div_apply, mul_div_cancel₀ _ h2]
  exact tendsto_nhds_unique ((anal hf z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((((anal hb z hz).continuousAt.mul (A z hz).continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds).congr' e3.symm)

/-- `|B_N(z)| → 1` uniformly for `|z| → 1`. -/
lemma finite_near (ha : ∀ i, a i ∈ D) (s : Finset ι) {δ : ℝ} (hδ : δ < 1) :
    ∀ᶠ r : ℝ in 𝓝[<] 1, ∀ ζ : Circle, δ ≤ ‖∏ i ∈ s, b (a i) (r * ζ)‖ := by
  have c : ContinuousOn (fun z => ‖∏ i ∈ s, b (a i) z‖) (closedBall 0 1) :=
    (continuousOn_finsetProd s fun i _ => b_cont (ha i)).norm
  have cl : IsClosed (closedBall (0 : ℂ) 1 ∩ (fun z => ‖∏ i ∈ s, b (a i) z‖) ⁻¹' Iic δ) :=
    c.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic
  obtain ⟨t, t1, ht⟩ := exists_lt_subset_ball (x := (0 : ℂ)) (r := 1) cl fun z hz => by
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_ne (by simpa using hz.1) fun h => ?_
    have := hz.2
    rw [mem_preimage, norm_prod, Finset.prod_eq_one fun i _ => b_circ _ (ha i) h] at this
    exact absurd this (not_le.mpr hδ)
  filter_upwards [near, Ioo_mem_nhdsLT t1] with r hr h2 ζ
  by_contra h
  have := ht ⟨ball_subset_closedBall (rcirc hr ζ), (not_le.mp h).le⟩
  rw [mem_ball_zero_iff, Means.circ_norm hr.1] at this
  exact lt_asymm h2.1 this

lemma le_of_factor {A C : ℝ≥0∞} (hC : C ≠ ∞) (h : ∀ δ ∈ Ioo (0 : ℝ) 1, A ≤ ENNReal.ofReal δ⁻¹ * C) :
    A ≤ C := by
  have t : Tendsto (fun δ : ℝ => ENNReal.ofReal δ⁻¹ * C) (𝓝[<] 1) (𝓝 C) := by
    have : Tendsto (fun δ : ℝ => ENNReal.ofReal δ⁻¹) (𝓝[<] 1) (𝓝 1) := by
      have := (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_inv₀ (one_ne_zero (α := ℝ)))
      simpa [Function.comp_def] using this.mono_left nhdsWithin_le_nhds
    simpa using ENNReal.Tendsto.mul_const this (Or.inr hC)
  exact ge_of_tendsto t (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) h)

/-- Step 4. Division by the Blaschke product keeps the norm. -/
lemma norm_quot (hp : p ≠ 0) (hf : MemH p f) (ha : ∀ i, a i ∈ D)
    (hs : Summable fun i => 1 - ‖a i‖) (dg : DifferentiableOn ℂ g D)
    (eq : ∀ z ∈ D, f z = B a z * g z) : hnorm p g = hnorm p f := by
  apply le_antisymm
  · have q : ∀ s : Finset ι, hnorm p (fun z => B (rest a s) z * g z) ≤ hnorm p f := by
      intro s
      have dC : DifferentiableOn ℂ (B (rest a s)) D := B_diff (fun i => ha i) (rest_sum hs s)
      refine le_of_factor hf.2.ne fun δ hδ => hnorm_le_of_near hp (dC.mul dg) ?_
      filter_upwards [near, finite_near ha s hδ.2] with r hr h
      refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := dil f r) (c := δ⁻¹)
        (cont_dil (dC.mul dg).continuousOn hr).aestronglyMeasurable (ae_of_all _ fun ζ => ?_) _).trans
        (mul_le_mul_right (dil_le_hnorm _ f hr) _)
      simp only [dil]
      rw [eq _ (rcirc hr ζ), split ha hs s (rcirc hr ζ), mul_assoc, norm_mul (∏ i ∈ s, _),
        ← mul_assoc]
      refine le_mul_of_one_le_left (norm_nonneg _) ?_
      rw [inv_mul_eq_div, one_le_div₀ hδ.1]
      exact h ζ
    refine iSup₂_le fun r hr => le_of_factor hf.2.ne fun δ hδ => ?_
    obtain ⟨s, small⟩ := (tail ha hs hr.2 (sub_pos.mpr hδ.2)).exists
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := dil (fun z => B (rest a s) z * g z) r)
      (c := δ⁻¹) (cont_dil dg.continuousOn hr).aestronglyMeasurable (ae_of_all _ fun ζ => ?_) _).trans
      (mul_le_mul_right ((dil_le_hnorm _ _ hr).trans (q s)) _)
    simp only [dil]
    rw [norm_mul, ← mul_assoc]
    refine le_mul_of_one_le_left (norm_nonneg _) ?_
    rw [inv_mul_eq_div, one_le_div₀ hδ.1]
    have h1 := small (r * ζ) (Means.circ_norm hr.1 ζ).le
    have h2 := norm_sub_norm_le 1 (B (rest a s) (r * ζ))
    rw [norm_one, norm_sub_rev] at h2
    linarith
  · refine iSup₂_mono fun r hr => ?_
    have := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := dil g r) (c := 1) (f := dil f r) (μ := m)
      (cont_dil hf.1.continuousOn hr).aestronglyMeasurable (ae_of_all _ fun ζ => ?_) p
    · simpa using this
    · simp only [dil]
      rw [eq _ (rcirc hr ζ), norm_mul]
      exact mul_le_mul_of_nonneg_right (B_le ha hs (rcirc hr ζ)) (norm_nonneg _)

/-- `ana.hardy.blaschke.proof`. Part (a): for points `a i` of the disc with
`∑ (1 - |a i|) < ∞` the product of the factors `b_{a i}` converges uniformly on every smaller disc,
is holomorphic with `|B| ≤ 1`, has exactly the zeros `a i` with their multiplicities, and its
radial limits exist and have absolute value `1` almost everywhere. Part (b): the zeros of a
function in `H^p`, `0 < p ≤ ∞`, satisfy this condition, and division by their Blaschke product
gives a function without zeros and with the same norm. -/
theorem blaschke :
    (∀ (ι : Type*) (a : ι → ℂ), (∀ i, a i ∈ D) → (Summable fun i => 1 - ‖a i‖) →
      (∀ r < 1, HasProdUniformlyOn (fun i z => b (a i) z) (B a) (closedBall 0 r)) ∧
      DifferentiableOn ℂ (B a) D ∧ (∀ z ∈ D, ‖B a z‖ ≤ 1) ∧
      (∀ z ∈ D, B a z = 0 ↔ ∃ i, a i = z) ∧
      (∀ z ∈ D, analyticOrderAt (B a) z = {i | a i = z}.encard) ∧
      ∀ᵐ ζ ∂m, ∃ w, ‖w‖ = 1 ∧ Rad (B a) ζ w) ∧
    ∀ p : ℝ≥0∞, p ≠ 0 → ∀ f, MemH p f → (∃ z ∈ D, f z ≠ 0) →
      (∃ (ι : Type) (a : ι → ℂ), Lists a f) ∧
      ∀ (ι : Type*) (a : ι → ℂ), Lists a f → (Summable fun i => 1 - ‖a i‖) ∧
        ∃ g, MemH p g ∧ (∀ z ∈ D, g z ≠ 0) ∧ (∀ z ∈ D, f z = B a z * g z) ∧
          hnorm p g = hnorm p f := by
  refine ⟨fun ι a ha hs => ⟨fun r hr => converge ha hs hr, B_diff ha hs, fun z hz => B_le ha hs hz,
    fun z hz => zero_iff (B_diff ha hs) ⟨ha, fun z hz => B_order ha hs hz⟩ hz,
    fun z hz => B_order ha hs hz, unimodular ha hs⟩,
    fun p hp f hf nz => ⟨exists_lists hf.1 nz, fun ι a L => ?_⟩⟩
  have hs := summable_zeros hp hf nz L
  obtain ⟨w, hw, fw⟩ := nz
  have Bn : ∃ z ∈ D, B a z ≠ 0 := ⟨w, hw, B_ne L.1 hs hw fun i h =>
    fw ((zero_iff hf.1 L hw).mpr ⟨i, h⟩)⟩
  obtain ⟨g, dg, gn, eq⟩ := quot hf.1 (B_diff L.1 hs) Bn fun z hz => by
    rw [L.2 z hz, B_order L.1 hs hz]
  have := norm_quot hp hf L.1 hs dg eq
  exact ⟨hs, g, ⟨dg, this ▸ hf.2⟩, gn, eq, this⟩

end
end Arche.Lessons.HardySpaces.Blaschke
