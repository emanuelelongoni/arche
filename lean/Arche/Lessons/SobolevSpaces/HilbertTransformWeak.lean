import Arche.Lessons.SobolevSpaces.HilbertTransformL2
import Arche.Lessons.SobolevSpaces.CalderonZygmund
import Arche.Lessons.SobolevSpaces.Marcinkiewicz

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Real
noncomputable section
namespace Arche.Lessons.SobolevSpaces.HilbertTransformWeak
open HilbertTransformDef HilbertTransformL2

/-! ### The operator on functions -/

/-- The operator `H` for a square integrable function, as a function; `0` for other functions. -/
def HT (u : ℝ → ℂ) : ℝ → ℂ :=
  open scoped Classical in if h : MemLp u 2 volume then H (h.toLp u) else 0

lemma HT_eq {u : ℝ → ℂ} (h : MemLp u 2 volume) : HT u = H (h.toLp u) := dite_eq_left h

lemma HT_meas (u : ℝ → ℂ) : AEStronglyMeasurable (HT u) volume := by
  unfold HT; split_ifs
  · exact Lp.aestronglyMeasurable _
  · exact aestronglyMeasurable_zero

lemma HT_memLp {u : ℝ → ℂ} (h : MemLp u 2 volume) : MemLp (HT u) 2 volume := by
  rw [HT_eq h]; exact Lp.memLp _

lemma HT_norm {u : ℝ → ℂ} (h : MemLp u 2 volume) : eLpNorm (HT u) 2 volume = eLpNorm u 2 volume := by
  have := H_norm (h.toLp u)
  rwa [Lp.norm_toLp, Lp.norm_def, ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) h.eLpNorm_ne_top,
    ← HT_eq h] at this

lemma HT_congr {u v : ℝ → ℂ} (h : MemLp u 2 volume) (e : u =ᵐ[volume] v) : HT u = HT v := by
  rw [HT_eq h, HT_eq (h.ae_eq e), (MemLp.toLp_eq_toLp_iff h (h.ae_eq e)).mpr e]

lemma HT_add {u v : ℝ → ℂ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    HT (u + v) =ᵐ[volume] HT u + HT v := by
  rw [HT_eq hu, HT_eq hv, HT_eq (hu.add hv), MemLp.toLp_add, map_add]
  exact Lp.coeFn_add _ _

lemma HT_sub {u v : ℝ → ℂ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    HT (u - v) =ᵐ[volume] HT u - HT v := by
  rw [HT_eq hu, HT_eq hv, HT_eq (hu.sub hv), MemLp.toLp_sub, map_sub]
  exact Lp.coeFn_sub _ _

lemma HT_test {f : ℝ → ℂ} (hf : IsTest f) : HT f =ᵐ[volume] hilbert f := by
  rw [HT_eq (hf.memLp 2)]; exact H_test hf

/-- Limits in the mean square, along a subsequence almost everywhere. -/
lemma HT_limit {u : ℕ → ℝ → ℂ} {v : ℝ → ℂ} (hu : ∀ j, MemLp (u j) 2 volume) (hv : MemLp v 2 volume)
    (h : Tendsto (fun j => eLpNorm (u j - v) 2 volume) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x, Tendsto (fun i => HT (u (ns i)) x) atTop (𝓝 (HT v x)) := by
  have t : Tendsto (fun j => eLpNorm (HT (u j) - HT v) 2 volume) atTop (𝓝 0) := by
    refine h.congr fun j => ?_
    rw [← HT_norm ((hu j).sub hv)]
    exact eLpNorm_congr_ae (HT_sub (hu j) hv)
  exact (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero t).exists_seq_tendsto_ae

/-! ### The decomposition on the line -/

/-- The decomposition of Calderón and Zygmund for `n = 1`, with intervals. -/
lemma line {f : ℝ → ℂ} (hf : Integrable f) {t : ℝ} (ht : 0 < t) :
    ∃ (J : Type) (_ : Countable J) (a l : J → ℝ) (g : ℝ → ℂ) (b : J → ℝ → ℂ),
      (∀ j, 0 < l j) ∧ Pairwise (Function.onFun Disjoint fun j => Ico (a j) (a j + l j)) ∧
      (∀ x, HasSum (fun j => b j x) (f x - g x)) ∧
      ∑' j, ENNReal.ofReal (l j) ≤ ENNReal.ofReal (1 / t) * ∫⁻ x, ‖f x‖ₑ ∧
      Integrable g ∧ (∀ᵐ x, ‖g x‖ ≤ 2 * t) ∧ ∫⁻ x, ‖g x‖ₑ ≤ ∫⁻ x, ‖f x‖ₑ ∧
      (∀ j, Integrable (b j) ∧ (∀ x ∉ Ico (a j) (a j + l j), b j x = 0) ∧ ∫ x, b j x = 0) ∧
      ∑' j, ∫⁻ x, ‖b j x‖ₑ ≤ 2 * ∫⁻ x, ‖f x‖ₑ := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have pe : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have ps : MeasurePreserving e.symm volume volume := pe.symm
  have back (h : ℝ → ℂ) : ∫⁻ x, ‖h (e x)‖ₑ = ∫⁻ x, ‖h x‖ₑ :=
    pe.lintegral_comp_emb e.measurableEmbedding fun x => ‖h x‖ₑ
  have forth (h : (Fin 1 → ℝ) → ℂ) : ∫⁻ x, ‖h (e.symm x)‖ₑ = ∫⁻ x, ‖h x‖ₑ :=
    ps.lintegral_comp_emb e.symm.measurableEmbedding fun x => ‖h x‖ₑ
  obtain ⟨J, hJ, Q, g, b, hQ, dQ, hs, ha, hg, hb, hg1, hc, hb1⟩ := CalderonZygmund.decomposition
    one_pos (f := fun x => f (e x)) ((pe.integrable_comp_emb e.measurableEmbedding).mpr hf) ht
  choose a l hl hQ using hQ
  have mem (j) (x : ℝ) : e.symm x ∈ Q j ↔ x ∈ Ico (a j 0) (a j 0 + l j) := by
    rw [hQ, CalderonZygmund.cube, mem_univ_pi]
    exact ⟨fun h => h 0, fun h i => by rw [Subsingleton.elim i 0]; exact h⟩
  rw [back] at ha hg1 hb1
  refine ⟨J, hJ, fun j => a j 0, l, fun x => g (e.symm x), fun j x => b j (e.symm x), hl, ?_, fun x => ?_,
    ?_, (ps.integrable_comp_emb e.symm.measurableEmbedding).mpr hg, ?_, ?_, fun j => ⟨?_, fun x hx => ?_, ?_⟩, ?_⟩
  · intro i j hij
    exact Set.disjoint_left.mpr fun x hi hj =>
      Set.disjoint_left.mp (dQ hij) ((mem i x).mpr hi) ((mem j x).mpr hj)
  · simpa using hs (e.symm x)
  · refine le_trans (le_of_eq (tsum_congr fun j => ?_)) ha
    rw [hQ, CalderonZygmund.volume_cube, pow_one]
  · have := ps.quasiMeasurePreserving.ae hb
    simpa using this
  · rw [forth g]; exact hg1
  · exact (ps.integrable_comp_emb e.symm.measurableEmbedding).mpr (hc j).1
  · exact (hc j).2.1 _ fun h => hx ((mem j x).mp h)
  · rw [ps.integral_comp e.symm.measurableEmbedding]; exact (hc j).2.2
  · simp only [forth]; exact hb1

/-! ### Step 3: the good part -/

lemma sq_norm {u : ℝ → ℂ} (hu : AEStronglyMeasurable u volume) :
    eLpNorm u 2 volume ^ 2 = ∫⁻ x, ‖u x‖ₑ ^ 2 := by
  have := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hu
  simpa using this

/-- Chebyshev's inequality in the mean square. -/
lemma cheb {u : ℝ → ℂ} (hu : AEStronglyMeasurable u volume) {s : ℝ} (hs : 0 < s) :
    volume {x | s < ‖u x‖} ≤ (ENNReal.ofReal (1 / s) * eLpNorm u 2 volume) ^ 2 := by
  have h0 : ENNReal.ofReal s ^ 2 ≠ 0 := (ENNReal.pow_pos (ENNReal.ofReal_pos.mpr hs) 2).ne'
  have ht : ENNReal.ofReal s ^ 2 ≠ ∞ := by finiteness
  have := meas_ge_le_lintegral_div (hu.eNorm.pow_const 2) h0 ht
  rw [mul_pow, sq_norm hu, one_div, ENNReal.ofReal_inv_of_pos hs, ← ENNReal.inv_pow, mul_comm,
    ← div_eq_mul_inv]
  refine (measure_mono fun x hx => ?_).trans this
  rw [mem_ofPred_eq, ← ofReal_norm]
  gcongr; exact le_of_lt hx

/-- Step 3. -/
lemma good {f g : ℝ → ℂ} {t : ℝ} (ht : 0 < t) (hg : Integrable g) (hb : ∀ᵐ x, ‖g x‖ ≤ 2 * t)
    (h1 : ∫⁻ x, ‖g x‖ₑ ≤ ∫⁻ x, ‖f x‖ₑ) :
    MemLp g 2 volume ∧
      volume {x | t / 2 < ‖HT g x‖} ≤ ENNReal.ofReal (8 / t) * ∫⁻ x, ‖f x‖ₑ := by
  have hm := hg.aestronglyMeasurable
  have sq : ∫⁻ x, ‖g x‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * t) * ∫⁻ x, ‖g x‖ₑ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono_ae (hb.mono fun x hx => by
      rw [pow_two]; gcongr; rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hx)
  have mem : MemLp g 2 volume := by
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, lt_top_iff_ne_top]
    intro h
    have := (sq_norm hm).trans_le sq
    rw [h, ENNReal.top_pow two_ne_zero, top_le_iff] at this
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.2.ne this
  refine ⟨mem, (cheb (HT_meas g) (half_pos ht)).trans ?_⟩
  rw [HT_norm mem, mul_pow, sq_norm hm]
  calc _ ≤ ENNReal.ofReal (1 / (t / 2)) ^ 2 * (ENNReal.ofReal (2 * t) * ∫⁻ x, ‖f x‖ₑ) := by
        gcongr; exact sq.trans (by gcongr)
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 2; field_simp; norm_num

/-! ### Step 4: one bad piece -/

/-- Step 4: away from the interval the transform is the integral of the definition. For test
functions near the interval this is the definition, and one passes to the limit. -/
lemma bad_eq {b : ℝ → ℂ} (hb : MemLp b 2 volume) {c l : ℝ} (hl : 0 < l)
    (h0 : ∀ x, l / 2 < |x - c| → b x = 0) :
    ∀ᵐ x, l ≤ |x - c| → HT b x = 1 / π * ∫ y, b y / (x - y) := by
  let χ : ContDiffBump c := ⟨l / 2, 3 * l / 4, by positivity, by linarith⟩
  choose φ hc hs hφ using fun j : ℕ => hb.exist_eLpNorm_sub_le (by simp) (by norm_num)
    (Nat.one_div_pos_of_nat (n := j) (α := ℝ))
  let ψ : ℕ → ℝ → ℂ := fun j x => (χ x : ℂ) * φ j x
  have tψ (j) : IsTest (ψ j) := by
    refine ⟨(Complex.ofRealCLM.contDiff.comp χ.contDiff).mul (hs j), ?_⟩
    exact (hc j).mul_left
  -- the product with the bump does not change `b`, and it does not increase the distance
  have near : Tendsto (fun j => eLpNorm (ψ j - b) 2 volume) atTop (𝓝 0) := by
    have lim : Tendsto (fun j : ℕ => ENNReal.ofReal (1 / ((j:ℝ) + 1))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => zero_le) fun j => ?_
    refine (eLpNorm_mono (((tψ j).memLp 2).sub hb).aestronglyMeasurable fun x => ?_).trans (hφ j)
    have e : (ψ j - b) x = (χ x : ℂ) * (φ j x - b x) := by
      simp only [ψ, Pi.sub_apply, mul_sub]
      congr 1
      by_cases h : l / 2 < |x - c|
      · rw [h0 x h, mul_zero]
      · rw [χ.one_of_mem_closedBall (by simpa [Real.dist_eq, χ] using h)]; simp
    rw [e, norm_mul, Pi.sub_apply, norm_sub_rev (b x), Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg χ.nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
  obtain ⟨ns, hn, hae⟩ := HT_limit (fun j => (tψ j).memLp 2) hb near
  have test : ∀ᵐ x, ∀ j, HT (ψ j) x = hilbert (ψ j) x := ae_all_iff.mpr fun j => HT_test (tψ j)
  filter_upwards [hae, test] with x h1 h2 hx
  have z (j) (y : ℝ) (hy : |x - y| < l / 4) : ψ j y = 0 := by
    have : χ y = 0 := χ.zero_of_le_dist (by
      have := abs_sub_abs_le_abs_sub (x - c) (x - y)
      rw [show x - c - (x - y) = y - c by ring] at this
      change 3 * l / 4 ≤ dist y c
      rw [Real.dist_eq]; linarith)
    simp [ψ, this]
  -- the kernel is bounded on the support of the bump
  let κ : ℝ → ℂ := (Metric.ball c (3 * l / 4)).indicator fun y => 1 / ((x:ℂ) - y)
  have mκ : MemLp κ 2 volume := by
    have mb : MeasurableSet (Metric.ball c (3 * l / 4)) := measurableSet_ball
    rw [memLp_indicator_iff_restrict mb.nullMeasurableSet]
    have : IsFiniteMeasure (volume.restrict (Metric.ball c (3 * l / 4))) :=
      ⟨by
        simpa using (measure_ball_lt_top (μ := (volume : Measure ℝ)) (x := c) (r := 3 * l / 4))⟩
    refine MemLp.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) (4 / l) ?_
    filter_upwards [ae_restrict_mem mb] with y hy
    rw [Metric.mem_ball, Real.dist_eq] at hy
    have d : l / 4 ≤ |x - y| := by
      have := abs_sub_abs_le_abs_sub (x - c) (y - c)
      rw [show x - c - (y - c) = x - y by ring] at this
      linarith
    rw [norm_div, norm_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show 4 / l = 1 / (l / 4) by field_simp]
    exact one_div_le_one_div_of_le (by positivity) d
  have ek {u : ℝ → ℂ} (hu : ∀ y ∉ Metric.ball c (3 * l / 4), u y = 0) :
      ∫ y, u y / ((x:ℂ) - y) = ∫ y, u y * κ y := by
    refine integral_congr_ae (.of_forall fun y => ?_)
    by_cases hy : y ∈ Metric.ball c (3 * l / 4)
    · simp only [κ, indicator_of_mem hy]; ring
    · simp [hu y hy]
  have ub (y) (hy : y ∉ Metric.ball c (3 * l / 4)) : b y = 0 := h0 y (by
    rw [Metric.mem_ball, Real.dist_eq, not_lt] at hy; linarith)
  have uψ (j y) (hy : y ∉ Metric.ball c (3 * l / 4)) : ψ j y = 0 := by
    have : χ y = 0 := χ.zero_of_le_dist (by simpa using hy)
    simp [ψ, this]
  have lim : Tendsto (fun j => ∫ y, ψ j y / ((x:ℂ) - y)) atTop (𝓝 (∫ y, b y / ((x:ℂ) - y))) := by
    rw [ek ub]; simp only [fun j => ek (uψ j)]
    refine tendsto_integral_of_L1' _ (.of_forall fun j => ((tψ j).memLp 2).integrable_mul mκ) ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun j => eLpNorm (ψ j - b) 2 volume * eLpNorm κ 2 volume) ?_ (fun _ => zero_le) fun j => ?_
    · simpa using ENNReal.Tendsto.mul_const near (.inr mκ.eLpNorm_ne_top)
    · have e : ((fun y => ψ j y * κ y) - fun y => b y * κ y) = (ψ j - b) • κ := by
        ext y; simp [sub_mul]
      simp only [e]
      exact eLpNorm_smul_le_mul_eLpNorm (((tψ j).memLp 2).sub hb).aestronglyMeasurable
        mκ.aestronglyMeasurable
  refine tendsto_nhds_unique h1 (((lim.comp hn.tendsto_atTop).const_mul (1 / (π:ℂ))).congr fun i => ?_)
  rw [h2, (far (by positivity : 0 < l / 4) (z (ns i))).2]; rfl

lemma shifted (c : ℝ) (F : ℝ → ℝ≥0∞) (S : Set ℝ) :
    ∫⁻ x in {x | x - c ∈ S}, F (x - c) = ∫⁻ z in S, F z :=
  (measurePreserving_sub_right volume c).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.subRight c).measurableEmbedding F S

/-- The integral of `l/z²` over `|z| ≥ l` is `2`. -/
lemma tail {l : ℝ} (hl : 0 < l) :
    ∫⁻ z in {z : ℝ | l ≤ |z|}, ENNReal.ofReal (l * |z| ^ (-2 : ℝ)) ≤ 2 := by
  let F : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (l * |z| ^ (-2 : ℝ))
  have r : ∫⁻ z in Ici l, F z = 1 := by
    calc _ = ∫⁻ z in Ioi l, ENNReal.ofReal l * ENNReal.ofReal (z ^ (-2 : ℝ)) := by
          rw [setLIntegral_congr Ioi_ae_eq_Ici.symm]
          refine setLIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
          simp only [F]; rw [abs_of_pos (hl.trans hz), ENNReal.ofReal_mul hl.le]
      _ = 1 := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Marcinkiewicz.beyond (by norm_num) hl,
            ← ENNReal.ofReal_mul hl.le]
          norm_num
          rw [Real.rpow_neg_one, mul_inv_cancel₀ hl.ne']
  have m : ∫⁻ z in Iic (-l), F z = ∫⁻ z in Ici l, F z := by
    have := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding F (Iic (-l))
    rw [← this]
    simp [F]
  calc _ ≤ ∫⁻ z in Ici l ∪ Iic (-l), F z := lintegral_mono_set (show {z : ℝ | l ≤ |z|} ⊆ _ from fun z (hz : l ≤ |z|) => by
        rcases le_abs.mp hz with h | h
        · exact .inl h
        · exact .inr (by rw [mem_Iic]; linarith))
    _ ≤ _ := lintegral_union_le _ _ _
    _ = 2 := by rw [m, r]; norm_num

/-- Step 4: as `b` has the mean zero, one may subtract `1/(x-c)` from the kernel. -/
lemma bad {b : ℝ → ℂ} (hb : MemLp b 2 volume) (hi : Integrable b) (hz : ∫ x, b x = 0) {c l : ℝ}
    (hl : 0 < l) (h0 : ∀ x, l / 2 < |x - c| → b x = 0) :
    ∫⁻ x in {x | l ≤ |x - c|}, ‖HT b x‖ₑ ≤ ENNReal.ofReal (2 / π) * ∫⁻ x, ‖b x‖ₑ := by
  have ms : MeasurableSet {x : ℝ | l ≤ |x - c|} :=
    measurableSet_le measurable_const ((continuous_id.sub continuous_const).abs.measurable)
  set N := ∫⁻ x, ‖b x‖ₑ
  have pt : ∀ᵐ x, x ∈ {x | l ≤ |x - c|} →
      ‖HT b x‖ₑ ≤ ENNReal.ofReal (1 / π) * N * ENNReal.ofReal (l * |x - c| ^ (-2 : ℝ)) := by
    filter_upwards [bad_eq hb hl h0] with x h hx
    have hx : l ≤ |x - c| := hx
    have xc : 0 < |x - c| := hl.trans_le hx
    -- the bound for the difference of the kernels
    have diff (y : ℝ) : ‖b y / ((x:ℂ) - y) - b y / ((x:ℂ) - c)‖ₑ ≤
        ‖b y‖ₑ * ENNReal.ofReal (l * |x - c| ^ (-2 : ℝ)) := by
      by_cases hy : l / 2 < |y - c|
      · simp [h0 y hy]
      have hy := not_lt.mp hy
      have xy : |x - c| / 2 ≤ |x - y| := by
        have := abs_sub_abs_le_abs_sub (x - c) (y - c)
        rw [show x - c - (y - c) = x - y by ring] at this
        linarith
      have x0 : ((x:ℂ) - c) ≠ 0 := by
        rw [← Complex.ofReal_sub]; exact_mod_cast abs_pos.mp xc
      have y0 : ((x:ℂ) - y) ≠ 0 := by
        rw [← Complex.ofReal_sub]; exact_mod_cast abs_pos.mp ((half_pos xc).trans_le xy)
      have e : b y / ((x:ℂ) - y) - b y / ((x:ℂ) - c) =
          b y * (((y - c) / ((x - y) * (x - c)) : ℝ) : ℂ) := by
        push_cast; field_simp; ring
      rw [e, eNorm_mul]
      gcongr
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul]
      refine ENNReal.ofReal_le_ofReal ?_
      calc _ ≤ (l / 2) / (|x - c| / 2 * |x - c|) := by gcongr
        _ = _ := by rw [Real.rpow_neg xc.le, Real.rpow_ofNat]; field_simp
    have ic : Integrable fun y => b y / ((x:ℂ) - c) := hi.div_const _
    have zero : ∫ y, b y / ((x:ℂ) - c) = 0 := by rw [integral_div, hz, zero_div]
    have id : Integrable fun y => b y / ((x:ℂ) - y) - b y / ((x:ℂ) - c) := by
      have mk : Measurable fun y : ℝ => ((x:ℂ) - y)⁻¹ := by fun_prop
      refine ⟨AEStronglyMeasurable.sub ?_ ic.aestronglyMeasurable, ?_⟩
      · simpa only [div_eq_mul_inv] using! hi.aestronglyMeasurable.mul mk.aestronglyMeasurable
      refine lt_of_le_of_lt (lintegral_mono diff) ?_
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top hi.2 ENNReal.ofReal_lt_top
    have iy : Integrable fun y => b y / ((x:ℂ) - y) := by
      exact (id.add ic).congr (.of_forall fun y => by simp)
    have main : ‖∫ y, b y / ((x:ℂ) - y)‖ₑ ≤ N * ENNReal.ofReal (l * |x - c| ^ (-2 : ℝ)) := by
      have e : ∫ y, b y / ((x:ℂ) - y) = ∫ y, (b y / ((x:ℂ) - y) - b y / ((x:ℂ) - c)) := by
        rw [integral_sub iy ic, zero, sub_zero]
      rw [e, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono diff)
    rw [h hx, eNorm_mul]
    calc _ ≤ ENNReal.ofReal (1 / π) * (N * ENNReal.ofReal (l * |x - c| ^ (-2 : ℝ))) := by
          refine mul_le_mul' (le_of_eq ?_) main
          rw [← ofReal_norm, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      _ = _ := (mul_assoc _ _ _).symm
  have shift : ∫⁻ x in {x | l ≤ |x - c|}, ENNReal.ofReal (l * |x - c| ^ (-2 : ℝ)) ≤ 2 := by
    refine le_trans (le_of_eq ?_) (tail hl)
    exact shifted c (fun z => ENNReal.ofReal (l * |z| ^ (-2 : ℝ))) {z | l ≤ |z|}
  calc _ ≤ ∫⁻ x in {x | l ≤ |x - c|}, ENNReal.ofReal (1 / π) * N * ENNReal.ofReal (l * |x - c| ^ (-2 : ℝ)) :=
        setLIntegral_mono_ae' ms pt
    _ ≤ ENNReal.ofReal (1 / π) * N * 2 := by
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hi.2.ne)]; gcongr
    _ = _ := by
        rw [show 2 / π = 1 / π * 2 by ring, ENNReal.ofReal_mul (by positivity)]
        simp only [ENNReal.ofReal_ofNat]; ring

/-! ### Step 5: the weak bound -/

/-- Step 5: the sum of the bad pieces converges in the mean square, so the transform of the sum
is at most the sum of the absolute values of the transforms. -/
lemma sum_bound {J : Type} [Countable J] {Q : J → Set ℝ} (dQ : Pairwise (Function.onFun Disjoint Q))
    {b : J → ℝ → ℂ} {B : ℝ → ℂ} (hB : MemLp B 2 volume) (hb : ∀ j, MemLp (b j) 2 volume)
    (h0 : ∀ j, ∀ x ∉ Q j, b j x = 0) (hs : ∀ x, HasSum (fun j => b j x) (B x)) :
    ∀ᵐ x, ‖HT B x‖ₑ ≤ ∑' j, ‖HT (b j) x‖ₑ := by
  classical
  obtain ⟨S, hS⟩ := exists_seq_tendsto (atTop : Filter (Finset J))
  -- a partial sum is `B` or `0` at each point
  have pt (T : Finset J) (x : ℝ) : ∑ j ∈ T, b j x = B x ∨ ∑ j ∈ T, b j x = 0 := by
    by_cases h : ∃ i ∈ T, x ∈ Q i
    · obtain ⟨i, hi, hx⟩ := h
      have z (j) (hj : j ≠ i) : b j x = 0 := h0 j x fun h => Set.disjoint_left.mp (dQ hj) h hx
      left
      rw [Finset.sum_eq_single i (fun j _ hj => z j hj) (fun h => absurd hi h)]
      exact (hasSum_single i z).unique (hs x)
    · push Not at h
      exact .inr (Finset.sum_eq_zero fun j hj => h0 j x (h j hj))
  have mS (T : Finset J) : MemLp (fun x => ∑ j ∈ T, b j x) 2 volume := memLp_finsetSum T fun j _ => hb j
  have near : Tendsto (fun n => eLpNorm ((fun x => ∑ j ∈ S n, b j x) - B) 2 volume) atTop (𝓝 0) := by
    refine Weak.dominated (by simp) hB (fun n => ((mS (S n)).sub hB).aestronglyMeasurable)
      (fun n x => ?_) fun x => ?_
    · rw [Pi.sub_apply]
      rcases pt (S n) x with h | h <;> rw [h] <;> simp
    · simpa using ((hs x).comp hS).sub_const (B x)
  obtain ⟨ns, hn, hae⟩ := HT_limit (fun n => mS (S n)) hB near
  have lin (T : Finset J) : HT (fun x => ∑ j ∈ T, b j x) =ᵐ[volume] fun x => ∑ j ∈ T, HT (b j) x := by
    induction T using Finset.induction_on with
    | empty =>
      have z : MemLp (0 : ℝ → ℂ) 2 volume := .zero
      have : HT (0 : ℝ → ℂ) =ᵐ[volume] 0 := by
        have := HT_sub z z
        rw [sub_zero] at this
        exact this.trans (.of_forall fun x => by simp)
      simpa using! this
    | insert i T hi ih =>
      have := HT_add (hb i) (mS T)
      simp only [Finset.sum_insert hi]
      exact this.trans (ih.mono fun x hx => by rw [Pi.add_apply, hx])
  filter_upwards [hae, ae_all_iff.mpr fun n => lin (S n)] with x h1 h2
  refine le_of_tendsto' h1.eNorm fun i => ?_
  rw [h2]
  exact (eNorm_sum_le _ _).trans (sum_le_tsum _)

/-- Step 5: the weak bound with the constant `13`. -/
theorem weak {f : ℝ → ℂ} (h1 : Integrable f) (h2 : MemLp f 2 volume) {t : ℝ} (ht : 0 < t) :
    volume {x | t < ‖HT f x‖} ≤ ENNReal.ofReal (13 / t) * ∫⁻ x, ‖f x‖ₑ := by
  obtain ⟨J, hJ, a, l, g, b, hl, dQ, hs, ha, ig, bg, hg1, hc, hb1⟩ := line h1 ht
  set N := ∫⁻ x, ‖f x‖ₑ
  obtain ⟨mg, G⟩ := good (f := f) ht ig bg hg1
  have mB : MemLp (f - g) 2 volume := h2.sub mg
  -- each bad piece is the restriction of `f - g` to its interval
  have bj (j) : b j = (Ico (a j) (a j + l j)).indicator (f - g) := by
    ext x
    by_cases hx : x ∈ Ico (a j) (a j + l j)
    · rw [indicator_of_mem hx, Pi.sub_apply]
      exact ((hs x).unique (hasSum_single j fun i hi => (hc i).2.1 x fun h =>
        Set.disjoint_left.mp (dQ hi) h hx)).symm
    · rw [indicator_of_notMem hx, (hc j).2.1 x hx]
  have mb (j) : MemLp (b j) 2 volume := by rw [bj j]; exact mB.indicator measurableSet_Ico.nullMeasurableSet
  let c : J → ℝ := fun j => a j + l j / 2
  have each (j) : ∫⁻ x in {x | l j ≤ |x - c j|}, ‖HT (b j) x‖ₑ ≤
      ENNReal.ofReal (2 / π) * ∫⁻ x, ‖b j x‖ₑ :=
    bad (mb j) (hc j).1 (hc j).2.2 (hl j) fun x hx => (hc j).2.1 x fun h => by
      have : |x - c j| ≤ l j / 2 := by
        rw [abs_le]; constructor <;> simp only [c] <;> linarith [h.1, h.2]
      linarith
  -- the union of the doubled intervals
  let D : Set ℝ := ⋃ j, {x | |x - c j| < l j}
  have mD : MeasurableSet D := .iUnion fun j =>
    measurableSet_lt ((continuous_id.sub continuous_const).abs.measurable) measurable_const
  have vD : volume D ≤ ENNReal.ofReal (2 / t) * N := by
    calc _ ≤ ∑' j, volume {x | |x - c j| < l j} := measure_iUnion_le _
      _ = ∑' j, 2 * ENNReal.ofReal (l j) := tsum_congr fun j => by
          have : {x | |x - c j| < l j} = Metric.ball (c j) (l j) := by
            ext x; rw [Metric.mem_ball, Real.dist_eq]; rfl
          rw [this, Real.volume_ball, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
      _ ≤ _ := by
          rw [ENNReal.tsum_mul_left, show 2 / t = 2 * (1 / t) by ring, ENNReal.ofReal_mul zero_le_two,
            ENNReal.ofReal_ofNat, mul_assoc]
          gcongr
  have out : ∫⁻ x in Dᶜ, ‖HT (f - g) x‖ₑ ≤ ENNReal.ofReal (4 / π) * N := by
    calc _ ≤ ∫⁻ x in Dᶜ, ∑' j, ‖HT (b j) x‖ₑ :=
          lintegral_mono_ae (ae_restrict_of_ae (sum_bound dQ mB mb (fun j => (hc j).2.1) hs))
      _ = ∑' j, ∫⁻ x in Dᶜ, ‖HT (b j) x‖ₑ :=
          lintegral_tsum fun j => (HT_meas (b j)).eNorm.restrict
      _ ≤ ∑' j, ENNReal.ofReal (2 / π) * ∫⁻ x, ‖b j x‖ₑ := by
          refine tsum_le_tsum fun j => (lintegral_mono_set fun x hx => ?_).trans (each j)
          exact not_lt.mp fun h => hx (mem_iUnion.mpr ⟨j, show |x - c j| < l j from h⟩)
      _ ≤ _ := by
          rw [ENNReal.tsum_mul_left, show 4 / π = 2 / π * 2 by ring, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_ofNat, mul_assoc]
          gcongr
  have third : volume ({x | t / 2 < ‖HT (f - g) x‖} \ D) ≤ ENNReal.ofReal (8 / (π * t)) * N := by
    have h0 : ENNReal.ofReal (t / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (half_pos ht)).ne'
    have m := meas_ge_le_lintegral_div (μ := volume.restrict Dᶜ) (HT_meas (f - g)).eNorm.restrict h0
      ENNReal.ofReal_ne_top
    calc _ ≤ volume.restrict Dᶜ {x | ENNReal.ofReal (t / 2) ≤ ‖HT (f - g) x‖ₑ} := by
          rw [Measure.restrict_apply' mD.compl]
          refine measure_mono fun x hx => ⟨?_, hx.2⟩
          rw [mem_ofPred_eq, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (le_of_lt hx.1)
      _ ≤ (ENNReal.ofReal (4 / π) * N) / ENNReal.ofReal (t / 2) := m.trans (by gcongr)
      _ = _ := by
          rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (half_pos ht), mul_right_comm,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2; field_simp; norm_num
  have cover : volume {x | t < ‖HT f x‖} ≤ volume {x | t / 2 < ‖HT g x‖} + (volume D +
      volume ({x | t / 2 < ‖HT (f - g) x‖} \ D)) := by
    refine (measure_mono_ae ?_).trans ((measure_union_le _ (D ∪ ({x | t / 2 < ‖HT (f - g) x‖} \ D))).trans
      (add_le_add le_rfl (measure_union_le _ _)))
    filter_upwards [HT_sub h2 mg] with x hx h
    by_contra hn
    simp only [mem_union, Set.mem_sdiff, not_or, not_and, not_not, mem_ofPred_eq] at hn
    have e : HT f x = HT g x + HT (f - g) x := by rw [hx, Pi.sub_apply]; ring
    have i1 : ‖HT g x‖ ≤ t / 2 := not_lt.mp hn.1
    have i2 : ‖HT (f - g) x‖ ≤ t / 2 := not_lt.mp fun k => hn.2.1 (hn.2.2 k)
    have i3 : t < ‖HT f x‖ := h
    rw [e] at i3
    linarith [norm_add_le (HT g x) (HT (f - g) x)]
  refine (cover.trans (add_le_add G (add_le_add vD third))).trans ?_
  rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  gcongr
  have : 8 / (π * t) ≤ 3 / t := by
    rw [div_le_div_iff₀ (by positivity) ht]; nlinarith [Real.pi_gt_three]
  calc _ ≤ 8 / t + (2 / t + 3 / t) := by gcongr
    _ = _ := by ring

/-- Part (b): the weak bound for the extension of `H` to the square integrable functions. -/
theorem part_b {f : ℝ → ℂ} (h1 : MemLp f 1 volume) (h2 : MemLp f 2 volume) {t : ℝ} (ht : 0 < t) :
    volume {x | t < ‖H (h2.toLp f) x‖} ≤ ENNReal.ofReal (13 / t) * eLpNorm f 1 volume := by
  rw [eLpNorm_one_eq_lintegral_eNorm h1.aestronglyMeasurable, ← HT_eq h2]
  exact weak (memLp_one_iff_integrable.mp h1) h2 ht

end Arche.Lessons.SobolevSpaces.HilbertTransformWeak
