import Arche.Developments.Treatises.ComingBack
import Arche.Lessons.HyperbolicDynamics.Toral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Dynamics.Ergodic.InducedMap.Kac
import TauCeti.Probability.Ergodic.PointwiseErgodic

/-!
Certificates for the treatise "Coming back" (`film`), second part: areas, averages and returns.
Mixing and the number of fixed points come from our own certificate for hyperbolic maps of the torus,
Birkhoff's and Kac's theorems from TauCeti, Poincaré's from Mathlib.

A region is a measurable set, and its area is Mathlib's `volume`, for which the whole square has the
area `1`.
-/

namespace Arche.Developments.Treatises.ComingBack

open Matrix Function Filter Topology MeasureTheory
open Arche.Lessons.HyperbolicDynamics Arche.Lessons.HyperbolicDynamics.Toral

noncomputable section

/-! ### The rule as a map of `Fin 2 → ℝ/ℤ`, for the use of the library -/

abbrev ν : Measure (Fin 2 → UnitAddCircle) := Measure.pi fun _ => AddCircle.haarAddCircle

lemma hd : M.det = 1 ∨ M.det = -1 := Or.inl det_M

lemma hyp : Hyperbolic (lin M hd) := by
  intro z hz h1
  have c : ((lin M hd : V 2 ≃L[ℝ] V 2) : V 2 →L[ℝ] V 2).toLinearMap = (R M).mulVecLin := rfl
  rw [c, Matrix.charpoly_mulVecLin, Matrix.charpoly_fin_two] at hz
  have h : z ^ 2 - 3 * z + 1 = 0 := by
    simp [M, trace_fin_two, det_fin_two] at hz
    linear_combination hz
  have hc : z * (starRingEnd ℂ) z = 1 := by rw [Complex.mul_conj', h1]; norm_num
  have hsum : z + (starRingEnd ℂ) z = 3 := by
    linear_combination (starRingEnd ℂ) z * h - (z - 3) * hc
  have hre := congrArg Complex.re hsum
  simp only [Complex.add_re, Complex.conj_re] at hre
  have := Complex.re_le_norm z
  norm_num at hre
  linarith

lemma mix0 (S S' : Set (T 2)) (hS : MeasurableSet S) (hS' : MeasurableSet S') :
    Tendsto (fun k => ν.real ((tor M)^[k] ⁻¹' S ∩ S')) atTop (𝓝 (ν.real S * ν.real S')) :=
  mixing hd hyp S S' hS hS'

section
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

lemma approx0 (S : Set (T 2)) (hS : MeasurableSet S) {ε : ℝ} (he : 0 < ε) :
    ∃ (s : Finset (Fin 2 → ℤ)) (c : (Fin 2 → ℤ) → ℂ),
      ∫ x, ‖S.indicator (fun _ => 1) x - ∑ m ∈ s, c m * UnitAddTorus.mFourier m x‖ ^ 2 ∂ν < ε := by
  let f : L2 2 := ind S hS
  have h := UnitAddTorus.hasSum_mFourier_series_L2 f
  obtain ⟨s, hs⟩ := (Metric.tendsto_nhds.mp h (√ε) (by positivity)).exists
  refine ⟨s, UnitAddTorus.mFourierCoeff f, ?_⟩
  let g : L2 2 := f - ∑ m ∈ s, UnitAddTorus.mFourierCoeff f m • wave m
  have hg : ‖g‖ ^ 2 < ε := by
    rw [dist_comm, dist_eq_norm] at hs
    calc ‖g‖ ^ 2 < √ε ^ 2 := by gcongr
      _ = ε := Real.sq_sqrt he.le
  have n : ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 := by
    have := congrArg RCLike.re (L2.inner_def (𝕜 := ℂ) g g)
    rw [inner_self_eq_norm_sq, ← integral_re (L2.integrable_inner g g)] at this
    simpa only [inner_self_eq_norm_sq] using this
  rw [n] at hg
  refine lt_of_eq_of_lt (integral_congr_ae ?_) hg
  have a1 : (f : T 2 → ℂ) =ᵐ[volume] S.indicator fun _ => 1 := indicatorConstLp_coeFn
  have a2 := Lp.coeFn_sub f (∑ m ∈ s, UnitAddTorus.mFourierCoeff f m • wave m)
  have a3 := Lp.coeFn_finsetSum s fun m => UnitAddTorus.mFourierCoeff f m • wave (n := 2) m
  have a4 : ∀ᵐ x : T 2, ∀ m ∈ s, (UnitAddTorus.mFourierCoeff f m • wave m : L2 2) x =
      UnitAddTorus.mFourierCoeff f m * UnitAddTorus.mFourier m x := by
    rw [Filter.eventually_all_finset]
    intro m _
    filter_upwards [Lp.coeFn_smul (UnitAddTorus.mFourierCoeff f m) (wave (n := 2) m),
      UnitAddTorus.coeFn_mFourierLp 2 m] with x h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  filter_upwards [a1, a2, a3, a4] with x h1 h2 h3 h4
  have : g x = S.indicator (fun _ => 1) x -
      ∑ m ∈ s, UnitAddTorus.mFourierCoeff f m * UnitAddTorus.mFourier m x := by
    change (f - ∑ m ∈ s, UnitAddTorus.mFourierCoeff f m • wave m : L2 2) x = _
    rw [h2, Pi.sub_apply, h1, h3, Finset.sum_apply, Finset.sum_congr rfl h4]
  rw [this]
end

/-- The two ways to write a point of the square. -/
abbrev two : (Fin 2 → UnitAddCircle) ≃ᵐ Square := MeasurableEquiv.finTwoArrow

lemma volume_haar : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
  rw [AddCircle.volume_eq_smul_haarAddCircle]; simp

instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := by
  rw [volume_haar]; infer_instance

instance : IsProbabilityMeasure (volume : Measure Square) :=
  inferInstanceAs (IsProbabilityMeasure ((volume : Measure UnitAddCircle).prod volume))

lemma two_mp : MeasurePreserving two ν volume := by
  have h := measurePreserving_finTwoArrow (AddCircle.haarAddCircle : Measure UnitAddCircle)
  have e : (volume : Measure Square) = (AddCircle.haarAddCircle : Measure UnitAddCircle).prod
      (AddCircle.haarAddCircle : Measure UnitAddCircle) := by
    rw [← volume_haar]; rfl
  rw [e]; exact h

lemma two_rule (x : T 2) : two (tor M x) = rule (two x) := by
  have h (i : Fin 2) : tor M x i = M i 0 • x 0 + M i 1 • x 1 := Fin.sum_univ_two _
  ext
  · change tor M x 0 = 2 • x 0 + x 1
    rw [h, show M 0 0 = 2 from rfl, show M 0 1 = 1 from rfl, one_zsmul, two_zsmul, two_nsmul]
  · change tor M x 1 = x 0 + x 1
    rw [h, show M 1 0 = 1 from rfl, show M 1 1 = 1 from rfl, one_zsmul, one_zsmul]

lemma two_iter (k : ℕ) (x : T 2) : two ((tor M)^[k] x) = rule^[k] (two x) :=
  (Function.Semiconj.iterate_right two_rule k) x

/-! ### The rule keeps areas -/

/-- The area of a region of the square. The whole square has the area `1`. -/
def area (U : Set Square) : ℝ := volume.real U

theorem area_square : area Set.univ = 1 := by simp [area]

/-- "No area changes", as a statement about the map. -/
theorem keeps_area : MeasurePreserving rule volume volume := by
  have p : MeasurePreserving (tor M) ν ν := preserves hd
  have h := (two_mp.comp p).comp (two_mp.symm two)
  have e : (two ∘ tor M) ∘ two.symm = rule := by
    funext x
    simp only [Function.comp_apply, two_rule, MeasurableEquiv.apply_symm_apply]
  rwa [e] at h

lemma image_iter (k : ℕ) (U : Set Square) : rule^[k] '' U = undo^[k] ⁻¹' U :=
  congrFun (Set.image_eq_preimage_of_inverse (rule_undone.1.iterate k) (rule_undone.2.iterate k)) U

lemma measurable_undo : Measurable undo := nothing_torn.2.measurable

lemma measurable_image (k : ℕ) {U : Set Square} (hU : MeasurableSet U) :
    MeasurableSet (rule^[k] '' U) := by
  rw [image_iter]; exact measurable_undo.iterate k hU

lemma image_inter (k : ℕ) {U V : Set Square} (hU : MeasurableSet U) (hV : MeasurableSet V) :
    area (rule^[k] '' U ∩ V) = area (rule^[k] ⁻¹' V ∩ U) := by
  unfold area
  rw [← (keeps_area.iterate k).measureReal_preimage
    ((measurable_image k hU).inter hV).nullMeasurableSet, Set.preimage_inter,
    Set.preimage_image_eq _ (rule_undone.1.iterate k).injective, Set.inter_comm]

/-- "No area changes": a region and the region to which the rule carries it have the same area. -/
theorem no_area_changes {U : Set Square} (hU : MeasurableSet U) : area (rule '' U) = area U := by
  simpa using image_inter 1 hU MeasurableSet.univ

/-! ### The waves -/

/-- The wave with the numbers `(m,n)`. -/
def ripple (q : ℤ × ℤ) (p : Square) : ℂ := AddCircle.fourier q.1 p.1 * AddCircle.fourier q.2 p.2

/-- "`e_{m,n}(x,y) = e^{2πi(mx+ny)}`." -/
theorem ripple_formula (m n : ℤ) (x y : ℝ) :
    ripple (m, n) ((x : UnitAddCircle), (y : UnitAddCircle)) =
      Complex.exp (2 * Real.pi * Complex.I * (m * x + n * y)) := by
  simp only [ripple, AddCircle.fourier_coe_apply, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- "The rule turns each wave into another wave, and `(m,n)` into `(2m+n, m+n)`." -/
theorem rule_turns_waves (q : ℤ × ℤ) (p : Square) : ripple q (rule p) = ripple (pair q) p := by
  obtain ⟨m, n⟩ := q
  obtain ⟨x, y⟩ := p
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
  have e := rule_coe (x, y)
  change ripple (m, n) (rule ((x : UnitAddCircle), (y : UnitAddCircle))) =
    ripple (2 * m + n, m + n) ((x : UnitAddCircle), (y : UnitAddCircle))
  rw [e, ripple_formula, ripple_formula]
  congr 1; simp only [move]; push_cast; ring

/-- In the film the picture moves with the grains, so after one step it is the old picture taken at the
undone point. That too turns each wave into another wave, and `(m,n)` into `(m-n, 2n-m)`. -/
theorem film_turns_waves (q : ℤ × ℤ) (p : Square) : ripple q (undo p) = ripple (pairBack q) p := by
  conv_rhs => rw [← rule_undone.2 p, rule_turns_waves, pair_pairBack q]

lemma ripple_iter (k : ℕ) (q : ℤ × ℤ) (p : Square) :
    ripple q (rule^[k] p) = ripple (pair^[k] q) p := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', rule_turns_waves, ih, ← iterate_succ_apply]

lemma ripple_continuous (q : ℤ × ℤ) : Continuous (ripple q) := by unfold ripple; fun_prop

lemma ripple_mul (q r : ℤ × ℤ) (p : Square) : ripple q p * ripple r p = ripple (q + r) p := by
  simp only [ripple, Prod.fst_add, Prod.snd_add, AddCircle.fourier_add]; ring

/-- The average of a wave over the square is `0`, unless it is the constant one. So the average of a
product of two waves is `0`, unless their numbers add up to `(0,0)`. -/
theorem average_wave (q : ℤ × ℤ) : ∫ p, ripple q p = if q = 0 then 1 else 0 := by
  have one (n : ℤ) : ∫ x : UnitAddCircle, AddCircle.fourier n x = if n = 0 then 1 else 0 := by
    split_ifs with h
    · subst h; simp
    · exact integral_eq_zero_of_add_right_eq_neg (AddCircle.fourier_add_half_inv_index h one_pos)
  have := integral_prod_mul (μ := (volume : Measure UnitAddCircle))
    (ν := (volume : Measure UnitAddCircle)) (fun x => AddCircle.fourier q.1 x)
    (fun x => AddCircle.fourier q.2 x)
  rw [one, one] at this
  refine this.trans ?_
  by_cases h1 : q.1 = 0 <;> by_cases h2 : q.2 = 0 <;> simp [h1, h2, Prod.ext_iff]

lemma integrable_of_continuous {f : Square → ℂ} (h : Continuous f) : Integrable f :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- A picture that is a sum of finitely many waves. -/
def picture (s : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ) (p : Square) : ℂ := ∑ q ∈ s, a q * ripple q p

lemma picture_continuous (s : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ) : Continuous (picture s a) :=
  continuous_finsetSum _ fun q _ => continuous_const.mul (ripple_continuous q)

/-- "Now take two pictures `f` and `g` that are sums of finitely many waves. Let `f` run `k` steps,
multiply by `g`, and take the average over the square. … For large `k` … nothing is left but the
product of the two constants, and these are the averages of `f` and of `g`": from some `k` on, the
average is exactly the product. -/
theorem finite_sums_mix (s t : Finset (ℤ × ℤ)) (a b : ℤ × ℤ → ℂ) : ∀ᶠ k in atTop,
    ∫ p, picture s a (undo^[k] p) * picture t b p =
      (∫ p, picture s a p) * ∫ p, picture t b p := by
  have h : ∀ᶠ k : ℕ in atTop, ∀ r ∈ t, ∀ q ∈ s, ∫ p, ripple (q + pair^[k] r) p =
      (∫ p, ripple q p) * ∫ p, ripple r p := by
    rw [Filter.eventually_all_finset]; intro r _
    rw [Filter.eventually_all_finset]; intro q _
    by_cases hr : r = 0
    · refine Eventually.of_forall fun k => ?_
      have : pair^[k] 0 = 0 := iterate_fixed (by rfl) k
      simp [hr, this, average_wave]
    · have := (runs_away hr).2.eventually ((Set.finite_singleton (-q)).compl_mem_cofinite)
      filter_upwards [this] with k hk
      have : q + pair^[k] r ≠ 0 := fun e => hk (by simpa using (neg_eq_of_add_eq_zero_right e).symm)
      simp [average_wave, hr, this]
  filter_upwards [h] with k hk
  have mp := keeps_area.iterate k
  have em : MeasurableEmbedding rule^[k] := (MeasurableEquiv.mk
    ⟨rule^[k], undo^[k], rule_undone.1.iterate k, rule_undone.2.iterate k⟩ mp.measurable
    (measurable_undo.iterate k)).measurableEmbedding
  rw [← mp.integral_comp em]
  have int (u : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ) :
      ∫ p, picture u c p = ∑ q ∈ u, c q * ∫ p, ripple q p := by
    unfold picture
    rw [integral_finsetSum _ fun q _ =>
      (integrable_of_continuous (ripple_continuous q)).const_mul _]
    simp_rw [integral_const_mul]
  rw [int, int, Finset.sum_mul_sum]
  have e (p : Square) : picture s a (undo^[k] (rule^[k] p)) * picture t b (rule^[k] p) =
      ∑ q ∈ s, ∑ r ∈ t, (a q * b r) * ripple (q + pair^[k] r) p := by
    rw [rule_undone.1.iterate k p]
    simp only [picture]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
    rw [ripple_iter, ← ripple_mul]; ring
  simp_rw [e]
  rw [integral_finsetSum _ fun q _ => integrable_finsetSum _ fun r _ =>
    (integrable_of_continuous (ripple_continuous _)).const_mul _]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [integral_finsetSum _ fun r _ =>
    (integrable_of_continuous (ripple_continuous _)).const_mul _]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [integral_const_mul, hk r hr q hq]; ring

/-- "It can be approached by such sums as closely as one likes, if the error is measured by its average
square." The text takes this theorem of Fischer and Riesz on trust. -/
theorem waves_suffice {U : Set Square} (hU : MeasurableSet U) {ε : ℝ} (he : 0 < ε) :
    ∃ s a, ∫ p, ‖U.indicator (fun _ => 1) p - picture s a p‖ ^ 2 < ε := by
  obtain ⟨s, c, h⟩ := approx0 (two ⁻¹' U) (two.measurable hU) he
  let e : (Fin 2 → ℤ) ≃ ℤ × ℤ := finTwoArrowEquiv ℤ
  refine ⟨s.map e.toEmbedding, fun q => c (e.symm q), ?_⟩
  rw [← two_mp.integral_comp two.measurableEmbedding]
  convert h using 6 with x
  · rfl
  rw [picture, Finset.sum_map]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
  congr 1
  exact (Fin.prod_univ_two fun i => AddCircle.fourier (m i) (x i)).symm

/-- "The rule does not change that error": running a picture one step changes no average square. -/
theorem error_unchanged (f : Square → ℂ) : ∫ p, ‖f (undo p)‖ ^ 2 = ∫ p, ‖f p‖ ^ 2 := by
  have em : MeasurableEmbedding rule := (MeasurableEquiv.mk
    ⟨rule, undo, rule_undone.1, rule_undone.2⟩ keeps_area.measurable
    measurable_undo).measurableEmbedding
  rw [← keeps_area.integral_comp em]
  simp only [rule_undone.1 _]

/-! ### Forgotten -/

lemma mixing_preimage {U V : Set Square} (hU : MeasurableSet U) (hV : MeasurableSet V) :
    Tendsto (fun k => area (rule^[k] ⁻¹' U ∩ V)) atTop (𝓝 (area U * area V)) := by
  have h := mix0 (two ⁻¹' U) (two ⁻¹' V) (two.measurable hU) (two.measurable hV)
  have e (W : Set Square) (hW : MeasurableSet W) : ν.real (two ⁻¹' W) = area W :=
    two_mp.measureReal_preimage hW.nullMeasurableSet
  rw [e U hU, e V hV] at h
  refine h.congr fun k => ?_
  rw [← e _ (((keeps_area.measurable.iterate k) hU).inter hV)]
  congr 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, two_iter]

/-- The product form of the mixing statement: the area of the ink in `V` after `k` steps tends to the
product of the two areas. -/
theorem mixing_product {U V : Set Square} (hU : MeasurableSet U) (hV : MeasurableSet V) :
    Tendsto (fun k => area (rule^[k] '' U ∩ V)) atTop (𝓝 (area U * area V)) := by
  simp_rw [image_inter _ hU hV]
  simpa [mul_comm] using mixing_preimage hV hU

/-- "After many steps the share of ink in `V` is as near as you like to the share of `U` in the whole
square." The ink is poured on `U`; after `k` steps it covers the `k`-th image of `U`. -/
theorem ink_mixes {U V : Set Square} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (h : area V ≠ 0) :
    Tendsto (fun k => area (rule^[k] '' U ∩ V) / area V) atTop (𝓝 (area U)) := by
  simpa [h] using (mixing_product hU hV).div_const (area V)

/-- "Suppose that the rule carries a region `U` to itself. … The area `A` of `U` satisfies `A = A²`,
and is `0` or `1`. The square cannot be divided." -/
theorem square_undivided {U : Set Square} (hU : MeasurableSet U) (h : rule '' U = U) :
    area U = area U ^ 2 ∧ (area U = 0 ∨ area U = 1) := by
  have it (k : ℕ) : rule^[k] '' U = U := by
    induction k with
    | zero => simp
    | succ k ih => rw [iterate_succ, Set.image_comp, h, ih]
  have m := mixing_product hU hU
  simp only [it, Set.inter_self] at m
  have e := tendsto_nhds_unique tendsto_const_nhds m
  refine ⟨by rw [sq]; exact e, ?_⟩
  have : area U * (area U - 1) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- A map that keeps areas is ergodic if every region that is its own preimage has area `0` or `1`. -/
lemma ergodic_of {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}
    (hT : MeasurePreserving T μ μ)
    (h : ∀ s, MeasurableSet s → T ⁻¹' s = s → μ.real s = 0 ∨ μ.real s = 1) : Ergodic T μ := by
  refine ⟨hT, ⟨fun s hs hinv => ?_⟩⟩
  obtain ⟨t, ht, e, i⟩ := hT.quasiMeasurePreserving.exists_preimage_eq_of_preimage_ae
    hT.measurable hs hinv
  refine EventuallyEmptyOrUniv.congr ?_ e
  rw [eventuallyEmptyOrUniv_iff]
  rcases h t ht i with h | h
  · exact Or.inr (measure_eq_zero_iff_ae_notMem.mp ((measureReal_eq_zero_iff).mp h))
  · exact Or.inl ((prob_compl_eq_zero_iff ht).mpr (by
      rw [measureReal_def] at h
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ t), h, ENNReal.ofReal_one]))

/-- The same in Mathlib's word: the rule is ergodic. -/
theorem ergodic_rule : Ergodic rule volume := by
  refine ergodic_of keeps_area fun s hs hinv => (square_undivided hs ?_).2
  conv_lhs => rw [← hinv]
  exact Set.image_preimage_eq _ rule_undone.2.surjective

open scoped Classical in
/-- How many of the first `n` places of the point `x` lie in `U`: `x`, `T x`, …, `T^(n-1) x`. -/
def visits {X : Type*} (T : X → X) (U : Set X) (x : X) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun k => T^[k] x ∈ U).card

/-- "Take any region, and almost every point spends in it a share of its time equal to its share of
the area." With Birkhoff's ergodic theorem, which the text takes on trust. -/
theorem share_of_time {U : Set Square} (hU : MeasurableSet U) :
    ∀ᵐ p, Tendsto (fun n => (visits rule U p n : ℝ) / n) atTop (𝓝 (area U)) := by
  classical
  have := ergodic_rule.ae_tendsto_card_filter_iterate_mem_div_of_isProbabilityMeasure
    hU.nullMeasurableSet
  simpa only [visits, area, Finset.filter_congr_decidable] using this

/-- Birkhoff's ergodic theorem, as the text uses it: if a map keeps areas, and every region
that is its own preimage has the area `0` or `1`, then almost every point spends in every region its
share of time. -/
theorem birkhoff {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}
    (hT : MeasurePreserving T μ μ)
    (h : ∀ s, MeasurableSet s → T ⁻¹' s = s → μ.real s = 0 ∨ μ.real s = 1) {U : Set X} (hU : MeasurableSet U) :
    ∀ᵐ x ∂μ, Tendsto (fun n => (visits T U x n : ℝ) / n) atTop (𝓝 (μ.real U)) := by
  classical
  have := (ergodic_of hT h).ae_tendsto_card_filter_iterate_mem_div_of_isProbabilityMeasure
    hU.nullMeasurableSet
  simpa only [visits, Finset.filter_congr_decidable] using this

/-! ### Without grain -/

/-- "After `n` steps the points that are exactly where they began are finitely many,
`F(2n+1)+F(2n-1)-2` of them", for every `n ≥ 1`. -/
theorem points_back {n : ℕ} (hn : 1 ≤ n) : {p | rule^[n] p = p}.Finite ∧
    {p | rule^[n] p = p}.ncard = Nat.fib (2 * n + 1) + Nat.fib (2 * n - 1) - 2 := by
  have c := count hd hyp hn
  have im : {p | rule^[n] p = p} = two '' {x | (tor M)^[n] x = x} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro h
      refine ⟨two.symm p, two.injective ?_, by simp⟩
      rw [two_iter]; simpa using h
    · rintro ⟨x, hx, rfl⟩
      rw [← two_iter, hx]
  have d : (M ^ n - 1).det.natAbs = Nat.fib (2 * n + 1) + Nat.fib (2 * n - 1) - 2 := by
    obtain ⟨t, d⟩ := power_facts hn
    have : (M ^ n - 1).det = 2 - ((M ^ n) 0 0 + (M ^ n) 1 1) := by
      rw [Matrix.det_fin_two]; simp; linear_combination d
    rw [this]
    rw [power_fib hn] at t ⊢
    simp at t ⊢
    omega
  rw [d, ← two.injective.encard_image, ← im] at c
  exact ⟨Set.finite_of_encard_eq_coe c, by rw [Set.ncard, c]; rfl⟩

/-- "For `n = 1` there is only the corner." -/
theorem only_the_corner : {p | rule p = p} = {0} := by
  ext ⟨x, y⟩
  simp only [rule, Set.mem_ofPred_eq, Prod.mk.injEq, Set.mem_singleton_iff, Prod.mk_eq_zero]
  constructor
  · rintro ⟨h1, h2⟩
    have hx : x = 0 := by simpa using h2
    subst hx
    exact ⟨rfl, by simpa using h1⟩
  · rintro ⟨rfl, rfl⟩; simp

/-- "On a square without grain there is no such day": no step brings all points back. -/
theorem no_such_day {n : ℕ} (hn : 1 ≤ n) : rule^[n] ≠ id := by
  intro h
  have f := (points_back hn).1
  simp only [h, id, Set.ofPred_true] at f
  have : Infinite Square := by
    have : Infinite UnitAddCircle := by
      refine Set.infinite_univ_iff.mp ?_
      have := (AddCircle.equivIco (1:ℝ) 0).symm.injective
      have i : Infinite (Set.Ico (0:ℝ) (0+1)) := (Set.Ico_infinite (by norm_num)).to_subtype
      exact Set.infinite_univ_iff.mpr (Infinite.of_injective _ this)
    infer_instance
  exact Set.infinite_univ f

/-- "And yet almost every point comes back, as near to its start as you like, again and again. This is
Poincaré's theorem of 1890, and one need not know the rule. It is enough that no area changes, and
that the whole area is finite." Here `X` is any space whose neighbourhoods have a countable basis. -/
theorem poincare {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {T : X → X}
    (hT : MeasurePreserving T μ μ) :
    ∀ᵐ x ∂μ, ∀ W ∈ 𝓝 x, ∃ᶠ n in atTop, T^[n] x ∈ W :=
  hT.conservative.ae_frequently_mem_of_mem_nhds

/-- Poincaré's theorem for the rule of the text. -/
theorem poincare_square : ∀ᵐ p : Square, ∀ W ∈ 𝓝 p, ∃ᶠ n in atTop, rule^[n] p ∈ W :=
  poincare keeps_area

/-- The step in the proof: the part `E` of a region `U` that never comes back to `U` has the area `0`,
for every map of a finite space that keeps areas. -/
theorem never_back_null {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {T : X → X}
    (hT : MeasurePreserving T μ μ) {U : Set X} (hU : MeasurableSet U) :
    μ {x ∈ U | ∀ n, 1 ≤ n → T^[n] x ∉ U} = 0 := by
  exact hT.conservative.measure_mem_forall_ge_image_notMem_eq_zero hU.nullMeasurableSet 1

/-- "And after long enough never again as a drop": if the drop is neither nothing nor everything, then
from some step on a part of the ink, of positive area, lies outside the place of the drop. -/
theorem never_again_a_drop {U : Set Square} (hU : MeasurableSet U) (h0 : 0 < area U)
    (h1 : area U < 1) : ∀ᶠ k in atTop, area (rule^[k] '' U ∩ U) < area U :=
  (mixing_product hU hU).eventually (gt_mem_nhds (by nlinarith))

/-! ### How long must one wait? -/

/-- The number of steps until `x` is in `U` again: the first `n ≥ 1` with `T^n x` in `U`. (If there is
none this is `0`; `kac` says that this almost never happens.) -/
def wait {X : Type*} (T : X → X) (U : Set X) (x : X) : ℕ := sInf {n | 1 ≤ n ∧ T^[n] x ∈ U}

lemma ergodic_of_shares {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ)
    (h : ∀ U, MeasurableSet U →
      ∀ᵐ x ∂μ, Tendsto (fun n => (visits T U x n : ℝ) / n) atTop (𝓝 (μ.real U))) : Ergodic T μ := by
  refine ergodic_of hT fun s hs hinv => ?_
  by_cases h0 : μ s = 0
  · exact Or.inl (by simp [measureReal_def, h0])
  right
  obtain ⟨x, hx, hs⟩ := ((frequently_ae_mem_iff.mpr h0).and_eventually (h s hs)).exists
  have st (k : ℕ) : T^[k] x ∈ s := by
    induction k with
    | zero => exact hx
    | succ k ih => rw [iterate_succ_apply']; exact (by rwa [hinv] : T^[k] x ∈ T ⁻¹' s)
  refine tendsto_nhds_unique hs (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := by positivity
  simp [visits, st, this]

/-- "If almost every point visits every region in its share, then the points of `U` need on average
`1/(area of U)` steps to return." This is Kac's theorem, for every map that keeps areas in a space of
the area `1`. Almost every point of `U` does return, so the average is an average of numbers. -/
theorem kac {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ)
    (h : ∀ U, MeasurableSet U →
      ∀ᵐ x ∂μ, Tendsto (fun n => (visits T U x n : ℝ) / n) atTop (𝓝 (μ.real U)))
    {U : Set X} (hU : MeasurableSet U) (h0 : 0 < μ.real U) :
    (∀ᵐ x ∂μ, x ∈ U → ∃ n, 1 ≤ n ∧ T^[n] x ∈ U) ∧ IntegrableOn (fun x => (wait T U x : ℝ)) U μ ∧
      ⨍ x in U, (wait T U x : ℝ) ∂μ = 1 / μ.real U := by
  have e := ergodic_of_shares hT h
  obtain ⟨f, i, k⟩ := TauCeti.kac_return_time_integral e hU
    (by simpa [measureReal_def, ENNReal.toReal_pos_iff] using h0)
  have w : ∀ x, wait T U x = (TauCeti.positiveReturnTime T U x).toNat := by
    intro x
    by_cases hx : ∃ n, 0 < n ∧ T^[n] x ∈ U
    · have m : wait T U x ∈ {n | 1 ≤ n ∧ T^[n] x ∈ U} := Nat.sInf_mem hx
      have := (TauCeti.positiveReturnTime_eq_coe_iff (T := T) (A := U) (x := x) m.1).mpr
        ⟨m.2, fun i hi hl hU => Nat.notMem_of_lt_sInf hl ⟨hi, hU⟩⟩
      rw [this]; rfl
    · rw [TauCeti.positiveReturnTime_eq_top_iff.mpr (by simpa using hx)]
      have : {n | 1 ≤ n ∧ T^[n] x ∈ U} = ∅ := by
        exact Set.eq_empty_of_forall_notMem fun n hn => hx ⟨n, hn⟩
      simp [wait, this]
  simp_rw [w]
  refine ⟨?_, i, ?_⟩
  · filter_upwards [(ae_restrict_iff' hU).mp f] with x hx hxU
    exact TauCeti.positiveReturnTime_ne_top_iff.mp (hx hxU)
  · rw [setAverage_eq, k]; simp

/-- "As here": Kac's theorem for the rule of the text. -/
theorem kac_square {U : Set Square} (hU : MeasurableSet U) (h0 : 0 < area U) :
    (∀ᵐ p, p ∈ U → ∃ n, 1 ≤ n ∧ rule^[n] p ∈ U) ∧ IntegrableOn (fun p => (wait rule U p : ℝ)) U ∧
      ⨍ p in U, (wait rule U p : ℝ) = 1 / area U :=
  kac keeps_area (fun _ hU => share_of_time hU) hU h0

/-- The disc with the centre `(a,b)` and the radius `r`, on the glued square. -/
def disc (a b r : ℝ) : Set Square :=
  (fun z : ℝ × ℝ => ((z.1 : UnitAddCircle), (z.2 : UnitAddCircle))) ''
    {z | (z.1 - a) ^ 2 + (z.2 - b) ^ 2 < r ^ 2}

lemma disc_open (a b r : ℝ) : IsOpen (disc a b r) := by
  have o : IsOpenMap (fun z : ℝ × ℝ => ((z.1 : UnitAddCircle), (z.2 : UnitAddCircle))) :=
    IsOpenMap.prodMap QuotientAddGroup.isOpenMap_coe QuotientAddGroup.isOpenMap_coe
  exact o _ (isOpen_lt (by fun_prop) (by fun_prop))

/-- A disc of radius `r ≤ 1/2` has the area `πr²` also on the glued square. -/
theorem area_disc (a b : ℝ) {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 1 / 2) :
    area (disc a b r) = Real.pi * r ^ 2 := by
  let Q : Set (ℝ × ℝ) := Set.Ioc (a - 1 / 2) (a - 1 / 2 + 1) ×ˢ Set.Ioc (b - 1 / 2) (b - 1 / 2 + 1)
  let D : Set (ℝ × ℝ) := {z | (z.1 - a) ^ 2 + (z.2 - b) ^ 2 < r ^ 2}
  let c : ℝ × ℝ → Square := fun z => ((z.1 : UnitAddCircle), (z.2 : UnitAddCircle))
  have mp : MeasurePreserving c (volume.restrict Q) volume := by
    have := (AddCircle.measurePreserving_mk 1 (a - 1 / 2)).prod
      (AddCircle.measurePreserving_mk 1 (b - 1 / 2))
    rwa [Measure.prod_restrict] at this
  have DQ : D ⊆ Q := by
    rintro ⟨x, y⟩ hz
    have hz : (x - a) ^ 2 + (y - b) ^ 2 < r ^ 2 := hz
    have h1 := abs_lt_of_sq_lt_sq (show (x - a) ^ 2 < r ^ 2 by nlinarith [sq_nonneg (y - b)]) hr
    have h2 := abs_lt_of_sq_lt_sq (show (y - b) ^ 2 < r ^ 2 by nlinarith [sq_nonneg (x - a)]) hr
    rw [abs_lt] at h1 h2
    exact ⟨⟨by simp only; linarith, by simp only; linarith⟩,
      ⟨by simp only; linarith, by simp only; linarith⟩⟩
  have inj : Set.InjOn c Q := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩ ⟨x', y'⟩ ⟨hx', hy'⟩ e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.mp e
    exact Prod.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ioc hx hx').mp e1)
      ((AddCircle.coe_eq_coe_iff_of_mem_Ioc hy hy').mp e2)
  have mD : MeasurableSet D := (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
  have e1 : area (disc a b r) = volume.real D := by
    unfold area
    rw [← mp.measureReal_preimage (disc_open a b r).measurableSet.nullMeasurableSet,
      measureReal_restrict_apply (mp.measurable (disc_open a b r).measurableSet)]
    congr 1
    ext z
    constructor
    · rintro ⟨⟨w, hw, e⟩, hz⟩
      rwa [← inj (DQ hw) hz e]
    · exact fun hz => ⟨⟨z, hz, rfl⟩, DQ hz⟩
  have e2 : Complex.measurableEquivRealProd ⁻¹' D = Metric.ball (⟨a, b⟩ : ℂ) r := by
    ext z
    rw [Metric.mem_ball, Complex.dist_eq, ← sq_lt_sq₀ (norm_nonneg _) hr, Complex.sq_norm,
      Complex.normSq_apply]
    change (z.re - a) ^ 2 + (z.im - b) ^ 2 < r ^ 2 ↔ _
    simp only [Complex.sub_re, Complex.sub_im, sq]
  rw [e1, ← Complex.volume_preserving_equiv_real_prod.measureReal_preimage mD.nullMeasurableSet, e2,
    measureReal_def, Complex.volume_ball]
  simp [hr, mul_comm]

/-- "For the circle in the picture that is about `88`." The circle has the radius `0.06`, and wherever
its centre is, the points in it need on average between 88 and 89 steps to return. -/
theorem circle_in_the_picture (a b : ℝ) :
    88 < ⨍ p in disc a b 0.06, (wait rule (disc a b 0.06) p : ℝ) ∧
      ⨍ p in disc a b 0.06, (wait rule (disc a b 0.06) p : ℝ) < 89 := by
  have e := area_disc a b (r := 0.06) (by norm_num) (by norm_num)
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have h0 : 0 < area (disc a b 0.06) := by rw [e]; positivity
  rw [(kac_square (disc_open a b _).measurableSet h0).2.2, e]
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

end
end Arche.Developments.Treatises.ComingBack
