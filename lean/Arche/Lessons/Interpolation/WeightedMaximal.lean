import Arche.Lessons.Interpolation.SharedB

open MeasureTheory Measure Filter Set Metric
open scoped ENNReal
noncomputable section
namespace Arche.Lessons.Interpolation.WeightedMaximal
open SharedB

variable {n : ℕ} {f w : Space n → ℝ≥0∞}

/-- The volume of a ball around `y` with four times the radius. -/
lemma four (x y : Space n) (r : ℝ) :
    volume (ball y (4 * r)) = 4 ^ n * volume (ball x r) := by
  rw [addHaar_ball_mul_of_pos volume y four_pos, addHaar_ball_center volume x,
    finrank_euclideanSpace_fin, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]

/-- Step 1, one ball: the weight of the tripled ball is compared with the maximal function of the
weight at the points of the ball. -/
lemma one_ball {t : ℝ≥0∞} {x : Space n} {r : ℝ} (hr : 0 < r)
    (h : t * volume (ball x r) < ∫⁻ y in ball x r, f y) :
    t * ∫⁻ z in ball x (3 * r), w z ≤ 4 ^ n * ∫⁻ y in ball x r, f y * maxi w y := by
  have point (y : Space n) (hy : y ∈ ball x r) :
      ∫⁻ z in ball x (3 * r), w z ≤ 4 ^ n * volume (ball x r) * maxi w y := by
    rw [← four x y r]
    refine (lintegral_mono_set ?_).trans (ball_le w y (by positivity))
    refine ball_subset_ball' ?_
    have : dist x y < r := by rw [dist_comm]; exact hy
    linarith
  have mult : (∫⁻ y in ball x r, f y) * ∫⁻ z in ball x (3 * r), w z ≤
      4 ^ n * volume (ball x r) * ∫⁻ y in ball x r, f y * maxi w y := by
    refine (lintegral_mul_const_le _ _).trans ?_
    rw [← lintegral_const_mul' _ _
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) (ball_top x r))]
    refine setLIntegral_mono' measurableSet_ball fun y hy => ?_
    rw [mul_left_comm]
    exact mul_le_mul_right (point y hy) _
  have := (mul_le_mul_left h.le (∫⁻ z in ball x (3 * r), w z)).trans mult
  rw [← ENNReal.mul_le_mul_iff_right (ball_pos x hr) (ball_top x r)]
  calc _ = t * volume (ball x r) * ∫⁻ z in ball x (3 * r), w z := by ring
    _ ≤ _ := this
    _ = _ := by ring

/-- Step 1, compact sets: disjoint balls whose triples cover. -/
lemma compact {t : ℝ≥0∞} {E : Set (Space n)} (hE : IsCompact E)
    (hs : E ⊆ {x | t < maxi f x}) :
    t * volume.withDensity w E ≤ 4 ^ n * ∫⁻ x, f x * maxi w x := by
  have pick (x : E) := lt_maxi.mp (hs x.property)
  choose r hr hm using pick
  obtain ⟨s, hs⟩ := hE.elim_finite_subcover (fun x : E => ball x.val (r x))
    (fun _ => isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr _)⟩)
  obtain ⟨u, _, hd, hu⟩ := LebesgueMeasure.Vitali.triples (fun x : E => x.val) r s
  calc t * volume.withDensity w E
      ≤ t * ∑ i ∈ u, volume.withDensity w (ball i.val (3 * r i)) := by
        gcongr
        exact (measure_mono (hs.trans hu)).trans (measure_biUnion_finset_le _ _)
    _ = ∑ i ∈ u, t * ∫⁻ z in ball i.val (3 * r i), w z := by
      rw [Finset.mul_sum]
      simp only [withDensity_apply _ measurableSet_ball]
    _ ≤ ∑ i ∈ u, 4 ^ n * ∫⁻ y in ball i.val (r i), f y * maxi w y :=
      Finset.sum_le_sum fun i _ => one_ball (hr i) (hm i)
    _ = 4 ^ n * ∫⁻ y in ⋃ i ∈ u, ball i.val (r i), f y * maxi w y := by
      rw [← Finset.mul_sum, lintegral_biUnion_finset hd fun _ _ => measurableSet_ball]
    _ ≤ _ := mul_le_mul_right (setLIntegral_le_lintegral _ _) _

/-- Step 1. Part (a) for functions with values in `[0,∞]`; the open level set is exhausted by
compact sets. -/
lemma weak {t : ℝ≥0∞} (h0 : t ≠ 0) (ht : t ≠ ∞) :
    ∫⁻ x in {x | t < maxi f x}, w x ≤ 4 ^ n / t * ∫⁻ x, f x * maxi w x := by
  let U := {x | t < maxi f x}
  have ho : IsOpen U := level_open f t
  have := ho.locallyCompactSpace
  let C := fun k => Subtype.val '' compactCovering U k
  have mono : Monotone C := fun _ _ h => image_mono (compactCovering_subset U h)
  have cover : (⋃ k, C k) = U := by
    simp [C, ← image_iUnion, iUnion_compactCovering]
  rw [← withDensity_apply _ ho.measurableSet]
  change volume.withDensity w U ≤ _
  rw [← cover, mono.measure_iUnion]
  refine iSup_le fun k => ?_
  have := compact (w := w) ((isCompact_compactCovering U k).image continuous_subtypeVal)
    (by rintro _ ⟨x, _, rfl⟩; exact x.property : C k ⊆ U)
  rw [ENNReal.div_eq_inv_mul, mul_assoc, mul_comm, ← div_eq_mul_inv]
  exact (ENNReal.le_div_iff_mul_le (.inl h0) (.inl ht)).mpr (by rwa [mul_comm])

/-- The constant of part (b). -/
def const (n : ℕ) (r : ℝ) : ℝ := 4 ^ n * 2 ^ r * r / (r - 1)

/-- Step 2. Part (b) for a bounded weight, by the theorem of Marcinkiewicz for the measures with
the densities `Mw` and `w`. -/
lemma bounded {r : ℝ} (hr : 1 < r) (hf : Measurable f) (hw : Measurable w) {k : NNReal}
    (hk : ∀ x, w x ≤ k) :
    ∫⁻ x, maxi f x ^ r * w x ≤ .ofReal (const n r) * ∫⁻ x, f x ^ r * maxi w x := by
  by_cases hz : w =ᵐ[volume] 0
  · refine le_of_eq_of_le ?_ zero_le
    rw [lintegral_congr_ae (hz.mono fun x hx => by
      simp only [hx, Pi.zero_apply, mul_zero] :
      (fun x => maxi f x ^ r * w x) =ᵐ[volume] fun _ => 0), lintegral_zero]
  have wt : ∀ x, w x ≠ ∞ := fun x => ((hk x).trans_lt ENNReal.coe_lt_top).ne
  have Mt : ∀ x, maxi w x ≠ ∞ := fun x =>
    ((maxi_bound (.of_forall hk) x).trans_lt ENNReal.coe_lt_top).ne
  have mM := maxi_measurable w
  have : SigmaFinite (volume.withDensity w) := SigmaFinite.withDensity_of_ne_top (.of_forall wt)
  have : SigmaFinite (volume.withDensity (maxi w)) :=
    SigmaFinite.withDensity_of_ne_top (.of_forall Mt)
  have key := marcinkiewicz (μ := volume.withDensity (maxi w)) (ν := volume.withDensity w)
    maxi (A := 4 ^ n) (by positivity) (fun g _ => maxi_measurable g)
    (fun _ _ hg _ => .of_forall fun x => maxi_add hg x)
    (fun g hg t ht => by
      rw [withDensity_apply _ (level_open g _).measurableSet,
        lintegral_withDensity_eq_lintegral_mul _ mM hg]
      refine (weak (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top).trans_eq ?_
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, div_eq_mul_inv, div_eq_mul_inv,
        mul_assoc, mul_comm (_⁻¹)]
      simp only [Pi.mul_apply, mul_comm])
    (fun g _ c hc => by
      rw [ae_withDensity_iff mM] at hc
      exact .of_forall fun x => maxi_bound
        (hc.mono fun y hy => hy (maxi_pos hw hz y).ne') x)
    hr hf
  rw [lintegral_withDensity_eq_lintegral_mul _ hw ((maxi_measurable f).pow_const r),
    lintegral_withDensity_eq_lintegral_mul _ mM (hf.pow_const r)] at key
  simpa only [Pi.mul_apply, mul_comm (w _), mul_comm (maxi w _), const] using key

/-- Step 3. Part (b) for every weight, by the cut weights `min w k`. -/
lemma strong {r : ℝ} (hr : 1 < r) (hf : Measurable f) (hw : Measurable w) :
    ∫⁻ x, maxi f x ^ r * w x ≤ .ofReal (const n r) * ∫⁻ x, f x ^ r * maxi w x := by
  let v := fun (k : ℕ) x => min (w x) k
  have sup (x : Space n) : maxi f x ^ r * w x = ⨆ k : ℕ, maxi f x ^ r * v k x := by
    rw [← ENNReal.mul_iSup]
    congr 1
    simp only [v]
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  have mv (k : ℕ) : Measurable fun x => maxi f x ^ r * v k x :=
    ((maxi_measurable f).pow_const r).mul (hw.min measurable_const)
  simp only [sup]
  rw [lintegral_iSup mv
    (fun a b h x => by
      simp only [v]
      gcongr)]
  refine iSup_le fun k => ?_
  refine (bounded hr hf (hw.min measurable_const) (k := k) fun x => by simp).trans ?_
  gcongr with x
  exact maxi_mono (fun y => min_le_left _ _) x

/-- ana.interpolation.weighted-maximal.proof. The two inequalities of Fefferman and Stein for the
maximal function with an arbitrary measurable weight. -/
theorem certificate (n : ℕ) {w : Space n → NNReal} (hw : Measurable w) {f : Space n → ℂ}
    (hf : Measurable f) :
    (∀ t : ℝ, 0 < t → ∫⁻ x in {x | .ofReal t < maxi (fun y => ‖f y‖ₑ) x}, w x ≤
      4 ^ n / .ofReal t * ∫⁻ x, ‖f x‖ₑ * maxi (fun y => w y) x) ∧
    (∀ r : ℝ, 1 < r → ∫⁻ x, maxi (fun y => ‖f y‖ₑ) x ^ r * w x ≤
      .ofReal (4 ^ n * 2 ^ r * r / (r - 1)) * ∫⁻ x, ‖f x‖ₑ ^ r * maxi (fun y => w y) x) ∧
    ∀ x : Space n, maxi (fun _ => 1) x = 1 :=
  ⟨fun _ ht => weak (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top,
    fun _ hr => strong hr hf.eNorm hw.coe_nnreal_ennreal, maxi_one⟩

end Arche.Lessons.Interpolation.WeightedMaximal
