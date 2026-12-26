import Mathlib
import Arche.Lessons.MeasureTheory.Generator
import Arche.Lessons.Ergodic.Mixing
import Arche.Lessons.Next.N14Ergodic.TwoCopiesOperator

/-!
Step 5 of `ana.orbit-means.two-copies.proof` and the whole statement. Steps 1 and 2 are in
`TwoCopiesForward`, steps 3 and 4 in `TwoCopiesOperator`.
-/

open MeasureTheory Filter Set Function
open scoped ENNReal Topology
noncomputable section
namespace Arche.Lessons.Next.N14Ergodic.TwoCopies
open Arche.Lessons.Ergodic.Ergodic Arche.Lessons.HilbertSpaces.KernelOperator
open TwoCopiesForward TwoCopiesOperator

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}

/-- Step 5: for `g = 1_B` the function `Kg` is the measure of the part of `B` over `x`, and by
step 4 it is constant. -/
lemma sectionConst (ht : MeasurePreserving T μ μ) (h : Turn T μ) {E : Set (X × X)}
    (hE : MeasurableSet E) (inv : Prod.map T T ⁻¹' E = E) {B : Set X} (hb : MeasurableSet B) :
    ∃ C : ℝ≥0∞, ∀ᵐ x ∂μ, μ (Prod.mk x ⁻¹' E ∩ B) = C := by
  let g : Lp ℂ 2 μ := indicatorConstLp 2 hb (measure_ne_top μ B) 1
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (step4 ht h hE inv g)
  refine ⟨ENNReal.ofReal c.re, ?_⟩
  filter_upwards [op_apply (ker_memLp hE) g, Lp.coeFn_smul c (one μ), one_apply (μ := μ)]
    with x h1 h2 h3
  have v : value μ (ker E) g x = (μ.real (Prod.mk x ⁻¹' E ∩ B) : ℂ) := by
    have m : MeasurableSet (Prod.mk x ⁻¹' E ∩ B) := (measurable_prodMk_left hE).inter hb
    rw [← mul_one ((μ.real _ : ℝ) : ℂ), ← integral_piece m]
    refine integral_congr_ae ?_
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hb) (hμs := measure_ne_top μ B)
      (c := (1 : ℂ))] with y hy
    rw [hy]
    by_cases k : (x, y) ∈ E <;> by_cases l : y ∈ B <;> simp [TwoCopiesOperator.ker, k, l]
  have e : (μ.real (Prod.mk x ⁻¹' E ∩ B) : ℂ) = c := by
    rw [← v, ← h1, ← hc, h2, Pi.smul_apply, h3, smul_eq_mul, mul_one]
  rw [← e, Complex.ofReal_re, ofReal_measureReal]

/-- The integral of `F` over `A × B`, first over `y` and then over `x`. -/
lemma overRectangle {E : Set (X × X)} (hE : MeasurableSet E) {A B : Set X}
    (ha : MeasurableSet A) (hb : MeasurableSet B) :
    (μ.prod μ) (A ×ˢ B ∩ E) = ∫⁻ x in A, μ (Prod.mk x ⁻¹' E ∩ B) ∂μ := by
  rw [Measure.prod_apply ((ha.prod hb).inter hE), ← lintegral_indicator ha]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx]
    congr 1
    ext y
    simp [hx, and_comm]
  · rw [indicator_of_notMem hx, show Prod.mk x ⁻¹' (A ×ˢ B ∩ E) = ∅ by ext y; simp [hx],
      measure_empty]

/-- The integral of `F` over `X × B`, first over `x` and then over `y`. -/
lemma overStrip {E : Set (X × X)} (hE : MeasurableSet E) {B : Set X} (hb : MeasurableSet B) :
    (μ.prod μ) (univ ×ˢ B ∩ E) = ∫⁻ y in B, μ ((fun x => (x, y)) ⁻¹' E) ∂μ := by
  rw [Measure.prod_apply_symm ((MeasurableSet.univ.prod hb).inter hE), ← lintegral_indicator hb]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ B
  · rw [indicator_of_mem hy]
    congr 1
    ext x
    simp [hy]
  · rw [indicator_of_notMem hy,
      show (fun x => (x, y)) ⁻¹' (univ ×ˢ B ∩ E) = ∅ by ext x; simp [hy], measure_empty]

/-- Step 5: (c) implies (a). -/
theorem step5 (ht : MeasurePreserving T μ μ) (h : Turn T μ) :
    Sets (Prod.map T T) (μ.prod μ) := by
  intro E hE inv
  let H (y : X) : ℝ≥0∞ := μ ((fun x => (x, y)) ⁻¹' E)
  have mH : Measurable H := measurable_measure_prodMk_right hE
  have H1 (y : X) : H y ≤ 1 := prob_le_one
  -- The integrals of `F` and of `h` over a rectangle are equal.
  have rect (A B : Set X) (ha : MeasurableSet A) (hb : MeasurableSet B) :
      (μ.prod μ) (A ×ˢ B ∩ E) = ∫⁻ p in A ×ˢ B, H p.2 ∂μ.prod μ := by
    obtain ⟨C, hC⟩ := sectionConst ht h hE inv hb
    have total : C = ∫⁻ y in B, H y ∂μ := by
      rw [← overStrip hE hb, overRectangle hE .univ hb, Measure.restrict_univ,
        lintegral_congr_ae hC, lintegral_const, measure_univ, mul_one]
    rw [overRectangle hE ha hb, lintegral_congr_ae (ae_restrict_of_ae hC), lintegral_const,
      Measure.restrict_apply_univ, total, ← Measure.prod_restrict]
    have := lintegral_prod_mul (μ := μ.restrict A) (ν := μ.restrict B) (f := fun _ => 1)
      (g := H) aemeasurable_const mH.aemeasurable
    simp only [one_mul, lintegral_const, Measure.restrict_apply_univ] at this
    rw [this, mul_comm]
  -- So the two functions are equal for almost all pairs, by `ana.measure.generator`.
  have finH : ∫⁻ p, H p.2 ∂μ.prod μ ≠ ∞ := by
    refine ((lintegral_mono fun p : X × X => H1 p.2).trans_lt ?_).ne
    simp
  have fin2 : IsFiniteMeasure ((μ.prod μ).withDensity fun p => H p.2) :=
    isFiniteMeasure_withDensity finH
  have eq : (μ.prod μ).restrict E = (μ.prod μ).withDensity fun p => H p.2 := by
    refine (Arche.Lessons.MeasureTheory.Generator.both
      (E := image2 (· ×ˢ ·) {s : Set X | MeasurableSet s} {t : Set X | MeasurableSet t})
      ⟨univ, .univ, univ, .univ, univ_prod_univ⟩ ?_).2 generateFrom_prod.symm _ _
      inferInstance fin2 ?_
    · rintro _ ⟨A, ha, B, hb, rfl⟩ _ ⟨A', ha', B', hb', rfl⟩
      exact ⟨A ∩ A', ha.inter ha', B ∩ B', hb.inter hb', prod_inter_prod.symm⟩
    · rintro _ ⟨A, ha, B, hb, rfl⟩
      have m : MeasurableSet (A ×ˢ B) := MeasurableSet.prod ha hb
      beta_reduce
      rw [Measure.restrict_apply m, withDensity_apply _ m, rect A B ha hb]
  rw [← withDensity_indicator_one hE] at eq
  have same : E.indicator 1 =ᵐ[μ.prod μ] fun p => H p.2 := by
    refine (withDensity_eq_iff (measurable_one.indicator hE).aemeasurable
      (mH.comp measurable_snd).aemeasurable ?_).mp eq
    rw [lintegral_indicator_one hE]
    exact measure_ne_top _ _
  -- `h ∘ T = h`, so `h` is constant.
  have invH (y : X) : H (T y) = H y := by
    have m : MeasurableSet ((fun x => (x, T y)) ⁻¹' E) := measurable_prodMk_right hE
    change μ ((fun x => (x, T y)) ⁻¹' E) = _
    rw [← ht.measure_preimage m.nullMeasurableSet]
    change μ ((fun x => (x, y)) ⁻¹' (Prod.map T T ⁻¹' E)) = _
    rw [inv]
  have mc : Measurable fun y => ((H y).toReal : ℂ) :=
    Complex.measurable_ofReal.comp mH.ennreal_toReal
  obtain ⟨c, hc⟩ := h (fun y => ((H y).toReal : ℂ)) 1 mc
    (MemLp.of_bound mc.aestronglyMeasurable 1 (ae_of_all _ fun y => by
      rw [Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using H1 y)))
    (by simp) (ae_of_all _ fun y => by rw [invH, one_mul])
  have hC : ∀ᵐ y ∂μ, H y = ENNReal.ofReal c.re := by
    filter_upwards [hc] with y hy
    rw [← hy, Complex.ofReal_re, ENNReal.ofReal_toReal ((H1 y).trans_lt ENNReal.one_lt_top).ne]
  -- So `F` is constant almost everywhere.
  have flat : ∀ᵐ p ∂μ.prod μ, E.indicator (1 : X × X → ℝ≥0∞) p = ENNReal.ofReal c.re := by
    filter_upwards [same, Measure.quasiMeasurePreserving_snd.ae hC] with p h1 h2
    rw [h1, h2]
  have val : (μ.prod μ) E = ENNReal.ofReal c.re := by
    rw [← lintegral_indicator_one hE, lintegral_congr_ae flat, lintegral_const, measure_univ,
      mul_one]
  obtain ⟨p, hp⟩ := flat.exists
  rw [val, ← hp]
  by_cases k : p ∈ E <;> simp [k]

/-- **`ana.orbit-means.two-copies.proof`**. Let `T` preserve `μ` with `μ(X) = 1`. The map `T × T` is
ergodic for the product measure (a) if and only if the overlaps `μ(T⁻ⁱ(A) ∩ B)` differ from
`μ(A) μ(B)` by little on average (b), and if and only if every measurable `f : X → ℂ` with
`∫ |f|² < ∞` and `f ∘ T = l f` almost everywhere, `|l| = 1`, is constant almost everywhere (c). -/
theorem two_copies (ht : MeasurePreserving T μ μ) :
    List.TFAE [Sets (Prod.map T T) (μ.prod μ), Weak T μ, Turn T μ] := by
  tfae_have 1 → 2 := step1 ht
  tfae_have 2 → 3 := step2 ht
  tfae_have 3 → 1 := step5 ht
  tfae_finish

omit [IsProbabilityMeasure μ] in
/-- The first remark of the proof: a mixing map has the property (b). -/
theorem mixing_weak (h : Arche.Lessons.Ergodic.Mixing.Mix T μ) : Weak T μ := by
  intro A B ha hb
  have t := ((h A B ha hb).sub_const (μ.real A * μ.real B)).abs
  rw [sub_self, abs_zero] at t
  refine t.cesaro.congr fun n => ?_
  rw [div_eq_inv_mul]

end Arche.Lessons.Next.N14Ergodic.TwoCopies
