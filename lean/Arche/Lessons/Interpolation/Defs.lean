import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic

/-!
# Lorentz sizes

Shared definitions for the family `ana-interpolation`; they are those of
`ana.interpolation.weak-spaces` and `ana.interpolation.weak-inclusions`. All sizes have values
in `[0, ∞]`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
namespace Arche.Lessons.Interpolation.Defs

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]

/-- The distribution function `d_f(t) = μ {x : |f x| > t}`. -/
def distribution (f : X → E) (μ : Measure X) (t : ℝ) : ℝ≥0∞ := μ {x | t < ‖f x‖}

/-- `‖f‖_{p,1}`, the integral over `t > 0` of `d_f(t)^(1/p)`. -/
def lorentzSize (p : ℝ) (f : X → E) (μ : Measure X) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), distribution f μ t ^ (1 / p)

/-- `[f]_{p,∞}`, the supremum over `t > 0` of `t d_f(t)^(1/p)`. -/
def weakSize (p : ℝ) (f : X → E) (μ : Measure X) : ℝ≥0∞ :=
  ⨆ (t : ℝ) (_ : 0 < t), ENNReal.ofReal t * distribution f μ t ^ (1 / p)

/-- `|||f|||_{p,∞}`, the supremum of `μ(E)^(-1/p') ∫_E |f|` over the measurable `E` with
`0 < μ(E) < ∞`. Here `1/p' = 1 - 1/p`. -/
def testSize (p : ℝ) (f : X → E) (μ : Measure X) : ℝ≥0∞ :=
  ⨆ (A : Set X) (_ : MeasurableSet A) (_ : 0 < μ A) (_ : μ A < ∞),
    μ A ^ (-(1 - 1 / p)) * ∫⁻ x in A, ‖f x‖ₑ ∂μ

variable {μ : Measure X} {f g : X → E} {p : ℝ}

lemma distribution_antitone : Antitone (distribution f μ) := fun _ _ h =>
  measure_mono fun _ hx => lt_of_le_of_lt h hx

lemma distribution_mono {F : Type*} [NormedAddCommGroup F] {g : X → F}
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) (t : ℝ) :
    distribution f μ t ≤ distribution g μ t :=
  measure_mono_ae (h.mono fun _ hx ht => lt_of_lt_of_le ht hx)

lemma lorentzSize_mono {F : Type*} [NormedAddCommGroup F] {g : X → F} (hp : 0 < p)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) : lorentzSize p f μ ≤ lorentzSize p g μ :=
  lintegral_mono fun t => ENNReal.rpow_le_rpow (distribution_mono h t) (by positivity)

lemma weakSize_mono {F : Type*} [NormedAddCommGroup F] {g : X → F} (hp : 0 < p)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) : weakSize p f μ ≤ weakSize p g μ :=
  iSup₂_mono fun t _ => mul_le_mul_right
    (ENNReal.rpow_le_rpow (distribution_mono h t) (by positivity)) _

lemma lorentzSize_congr (hp : 0 < p) (h : f =ᵐ[μ] g) : lorentzSize p f μ = lorentzSize p g μ :=
  le_antisymm (lorentzSize_mono hp (h.mono fun _ hx => by rw [hx]))
    (lorentzSize_mono hp (h.mono fun _ hx => by rw [hx]))

lemma weakSize_congr (hp : 0 < p) (h : f =ᵐ[μ] g) : weakSize p f μ = weakSize p g μ :=
  le_antisymm (weakSize_mono hp (h.mono fun _ hx => by rw [hx]))
    (weakSize_mono hp (h.mono fun _ hx => by rw [hx]))

lemma testSize_congr (h : f =ᵐ[μ] g) : testSize p f μ = testSize p g μ := by
  unfold testSize
  refine iSup_congr fun A => iSup_congr fun _ => iSup_congr fun _ => iSup_congr fun _ => ?_
  have : ∫⁻ x in A, ‖f x‖ₑ ∂μ = ∫⁻ x in A, ‖g x‖ₑ ∂μ :=
    lintegral_congr_ae ((ae_restrict_of_ae h).mono fun x hx => by simp only [hx])
  rw [this]

lemma le_weakSize {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t * distribution f μ t ^ (1 / p) ≤ weakSize p f μ :=
  le_iSup₂ (f := fun (t : ℝ) (_ : 0 < t) => ENNReal.ofReal t * distribution f μ t ^ (1 / p)) t ht

/-- The test on one set, with the power on the other side. -/
lemma setLIntegral_le_testSize {A : Set X} (hA : MeasurableSet A) (h : μ A < ∞) :
    ∫⁻ x in A, ‖f x‖ₑ ∂μ ≤ testSize p f μ * μ A ^ (1 - 1 / p) := by
  rcases eq_or_ne (μ A) 0 with h0 | h0
  · rw [setLIntegral_measure_zero _ _ h0]; exact zero_le
  have h1 : μ A ^ (-(1 - 1 / p)) * ∫⁻ x in A, ‖f x‖ₑ ∂μ ≤ testSize p f μ := by
    unfold testSize
    exact le_iSup_of_le A (le_iSup_of_le hA (le_iSup_of_le (pos_iff_ne_zero.mpr h0)
      (le_iSup_of_le h le_rfl)))
  calc ∫⁻ x in A, ‖f x‖ₑ ∂μ
      = μ A ^ (-(1 - 1 / p)) * (∫⁻ x in A, ‖f x‖ₑ ∂μ) * μ A ^ (1 - 1 / p) := by
        rw [mul_comm (μ A ^ _), mul_assoc, ← ENNReal.rpow_add _ _ h0 h.ne]; simp
    _ ≤ _ := by gcongr

/-- To bound the test size, bound all integrals over sets of finite measure. -/
lemma testSize_le {C : ℝ≥0∞} (h : ∀ A, MeasurableSet A → 0 < μ A → μ A < ∞ →
    ∫⁻ x in A, ‖f x‖ₑ ∂μ ≤ C * μ A ^ (1 - 1 / p)) : testSize p f μ ≤ C := by
  refine iSup_le fun A => iSup_le fun hA => iSup_le fun h0 => iSup_le fun h1 => ?_
  calc _ ≤ μ A ^ (-(1 - 1 / p)) * (C * μ A ^ (1 - 1 / p)) := by gcongr; exact h A hA h0 h1
    _ = C := by rw [mul_left_comm, ← ENNReal.rpow_add _ _ h0.ne' h1.ne]; simp

/-- The layer cake formula for a set: `∫_A |f| = ∫_0^∞ μ(A ∩ {|f| > t}) dt`. -/
lemma setLIntegral_layers (hf : AEStronglyMeasurable f μ) (A : Set X) :
    ∫⁻ x in A, ‖f x‖ₑ ∂μ = ∫⁻ t in Ioi (0 : ℝ), (μ.restrict A) {x | t < ‖f x‖} := by
  rw [← lintegral_eq_lintegral_meas_lt (μ.restrict A) (f := fun x => ‖f x‖)
    (ae_of_all _ fun x => norm_nonneg _) hf.restrict.norm.aemeasurable]
  simp only [ofReal_norm]

/-- `‖f‖_{1,1} = ∫ |f|`. -/
lemma lorentzSize_one (hf : AEStronglyMeasurable f μ) :
    lorentzSize 1 f μ = ∫⁻ x, ‖f x‖ₑ ∂μ := by
  have := setLIntegral_layers hf univ
  rw [Measure.restrict_univ] at this
  simp [this, lorentzSize, distribution]

/-- The layer cake formula for `∫ |f|^p`. -/
lemma lintegral_rpow_layers (hf : AEStronglyMeasurable f μ) (hp : 0 < p) :
    ∫⁻ x, ‖f x‖ₑ ^ p ∂μ =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) * distribution f μ t := by
  have h := lintegral_rpow_eq_lintegral_meas_lt_mul μ (f := fun x => ‖f x‖)
    (ae_of_all _ fun x => norm_nonneg _) hf.norm.aemeasurable hp
  have h' : ∀ x, ‖f x‖ₑ ^ p = ENNReal.ofReal (‖f x‖ ^ p) := fun x => by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  simp only [h', h]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun t => ?_
  rw [ENNReal.ofReal_mul hp.le, mul_assoc, mul_comm (μ _)]
  rfl

/-- `d_f(t)` is finite for `t > 0` if `‖f‖_{p,1} < ∞`. -/
lemma distribution_lt_top (hp : 0 < p) (h : lorentzSize p f μ ≠ ∞) {t : ℝ} (ht : 0 < t) :
    distribution f μ t < ∞ := by
  by_contra hc
  have hc : distribution f μ t = ∞ := not_lt_top_iff.mp hc
  apply h
  rw [eq_top_iff]
  calc (∞ : ℝ≥0∞) = ∫⁻ _ in Ioo (0 : ℝ) t, ∞ := by simp [ht]
    _ ≤ ∫⁻ s in Ioo (0 : ℝ) t, distribution f μ s ^ (1 / p) := by
        refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
        have : distribution f μ s = ∞ := top_le_iff.mp (hc ▸ distribution_antitone hs.2.le)
        rw [this, ENNReal.top_rpow_of_pos (by positivity)]
    _ ≤ _ := lintegral_mono_set Ioo_subset_Ioi_self

/-! ### Both spaces are vector spaces -/

lemma distribution_add (t : ℝ) :
    distribution (f + g) μ t ≤ distribution f μ (t / 2) + distribution g μ (t / 2) := by
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro x hx
  by_contra hc
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt, Pi.add_apply] at hc hx
  linarith [norm_add_le (f x) (g x), hc.1, hc.2]

lemma root_add (hp : 1 ≤ p) (t : ℝ) : distribution (f + g) μ t ^ (1 / p) ≤
    distribution f μ (t / 2) ^ (1 / p) + distribution g μ (t / 2) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  exact (ENNReal.rpow_le_rpow (distribution_add t) (by positivity)).trans
    (ENNReal.rpow_add_le_add_rpow _ _ (by positivity) (by rw [div_le_one hp0]; exact hp))

lemma measurable_root (p : ℝ) (f : X → E) (μ : Measure X) :
    Measurable fun t => distribution f μ t ^ (1 / p) :=
  distribution_antitone.measurable.pow_const _

/-- Substitution `t = c s` in the integral that defines `‖f‖_{p,1}`. -/
lemma lintegral_scale (F : ℝ → ℝ≥0∞) {c : ℝ} (hc : 0 < c) :
    ∫⁻ t in Ioi (0 : ℝ), F (t / c) = ENNReal.ofReal c * ∫⁻ t in Ioi (0 : ℝ), F t := by
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioi (0 : ℝ)) (f := fun s => c * s)
    (f' := fun _ => c) measurableSet_Ioi
    (fun x _ => by simpa using ((hasDerivAt_id x).const_mul c).hasDerivWithinAt)
    (fun a _ b _ hab => mul_left_cancel₀ hc.ne' hab) (fun t => F (t / c))
  have hi : (fun s => c * s) '' Ioi (0 : ℝ) = Ioi 0 := by
    ext y; constructor
    · rintro ⟨s, hs, rfl⟩; exact mul_pos hc hs
    · intro hy; exact ⟨y / c, div_pos hy hc, by field_simp⟩
  rw [hi] at h
  rw [h, abs_of_pos hc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun s => ?_
  rw [mul_div_cancel_left₀ _ hc.ne']

lemma lorentzSize_add (hp : 1 ≤ p) :
    lorentzSize p (f + g) μ ≤ 2 * lorentzSize p f μ + 2 * lorentzSize p g μ := by
  calc lorentzSize p (f + g) μ ≤ ∫⁻ t in Ioi (0 : ℝ),
        (distribution f μ (t / 2) ^ (1 / p) + distribution g μ (t / 2) ^ (1 / p)) :=
        lintegral_mono fun t => root_add hp t
    _ = _ := by
        have hm : Measurable fun t : ℝ => distribution f μ (t / 2) ^ (1 / p) :=
          (measurable_root p f μ).comp (measurable_id.div_const 2)
        rw [lintegral_add_left hm,
          lintegral_scale (fun t => distribution f μ t ^ (1 / p)) two_pos,
          lintegral_scale (fun t => distribution g μ t ^ (1 / p)) two_pos]
        simp [lorentzSize]

lemma weakSize_add (hp : 1 ≤ p) :
    weakSize p (f + g) μ ≤ 2 * weakSize p f μ + 2 * weakSize p g μ := by
  refine iSup₂_le fun t ht => ?_
  have h2 : ENNReal.ofReal t = 2 * ENNReal.ofReal (t / 2) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul two_pos.le]; congr 1; ring
  calc _ ≤ ENNReal.ofReal t *
        (distribution f μ (t / 2) ^ (1 / p) + distribution g μ (t / 2) ^ (1 / p)) := by
        gcongr; exact root_add hp t
    _ = 2 * (ENNReal.ofReal (t / 2) * distribution f μ (t / 2) ^ (1 / p)) +
        2 * (ENNReal.ofReal (t / 2) * distribution g μ (t / 2) ^ (1 / p)) := by rw [h2]; ring
    _ ≤ _ := by gcongr <;> exact le_weakSize (half_pos ht)

section Smul
variable {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]

lemma distribution_smul {c : 𝕜} (hc : c ≠ 0) (t : ℝ) :
    distribution (c • f) μ t = distribution f μ (t / ‖c‖) := by
  unfold distribution
  congr 1; ext x
  simp only [mem_ofPred_eq, Pi.smul_apply, norm_smul]
  rw [div_lt_iff₀' (norm_pos_iff.mpr hc)]

lemma distribution_zero {t : ℝ} (ht : 0 < t) : distribution (0 : X → E) μ t = 0 := by
  have : {x : X | t < ‖(0 : X → E) x‖} = ∅ := by
    ext x; simp [ht.le]
  rw [distribution, this, measure_empty]

lemma lorentzSize_zero (hp : 0 < p) : lorentzSize p (0 : X → E) μ = 0 := by
  unfold lorentzSize
  rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0) fun t ht => by
    simp only [distribution_zero (E := E) (μ := μ) ht]; exact ENNReal.zero_rpow_of_pos (by positivity)]
  simp

lemma weakSize_zero (hp : 0 < p) : weakSize p (0 : X → E) μ = 0 := by
  refine le_antisymm (iSup₂_le fun t ht => ?_) zero_le
  rw [distribution_zero ht, ENNReal.zero_rpow_of_pos (by positivity), mul_zero]

lemma lorentzSize_smul (hp : 0 < p) (c : 𝕜) :
    lorentzSize p (c • f) μ = ‖c‖ₑ * lorentzSize p f μ := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, lorentzSize_zero hp]; simp
  unfold lorentzSize
  simp only [distribution_smul hc]
  rw [lintegral_scale (fun t => distribution f μ t ^ (1 / p)) (norm_pos_iff.mpr hc), ofReal_norm]

lemma weakSize_smul_le (hp : 0 < p) (c : 𝕜) :
    weakSize p (c • f) μ ≤ ‖c‖ₑ * weakSize p f μ := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, weakSize_zero hp]; exact zero_le
  refine iSup₂_le fun t ht => ?_
  have hn := norm_pos_iff.mpr hc
  rw [distribution_smul hc]
  calc _ = ‖c‖ₑ * (ENNReal.ofReal (t / ‖c‖) * distribution f μ (t / ‖c‖) ^ (1 / p)) := by
        rw [← mul_assoc, ← ofReal_norm, ← ENNReal.ofReal_mul hn.le]
        congr 2; field_simp
    _ ≤ _ := by gcongr; exact le_weakSize (div_pos ht hn)

lemma weakSize_smul (hp : 0 < p) (c : 𝕜) :
    weakSize p (c • f) μ = ‖c‖ₑ * weakSize p f μ := by
  refine le_antisymm (weakSize_smul_le hp c) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have h := weakSize_smul_le (μ := μ) (f := c • f) hp c⁻¹
  rw [inv_smul_smul₀ hc] at h
  calc _ ≤ ‖c‖ₑ * (‖c⁻¹‖ₑ * weakSize p (c • f) μ) := by gcongr
    _ = _ := by rw [← mul_assoc, ← eNorm_mul, mul_inv_cancel₀ hc]; simp

end Smul

/-! ### Functions bounded by a constant on a set -/

/-- If `|f| ≤ c` on `A` and `f = 0` outside, then `‖f‖_{p,1} ≤ c μ(A)^(1/p)`. -/
lemma lorentzSize_le_of_bound (hp : 0 < p) {A : Set X} {c : ℝ}
    (h : ∀ x, ‖f x‖ ≤ A.indicator (fun _ => c) x) :
    lorentzSize p f μ ≤ ENNReal.ofReal c * μ A ^ (1 / p) := by
  calc lorentzSize p f μ ≤ ∫⁻ t in Ioi (0 : ℝ), (Iio c).indicator (fun _ => μ A ^ (1 / p)) t := by
        refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) => ?_
        by_cases htc : t < c
        · rw [indicator_of_mem (show t ∈ Iio c from htc)]
          refine ENNReal.rpow_le_rpow (measure_mono fun x hx => ?_) (by positivity)
          by_contra hA
          have := h x
          rw [indicator_of_notMem hA] at this
          exact absurd (lt_of_lt_of_le hx this) (not_lt.mpr ht.le)
        · have : distribution f μ t = 0 := by
            have he : {x | t < ‖f x‖} = ∅ := ?_
            · rw [distribution, he, measure_empty]
            ext x
            simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
            refine (h x).trans ?_
            by_cases hA : x ∈ A
            · rw [indicator_of_mem hA]; exact not_lt.mp htc
            · rw [indicator_of_notMem hA]; exact ht.le
          rw [this, ENNReal.zero_rpow_of_pos (by positivity)]; exact zero_le
    _ = _ := by
        rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
          setLIntegral_const, Iio_inter_Ioi, Real.volume_Ioo, sub_zero, mul_comm]

/-! ### Uniform approximation by functions with finitely many values -/

/-- Rounding towards zero to a multiple of `δ`. -/
def roundInt (δ x : ℝ) : ℤ := if 0 ≤ x then ⌊x / δ⌋ else -⌊-x / δ⌋

lemma roundInt_spec {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    |x - δ * roundInt δ x| ≤ δ ∧ |δ * (roundInt δ x : ℝ)| ≤ |x| := by
  have key : ∀ y : ℝ, 0 ≤ y → |y - δ * (⌊y / δ⌋ : ℝ)| ≤ δ ∧ |δ * (⌊y / δ⌋ : ℝ)| ≤ |y| := by
    intro y hy
    have h1 := Int.floor_le (y / δ)
    have h2 := Int.lt_floor_add_one (y / δ)
    have h3 : (0 : ℝ) ≤ ⌊y / δ⌋ := by exact_mod_cast Int.floor_nonneg.mpr (by positivity)
    rw [le_div_iff₀ hδ] at h1
    rw [div_lt_iff₀ hδ] at h2
    refine ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, ?_⟩
    rw [abs_of_nonneg (by positivity), abs_of_nonneg hy]; linarith
  unfold roundInt
  split_ifs with h
  · exact key x h
  · have := key (-x) (by linarith)
    push_cast
    rw [show x - δ * -(⌊-x / δ⌋ : ℝ) = -(-x - δ * (⌊-x / δ⌋ : ℝ)) by ring, abs_neg, mul_neg,
      abs_neg, ← abs_neg x]
    exact this

/-- A bounded measurable complex function is uniformly close to a function with finitely many
values that is nowhere larger in absolute value. -/
lemma exists_simple_approx {f : X → ℂ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : SimpleFunc X ℂ, (∀ x, ‖f x - h x‖ ≤ ε) ∧ ∀ x, ‖h x‖ ≤ ‖f x‖ := by
  have hδ : 0 < ε / 2 := by positivity
  set δ := ε / 2 with hδe
  have hr : Measurable (roundInt δ) :=
    Measurable.ite measurableSet_Ici (Int.measurable_floor.comp (measurable_id.div_const δ))
      ((Int.measurable_floor.comp (measurable_neg.div_const δ)).neg)
  have hb : ∀ y : ℝ, |y| ≤ C → roundInt δ y ∈ Icc (-⌈C / δ⌉) ⌈C / δ⌉ := by
    intro y hy
    have h1 := (roundInt_spec hδ y).2.trans hy
    rw [abs_mul, abs_of_pos hδ, ← le_div_iff₀' hδ] at h1
    have h2 := abs_le.mp (h1.trans (Int.le_ceil _))
    exact ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩
  let F : X → ℂ := fun x => ⟨δ * (roundInt δ (f x).re : ℝ), δ * (roundInt δ (f x).im : ℝ)⟩
  have hF : Measurable F := by
    have h1 : Measurable fun x => (roundInt δ (f x).re : ℝ) :=
      measurable_from_top.comp (hr.comp (Complex.measurable_re.comp hf))
    have h2 : Measurable fun x => (roundInt δ (f x).im : ℝ) :=
      measurable_from_top.comp (hr.comp (Complex.measurable_im.comp hf))
    exact Complex.measurableEquivRealProd.symm.measurable.comp
      ((h1.const_mul δ).prodMk (h2.const_mul δ))
  have hfin : (range F).Finite := by
    refine (((finite_Icc (-⌈C / δ⌉) ⌈C / δ⌉).prod (finite_Icc (-⌈C / δ⌉) ⌈C / δ⌉)).image
      fun k : ℤ × ℤ => (⟨δ * k.1, δ * k.2⟩ : ℂ)).subset ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨(roundInt δ (f x).re, roundInt δ (f x).im),
      ⟨hb _ ((Complex.abs_re_le_norm _).trans (hC x)),
        hb _ ((Complex.abs_im_le_norm _).trans (hC x))⟩, rfl⟩
  refine ⟨⟨F, fun c => hF (measurableSet_singleton c), hfin⟩, fun x => ?_, fun x => ?_⟩
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h1 := (roundInt_spec hδ (f x).re).1
    have h2 := (roundInt_spec hδ (f x).im).1
    calc _ ≤ δ + δ := add_le_add h1 h2
      _ = ε := by rw [hδe]; ring
  · have h1 := sq_le_sq.mpr (roundInt_spec hδ (f x).re).2
    have h2 := sq_le_sq.mpr (roundInt_spec hδ (f x).im).2
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    show δ * _ * (δ * _) + δ * _ * (δ * _) ≤ _
    nlinarith

end Arche.Lessons.Interpolation.Defs
