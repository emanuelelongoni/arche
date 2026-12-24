import Arche.Lessons.Transform.Sampling

open MeasureTheory Filter Set
open scoped Real Topology

namespace Arche.Lessons.Wavelets.Aliasing

noncomputable section
open Complex (I)

/-- The function `s` of the statement. -/
def s (x : ℝ) : ℝ := if x = 0 then 1 else Real.sin (π * x) / (π * x)

lemma s_eq (x : ℝ) : s x = Real.sinc (π * x) := by
  by_cases h : x = 0
  · simp [s, h]
  · rw [s, ite_eq_right h, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero h)]

def wave (x ξ : ℝ) : ℂ := Complex.exp (2 * π * I * x * ξ)

lemma wave_norm (x ξ : ℝ) : ‖wave x ξ‖ = 1 := by
  rw [wave, show (2 * π * I * x * ξ : ℂ) = ((2 * π * x * ξ : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

lemma wave_cont (x : ℝ) : Continuous (wave x) := by unfold wave; fun_prop

/-- Integers do not see integer shifts of the frequency. -/
lemma wave_shift (n m : ℤ) (ξ : ℝ) : wave n (ξ + m) = wave n ξ := by
  rw [wave, wave, show (2 * π * I * ((n : ℝ) : ℂ) * ((ξ + m : ℝ) : ℂ)) =
    2 * π * I * ((n : ℝ) : ℂ) * ξ + (n * m : ℤ) * (2 * π * I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The band `(-1/2,1/2]`, up to a point. -/
abbrev ν : Measure ℝ := volume.restrict (Ioc (-1/2 : ℝ) (1/2))

/-- The line is cut into the intervals of length one around the integers. -/
lemma cells {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : ℝ → E}
    (h : Integrable φ) : HasSum (fun m : ℤ => ∫ ξ, φ (ξ + m) ∂ν) (∫ ξ, φ ξ) := by
  refine (h.hasSum_intervalIntegral (-1/2)).congr_fun fun m => ?_
  rw [← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_comp_add_right]
  congr 1; ring

lemma cell_int {φ : ℝ → ℂ} (h : Integrable φ) (m : ℤ) : Integrable (fun ξ => φ (ξ + m)) ν :=
  (h.comp_add_right (m : ℝ)).restrict

/-- The exchange of sum and integral. -/
lemma fubini {F : ℤ → ℝ → ℂ} (hi : ∀ m, Integrable (F m) ν)
    (hs : Summable fun m => ∫ ξ, ‖F m ξ‖ ∂ν) :
    (∀ᵐ ξ ∂ν, Summable fun m => ‖F m ξ‖) ∧
    AEStronglyMeasurable (fun ξ => ∑' m, F m ξ) ν ∧
    HasSum (fun m => ∫ ξ, F m ξ ∂ν) (∫ ξ, ∑' m, F m ξ ∂ν) := by
  have ae : ∀ᵐ ξ ∂ν, Summable fun m => ‖F m ξ‖ := by
    have fin : (∫⁻ ξ, ∑' m, ENNReal.ofReal ‖F m ξ‖ ∂ν) ≠ ⊤ := by
      rw [lintegral_tsum fun m => (hi m).norm.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
      have e (m : ℤ) : (∫⁻ ξ, ENNReal.ofReal ‖F m ξ‖ ∂ν) = ENNReal.ofReal (∫ ξ, ‖F m ξ‖ ∂ν) :=
        (ofReal_integral_eq_lintegral_ofReal (hi m).norm
          (Eventually.of_forall fun _ => norm_nonneg _)).symm
      simp only [e]
      exact hs.tsum_ofReal_ne_top
    filter_upwards [ae_lt_top' (AEMeasurable.tsum fun m =>
      (hi m).norm.aestronglyMeasurable.aemeasurable.ennreal_ofReal) fin] with ξ h
    have := ENNReal.summable_toReal h.ne
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using this
  refine ⟨ae, ?_, hasSum_integral_of_summable_integral_norm hi hs⟩
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ℤ))
    (f := fun S ξ => ∑ m ∈ S, F m ξ)
    (fun S => S.aestronglyMeasurable_fun_sum fun m _ => (hi m).aestronglyMeasurable) ?_
  filter_upwards [ae] with ξ h using h.of_norm.hasSum

/-- The signal with the frequencies `g`. -/
def sig (g : ℝ → ℂ) (x : ℝ) : ℂ := ∫ ξ : ℝ, g ξ * Complex.exp (2 * π * I * x * ξ)

/-- The frequencies moved into the band. -/
def fold (g : ℝ → ℂ) (ξ : ℝ) : ℂ := ∑' m : ℤ, g (ξ + m)

/-- The function `f*`: the sampling series with the values `f(n)`. -/
def rebuilt (g : ℝ → ℂ) (x : ℝ) : ℂ := ∑' n : ℤ, sig g n * s (x - n)

/-- The integral of the folded frequencies over the band. -/
def band (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ ξ in (-1/2 : ℝ)..1/2, fold g ξ * Complex.exp (2 * π * I * x * ξ)

section
variable {g : ℝ → ℂ} (hg : Integrable g)
include hg

lemma sumN : Summable fun m : ℤ => ∫ ξ, ‖g (ξ + m)‖ ∂ν := (cells hg.norm).summable

/-- Multiplication by functions of absolute value one. -/
lemma unit (c : ℤ → ℝ → ℂ) (cc : ∀ m, Continuous (c m)) (c1 : ∀ m ξ, ‖c m ξ‖ = 1) :
    (∀ m : ℤ, Integrable (fun ξ => g (ξ + m) * c m ξ) ν) ∧
    Summable fun m : ℤ => ∫ ξ, ‖g (ξ + m) * c m ξ‖ ∂ν := by
  constructor
  · intro m
    refine (cell_int hg m).norm.mono' ((cell_int hg m).aestronglyMeasurable.mul
      (cc m).aestronglyMeasurable) (Eventually.of_forall fun ξ => ?_)
    rw [norm_mul, c1, mul_one]
  · simpa only [norm_mul, c1, mul_one] using sumN hg

lemma folded (x : ℝ) : HasSum (fun m : ℤ => ∫ ξ, g (ξ + m) * wave x ξ ∂ν) (band g x) := by
  obtain ⟨u1, u2⟩ := unit hg (fun _ => wave x) (fun _ => wave_cont x) (fun _ => wave_norm x)
  have h := (fubini u1 u2).2.2
  simp only [tsum_mul_right] at h
  rw [band, intervalIntegral.integral_of_le (by norm_num)]
  exact h

lemma full (x : ℝ) : HasSum (fun m : ℤ => ∫ ξ, g (ξ + m) * wave x (ξ + m) ∂ν) (sig g x) := by
  have i : Integrable fun ξ => g ξ * wave x ξ := by
    refine hg.norm.mono' (hg.aestronglyMeasurable.mul (wave_cont x).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    rw [norm_mul, wave_norm, mul_one]
  have h := cells i
  rw [sig]
  exact h

lemma at_int (n : ℤ) : sig g n = band g n := by
  have h1 := full hg n
  simp only [wave_shift] at h1
  exact h1.unique (folded hg n)

/-- Step 1: the certified sampling theorem for the folded frequencies. -/
lemma sampled (hG : (∫⁻ ξ in Icc (-1/2 : ℝ) (1/2), ENNReal.ofReal (‖fold g ξ‖^2)) < ⊤) :
    HasSumUniformly (fun (n : ℤ) (x : ℝ) => sig g n * s (x - n)) (band g) := by
  have meas : AEStronglyMeasurable (fold g) ν := (fubini (cell_int hg) (sumN hg)).2.1
  let J := Icc (-1/2 : ℝ) (1/2)
  have hJ : volume.restrict J = ν := (restrict_Ioc_eq_restrict_Icc).symm
  have g2 : MemLp (J.indicator (fold g)) 2 volume := by
    rw [memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet, hJ,
      memLp_two_iff_integrable_sq_norm meas]
    refine ⟨(meas.norm.pow 2), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _), ← hJ]
    exact hG
  have samp := (Transform.Sampling.sampling g2 (Eventually.of_forall fun y hy =>
    indicator_of_notMem hy _)).2
  have te (x : ℝ) : (∫ y in (-1/2 : ℝ)..1/2,
      Complex.exp (↑(2 * π * y * x) * Complex.I) * J.indicator (fold g) y) = band g x := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le (by norm_num)] at hy
    simp only [indicator_of_mem (show y ∈ J from hy)]
    rw [mul_comm]; push_cast; ring_nf
  simp only [te, ← s_eq, ← at_int hg] at samp
  exact samp

/-- Step 2: the error. -/
lemma error (x : ℝ) : ‖sig g x - band g x‖ ≤ 2 * ∫ ξ in {ξ : ℝ | 1/2 < |ξ|}, ‖g ξ‖ := by
  have diff := (full hg x).sub (folded hg x)
  let out : Set ℝ := {ξ | 1/2 < |ξ|}
  have mo : MeasurableSet out := measurableSet_lt measurable_const measurable_norm
  have tail := (cells (hg.norm.indicator mo)).mul_left 2
  rw [integral_indicator mo] at tail
  refine diff.norm_le_of_bounded tail fun m => ?_
  obtain ⟨u1, _⟩ := unit hg (fun _ => wave x) (fun _ => wave_cont x) (fun _ => wave_norm x)
  obtain ⟨v1, _⟩ := unit hg (fun m ξ => wave x (ξ + m))
    (fun m => (wave_cont x).comp (by fun_prop)) (fun _ _ => wave_norm x _)
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, add_zero, sub_self, norm_zero]
    exact mul_nonneg zero_le_two
      (integral_nonneg fun ξ => indicator_nonneg (fun _ _ => norm_nonneg _) _)
  rw [← integral_sub (v1 m) (u1 m), ← integral_const_mul]
  refine norm_integral_le_of_norm_le (((hg.norm.indicator mo).comp_add_right (m:ℝ)).restrict.const_mul 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (Measure.ae_ne volume (1/2 : ℝ))] with ξ h h2
  have mem : ξ + m ∈ out := by
    change (1/2 : ℝ) < |ξ + m|
    rcases lt_or_gt_of_ne hm with l | l
    · have : (m:ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt l
      exact lt_abs.mpr (Or.inr (by linarith [lt_of_le_of_ne h.2 h2]))
    · have : (1:ℝ) ≤ m := by exact_mod_cast l
      exact lt_abs.mpr (Or.inl (by linarith [h.1]))
  rw [indicator_of_mem mem, ← mul_sub, norm_mul, mul_comm]
  gcongr
  calc _ ≤ ‖wave x (ξ + m)‖ + ‖wave x ξ‖ := norm_sub_le _ _
    _ = 2 := by rw [wave_norm, wave_norm]; norm_num

end

/-- ana.wavelets.aliasing.proof. Both steps, with the certified sampling theorem for the function
with the frequencies moved into the band. -/
theorem aliasing (g : ℝ → ℂ) (hg : Integrable g) :
    (∀ᵐ ξ, ξ ∈ Icc (-1/2 : ℝ) (1/2) → Summable fun m : ℤ => ‖g (ξ + m)‖) ∧
    ((∫⁻ ξ in Icc (-1/2 : ℝ) (1/2), ENNReal.ofReal (‖fold g ξ‖^2)) < ⊤ →
      HasSumUniformly (fun (n : ℤ) (x : ℝ) => sig g n * s (x - n)) (rebuilt g) ∧
      (∀ x, rebuilt g x =
        ∫ ξ in (-1/2 : ℝ)..1/2, fold g ξ * Complex.exp (2 * π * I * x * ξ)) ∧
      (∀ n : ℤ, rebuilt g n = sig g n) ∧
      ∀ x, ‖sig g x - rebuilt g x‖ ≤ 2 * ∫ ξ in {ξ : ℝ | 1/2 < |ξ|}, ‖g ξ‖) := by
  refine ⟨?_, fun hG => ?_⟩
  · have ae := (fubini (cell_int hg) (sumN hg)).1
    rw [ae_restrict_iff' measurableSet_Ioc] at ae
    filter_upwards [ae, Measure.ae_ne volume (-1/2 : ℝ)] with ξ h h' hm
    exact h ⟨lt_of_le_of_ne hm.1 h'.symm, hm.2⟩
  have samp := sampled hg hG
  have eq : rebuilt g = band g := funext fun x => HasSum.tsum_eq samp.hasSum
  rw [eq]
  exact ⟨samp, fun _ => rfl, fun n => (at_int hg n).symm, error hg⟩

end
end Arche.Lessons.Wavelets.Aliasing
