import Arche.Lessons.ModularForms.Poisson
import Arche.Lessons.Astra.GeoEight1.Shared

/-! Lattice Poisson summation with a shift, using the torus of ModularForms.Poisson. -/
open MeasureTheory Matrix Complex UnitAddTorus Set WithLp
open scoped Real RealInnerProductSpace
open Arche.Lessons.ModularForms.Poisson
  (r proj projOpen char char_norm char_shift cube cube_meas cube_vol tiles embA pair)
open Arche.Lessons.Astra.GeoEight1.Shared
noncomputable section
namespace Arche.Lessons.Astra.GeoEight1.Poisson

variable {n : ℕ} {A : Mat n} {f : E n → ℝ}

def lin (A : Mat n) (s : Fin n → ℝ) : E n := toLp 2 (A *ᵥ s)

lemma contLin (A : Mat n) : Continuous (lin A) := by unfold lin; fun_prop

lemma lin_add (s : Fin n → ℝ) (m : Z n) :
    lin A (s + r m) = pt A m + lin A s := by
  rw [add_comm, lin, mulVec_add, toLp_add]
  rfl

lemma pairing (hA : A.det ≠ 0) (k : Z n) (s : Fin n → ℝ) :
    ∑ i, (k i : ℂ) * s i = (⟪pt (Aᵀ)⁻¹ k, lin A s⟫ : ℂ) := by
  have p := congrArg Complex.ofReal (pair hA k s)
  push_cast at p
  rw [p]
  congr 1
  simp [pt, lin, PiLp.inner_apply, dotProduct, ModularForms.Poisson.y, mul_comm]

def wave (f : E n → ℝ) (y x : E n) : ℂ :=
  cexp (-(2 * π * I) * (⟪y,x⟫ : ℂ)) * (f x : ℂ)

lemma wave_int (hf : Continuous f) (hi : Integrable f) (y : E n) :
    Integrable (wave f y) := by
  refine hi.norm.mono' (show Continuous (wave f y) by unfold wave; fun_prop).aestronglyMeasurable ?_
  filter_upwards with x
  have e : -(2 * π * I) * (⟪y,x⟫ : ℂ) = ((-(2*π) * ⟪y,x⟫ : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [wave, norm_mul, e, norm_exp_ofReal_mul_I, one_mul, norm_real]

def term (A : Mat n) (f : E n → ℝ) (k : Z n) (s : Fin n → ℝ) : ℂ :=
  cexp (-(2*π*I) * ∑ i, (k i : ℂ) * s i) * (f (lin A s) : ℂ)

lemma term_eq (hA : A.det ≠ 0) (k : Z n) :
    term A f k = (wave f (pt (Aᵀ)⁻¹ k) ∘ toLp 2) ∘ A.mulVecLin := by
  funext s
  rw [term, pairing hA]
  rfl

lemma term_int (hA : A.det ≠ 0) (hf : Continuous f) (hi : Integrable f) (k : Z n) :
    Integrable (term A f k) := by
  have he : MeasurableEmbedding A.mulVecLin := embA hA
  rw [term_eq hA, ← he.integrable_map_iff, Real.map_matrix_volume_pi_eq_smul_volume_pi hA]
  exact (((PiLp.volume_preserving_toLp (Fin n)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding).mpr
    (wave_int hf hi _)).smul_measure ENNReal.ofReal_ne_top

lemma transform (hA : A.det ≠ 0) (k : Z n) :
    ∫ s, term A f k s = ((|A.det| : ℝ) : ℂ)⁻¹ * hat f (pt (Aᵀ)⁻¹ k) := by
  have he : MeasurableEmbedding A.mulVecLin := embA hA
  rw [term_eq hA]
  have changeVars := he.integral_map (μ := volume) (wave f (pt (Aᵀ)⁻¹ k) ∘ toLp 2)
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hA, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_inv] at changeVars
  simp only [Function.comp_apply] at changeVars ⊢
  rw [← changeVars, (PiLp.volume_preserving_toLp (Fin n)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding, real_smul, ofReal_inv]
  rfl

def h (A : Mat n) (f : E n → ℝ) (s : Fin n → ℝ) : ℂ :=
  ∑' m : Z n, (f (lin A (s + r m)) : ℂ)

lemma contH (hf : Continuous f) (hm : Major A f) : Continuous (h A f) := by
  rw [continuous_iff_continuousAt]
  intro s
  have o : IsOpen {x | ‖lin A x‖ < ‖lin A s‖ + 1} :=
    isOpen_lt (contLin A).norm continuous_const
  obtain ⟨b, hb, hbound⟩ := hm (‖lin A s‖ + 1) (by positivity)
  refine (continuousOn_tsum (fun m => ?_) hb (fun m x hx => ?_)).continuousAt
    (o.mem_nhds (by simp))
  · exact (continuous_ofReal.comp (hf.comp ((contLin A).comp
      (continuous_id.add_const (r m))))).continuousOn
  · rw [norm_real, lin_add]
    exact hbound _ (le_of_lt hx) m

lemma periodH (s : Fin n → ℝ) (k : Z n) : h A f (s + r k) = h A f s := by
  unfold h
  rw [← (Equiv.addLeft k).tsum_eq (fun m => (f (lin A (s + r m)) : ℂ))]
  refine tsum_congr fun m => ?_
  have e : s + r k + r m = s + r (k + m) := by
    ext i
    simp [r, add_assoc]
  rw [e]
  rfl

def H (A : Mat n) (f : E n → ℝ) (x : UnitAddTorus (Fin n)) : ℂ :=
  h A f (Function.surjInv projOpen.surjective x)

lemma H_proj (s : Fin n → ℝ) : H A f (proj s) = h A f s := by
  let u := Function.surjInv projOpen.surjective (proj s)
  have e : proj u = proj s := Function.surjInv_eq projOpen.surjective _
  have d (i) : ∃ k : ℤ, u i = s i + k := by
    obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp
      ((QuotientAddGroup.eq_iff_sub_mem).mp (congrFun e i))
    refine ⟨k, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hk
    linarith
  choose k hk using d
  change h A f u = _
  rw [show u = s + r k from funext hk, periodH]


lemma contHq (hf : Continuous f) (hm : Major A f) : Continuous (H A f) := by
  rw [projOpen.isQuotientMap.continuous_iff]
  exact (contH hf hm).congr fun s => (H_proj s).symm

lemma cube_bound (A : Mat n) : ∃ R ≥ 0, ∀ s ∈ cube (0 : Z n), ‖lin A s‖ ≤ R := by
  have c : IsCompact (Set.pi univ fun _ : Fin n => Icc (0:ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨R,hR⟩ := (c.image (contLin A).norm).bddAbove
  refine ⟨max R 0, le_max_right _ _, fun s hs => le_max_of_le_left (hR ⟨s, fun i _ => ?_, rfl⟩)⟩
  have := hs i
  simp at this
  exact ⟨this.1.le, this.2⟩

lemma coeffs (hA : A.det ≠ 0) (hf : Continuous f) (hi : Integrable f)
    (hm : Major A f) (k : Z n) :
    mFourierCoeff (H A f) k = ((|A.det| : ℝ) : ℂ)⁻¹ * hat f (pt (Aᵀ)⁻¹ k) := by
  rw [← transform hA, ← tiles _ (term_int hA hf hi k), mFourierCoeff_eq_integral _ _ 0]
  have dom : {x : Fin n → ℝ | ∀ i, x i ∈ Ioc ((0 : Fin n → ℝ) i) ((0 : Fin n → ℝ) i + 1)} =
      cube 0 := by ext; simp [cube]
  rw [dom]
  have e (s : Fin n → ℝ) : mFourier (-k) (proj s) • H A f (proj s) =
      ∑' m : Fin n → ℤ, term A f k (s + r m) := by
    rw [H_proj, char, h, smul_eq_mul, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    rw [term, char_shift]
  change ∫ s in cube 0, mFourier (-k) (proj s) • H A f (proj s) = _
  simp only [e]

  obtain ⟨R,hR,hcube⟩ := cube_bound A
  obtain ⟨b,hb,hbound⟩ := hm R hR
  have fin : volume (cube (0 : Z n)) ≠ ⊤ := by
    intro q
    have := cube_vol (n := n)
    simp [Measure.real, q] at this
  have nb (m : Z n) (s) (hs : s ∈ cube (0 : Z n)) : ‖term A f k (s + r m)‖ ≤ b m := by
    rw [term, norm_mul, char_norm, one_mul, norm_real, lin_add]
    exact hbound _ (hcube s hs) m
  have im (m : Fin n → ℤ) : IntegrableOn (fun s => term A f k (s + r m)) (cube 0) :=
    ((measurePreserving_add_right (volume : Measure (Fin n → ℝ)) (r m)).integrable_comp_emb
      (measurableEmbedding_addRight _) |>.mpr (term_int hA hf hi k)).integrableOn
  refine (integral_tsum_of_summable_integral_norm im ?_).symm
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun m => ?_)
    hb
  refine (setIntegral_mono_on (im m).norm (integrableOn_const fin) (cube_meas 0) (nb m)).trans ?_
  rw [setIntegral_const, cube_vol, one_smul]

lemma phase_eq (hA : A.det ≠ 0) (k : Z n) (s : Fin n → ℝ) :
    mFourier k (proj s) = phase (pt (Aᵀ)⁻¹ k) (lin A s) := by
  have he := char (-k) s
  rw [neg_neg] at he
  rw [he, phase, ← pairing hA]
  simp [Finset.sum_neg_distrib]

/-- Poisson summation at a general shift, with the absolute determinant as covolume. -/
theorem poisson (hA : A.det ≠ 0) (hf : Continuous f) (hi : Integrable f) (hm : Major A f)
    (hs : Summable fun k => hat f (pt (Aᵀ)⁻¹ k)) (v : E n) :
    (∑' m, (f (pt A m + v) : ℂ)) =
      ((|A.det| : ℝ) : ℂ)⁻¹ * ∑' k, hat f (pt (Aᵀ)⁻¹ k) * phase (pt (Aᵀ)⁻¹ k) v := by
  let s := A⁻¹ *ᵥ ofLp v
  have he : lin A s = v := by
    rw [lin, show s = A⁻¹ *ᵥ ofLp v from rfl, mulVec_mulVec, mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr hA), one_mulVec]
  let u : C(UnitAddTorus (Fin n), ℂ) := ⟨H A f, contHq hf hm⟩
  have sc : Summable (mFourierCoeff u) := by
    change Summable (mFourierCoeff (H A f))
    simp only [funext (coeffs hA hf hi hm)]
    exact hs.mul_left _
  have eq := (ModularForms.Torus.series u sc (proj s)).tsum_eq
  change _ = H A f (proj s) at eq
  rw [H_proj, h] at eq
  simp only [lin_add, he] at eq
  rw [← eq, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  change mFourierCoeff (H A f) k * _ = _
  rw [coeffs hA hf hi hm, phase_eq hA, he, mul_assoc]

end Arche.Lessons.Astra.GeoEight1.Poisson
