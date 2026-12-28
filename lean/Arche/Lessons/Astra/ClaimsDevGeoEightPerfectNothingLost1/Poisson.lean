import Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost1.Shared
import Arche.Lessons.ModularForms.E8
open MeasureTheory Matrix Complex UnitAddTorus Set
open scoped FourierTransform Real RealInnerProductSpace
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost1.Poisson
open Shared
open Arche.Lessons.ModularForms
open Arche.Lessons.ModularForms.Poisson
set_option autoImplicit false
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {C : ℝ} {f : E n → ℂ}

private abbrev L (A : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) : E n :=
  WithLp.toLp 2 (A *ᵥ s)

private lemma pres (hd : |A.det| = 1) : MeasurePreserving (L A) :=
  (PiLp.volume_preserving_toLp (Fin n)).comp (presA hd)

private lemma embed (hd : |A.det| = 1) : MeasurableEmbedding (L A) :=
  (MeasurableEquiv.toLp 2 _).measurableEmbedding.comp (embA (by
    intro e
    simp [e] at hd : A.det ≠ 0))

private lemma cont (A : Matrix (Fin n) (Fin n) ℝ) : Continuous (L A) := by
  unfold L
  fun_prop

private lemma compact_bound (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ cube (0 : Fin n → ℤ), ‖L A s‖ ≤ B := by
  have c : IsCompact (Set.pi univ fun _ : Fin n => Icc (0:ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨B,hB⟩ := (c.image (cont A).norm).bddAbove
  refine ⟨max 0 B, le_max_left _ _, fun s hs => le_max_of_le_right (hB ⟨s, fun i _ => ?_, rfl⟩)⟩
  have := hs i
  simp at this
  exact ⟨this.1.le, this.2⟩

private lemma size (m : Fin n → ℤ) : volume (cube m) = 1 := by
  have e : cube m = Set.pi univ fun i => Ioc (m i : ℝ) ((m i : ℝ) + 1) := by ext; simp [cube]
  rw [e, Real.volume_pi_Ioc]
  simp

/-- Average the integrable comparison function over each unit tile. The
radius of the shift and the tile diameter control the loss uniformly. -/
private theorem majorize (hd : |A.det| = 1) (hf : Decay C f) {R : ℝ} (hR : 0 ≤ R) :
    ∃ g : (Fin n → ℤ) → ℝ, Summable g ∧
    ∀ m s, ‖L A s‖ ≤ R → ‖f (L A (s + r m))‖ ≤ g m := by
  obtain ⟨B,hB,hcube⟩ := compact_bound A
  let d := (n : ℝ) + 1
  let a := 1 + B + R
  let F (x : Fin n → ℝ) := |C| * a^d * (1 + ‖L A x‖)^(-d)
  have ha : 0 < a := by unfold a; positivity
  have hi : Integrable F := by
    have hu := (integrable_one_add_norm (E := E n) (μ := volume) (r := d)
      (by simp [E,d])).const_mul (|C| * a^d)
    exact ((pres hd).integrable_comp_emb (embed hd)).mpr hu
  have dis : Pairwise (Function.onFun Disjoint (cube (n := n))) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun s hi hj => hij ?_
    rw [← (cube_iff i s).mp hi, ← (cube_iff j s).mp hj]
  refine ⟨fun m => ∫ x in cube m, F x,
    (hasSum_integral_iUnion cube_meas dis hi.integrableOn).summable, ?_⟩
  intro m s hs
  have fin : volume (cube m) ≠ ⊤ := by simp [size]
  have low (x : Fin n → ℝ) (hx : x ∈ cube m) : ‖f (L A (s + r m))‖ ≤ F x := by
    have eq : L A x = L A (s + r m) + (L A (x - r m) - L A s) := by
      unfold L
      rw [mulVec_add, mulVec_sub]
      ext i
      simp
      ring
    have h₀ : x - r m ∈ cube 0 := by
      intro i
      have hh := hx i
      simp [r] at hh ⊢
      constructor <;> linarith
    have h₁ := hcube _ h₀
    have h₂ : 1 + ‖L A x‖ ≤ a * (1 + ‖L A (s + r m)‖) := by
      have h := norm_add_le (L A (s + r m)) (L A (x - r m) - L A s)
      rw [← eq] at h
      unfold a
      nlinarith [norm_sub_le (L A (x - r m)) (L A s), norm_nonneg (L A (s + r m))]
    have h₃ := Real.rpow_le_rpow (by positivity) h₂ (by unfold d; positivity : 0 ≤ d)
    rw [Real.mul_rpow ha.le (by positivity)] at h₃
    refine (hf _).trans ?_
    change C * (1 + ‖L A (s + r m)‖)^(-d) ≤ |C| * a^d * (1 + ‖L A x‖)^(-d)
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), ← div_eq_mul_inv,
      ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ |C| * (1 + ‖L A x‖)^d := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h₃ (abs_nonneg _)
  have h := setIntegral_mono_on (integrableOn_const fin) hi.integrableOn (cube_meas m) low
  simpa only [setIntegral_const, Measure.real, size, ENNReal.toReal_one, one_smul] using h

private theorem grid_sum (hd : |A.det| = 1) (hf : Decay C f) :
    Summable fun m : Fin n → ℤ => f (L A (r m)) := by
  obtain ⟨g,hg,h⟩ := majorize hd hf (R := 0) le_rfl
  exact Summable.of_norm_bounded hg fun m => by simpa [L] using h m 0 (by simp [L])

private def periodize (A : Matrix (Fin n) (Fin n) ℝ) (f : E n → ℂ) (s : Fin n → ℝ) : ℂ :=
  ∑' m : Fin n → ℤ, f (L A (s + r m))

private lemma period (s : Fin n → ℝ) (k : Fin n → ℤ) :
    periodize A f (s + r k) = periodize A f s := by
  unfold periodize
  rw [← (Equiv.addLeft k).tsum_eq (fun m => f (L A (s + r m)))]
  refine tsum_congr fun m => congrArg f (congrArg (L A) ?_)
  ext i
  simp [r, add_assoc]

private def onTorus (A : Matrix (Fin n) (Fin n) ℝ) (f : E n → ℂ) (x : UnitAddTorus (Fin n)) : ℂ :=
  periodize A f (Function.surjInv projOpen.surjective x)

private lemma onProj (s : Fin n → ℝ) : onTorus A f (proj s) = periodize A f s := by
  let u := Function.surjInv projOpen.surjective (proj s)
  have e : proj u = proj s := Function.surjInv_eq projOpen.surjective _
  have d (i) : ∃ k : ℤ, u i = s i + k := by
    obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp
      ((QuotientAddGroup.eq_iff_sub_mem).mp (congrFun e i))
    refine ⟨k, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hk
    linarith
  choose k hk using d
  change periodize A f u = _
  rw [show u = s + r k from funext hk, period]

private lemma contTorus (hd : |A.det| = 1) (hc : Continuous f) (hf : Decay C f) :
    Continuous (onTorus A f) := by
  rw [projOpen.isQuotientMap.continuous_iff]
  suffices hh : Continuous (periodize A f) from hh.congr fun s => (onProj s).symm
  rw [continuous_iff_continuousAt]
  intro s
  obtain ⟨g,hg,h⟩ := majorize hd hf (R := ‖L A s‖ + 1) (by positivity)
  have o : IsOpen {x | ‖L A x‖ < ‖L A s‖ + 1} := isOpen_lt (cont A).norm continuous_const
  refine (continuousOn_tsum (fun m =>
    ((hc.comp (cont A)).comp (continuous_id.add_const (r m))).continuousOn)
    hg (fun m x hx => h m x (le_of_lt hx))).continuousAt (o.mem_nhds (by simp))

private def integrand (A : Matrix (Fin n) (Fin n) ℝ) (f : E n → ℂ)
    (k : Fin n → ℤ) (s : Fin n → ℝ) : ℂ :=
  cexp (-(2*π*I) * ∑ i, (k i : ℂ) * s i) * f (L A s)

private lemma norm_integrand (s : Fin n → ℝ) (k : Fin n → ℤ) :
    ‖integrand A f k s‖ = ‖f (L A s)‖ := by
  rw [integrand, norm_mul, char_norm, one_mul]

private lemma transform (hd : |A.det| = 1) (k : Fin n → ℤ) :
    (𝓕 f) (WithLp.toLp 2 (y A k)) = ∫ s, integrand A f k s := by
  rw [Real.fourier_eq', ← (pres hd).integral_comp (embed hd)]
  apply integral_congr_ae
  refine ae_of_all _ fun s => ?_
  have hA : A.det ≠ 0 := by intro e; simp [e] at hd
  have ip : ⟪L A s, WithLp.toLp 2 (y A k)⟫ = ∑ i, (k i : ℝ) * s i := by
    rw [pair hA]
    simp [PiLp.inner_apply, L, dotProduct, mul_comm]
  dsimp only
  rw [smul_eq_mul, integrand, ip]
  push_cast
  ring_nf

private lemma coeff (hd : |A.det| = 1) (hc : Continuous f) (hf : Decay C f) (k : Fin n → ℤ) :
    mFourierCoeff (onTorus A f) k = (𝓕 f) (WithLp.toLp 2 (y A k)) := by
  have hi : Integrable (integrand A f k) := by
    have hu : Integrable (f ∘ L A) := ((pres hd).integrable_comp_emb (embed hd)).mpr
      (hf.integrable hc)
    have hcont : Continuous (integrand A f k) := by
      have := cont A
      unfold integrand
      fun_prop
    exact hu.norm.mono' hcont.aestronglyMeasurable (ae_of_all _ fun s =>
      (norm_integrand _ _).le)
  rw [transform hd, ← tiles _ hi, mFourierCoeff_eq_integral _ _ 0]
  have dom : {x : Fin n → ℝ | ∀ i, x i ∈ Ioc ((0 : Fin n → ℝ) i) ((0 : Fin n → ℝ) i + 1)} =
      cube 0 := by ext; simp [cube]
  rw [dom]
  have e (s : Fin n → ℝ) : mFourier (-k) (proj s) • onTorus A f (proj s) =
      ∑' m : Fin n → ℤ, integrand A f k (s + r m) := by
    rw [onProj, char, periodize, smul_eq_mul, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    rw [integrand, char_shift]
  change ∫ s in cube 0, mFourier (-k) (proj s) • onTorus A f (proj s) = _
  simp only [e]
  obtain ⟨R,hR,hr⟩ := compact_bound A
  obtain ⟨g,hg,h⟩ := majorize hd hf hR
  have fin : volume (cube (0 : Fin n → ℤ)) ≠ ⊤ := by simp [size]
  have nb (m : Fin n → ℤ) (s) (hs : s ∈ cube (0 : Fin n → ℤ)) :
      ‖integrand A f k (s + r m)‖ ≤ g m := by
    rw [norm_integrand]
    exact h m _ (hr s hs)
  have im (m : Fin n → ℤ) : IntegrableOn (fun s => integrand A f k (s + r m)) (cube 0) :=
    ((measurePreserving_add_right (volume : Measure (Fin n → ℝ)) (r m)).integrable_comp_emb
      (measurableEmbedding_addRight _) |>.mpr hi).integrableOn
  refine (integral_tsum_of_summable_integral_norm im ?_).symm
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun m => ?_) hg
  refine (setIntegral_mono_on (im m).norm (integrableOn_const fin) (cube_meas 0) (nb m)).trans ?_
  rw [setIntegral_const, cube_vol, one_smul]

/-- Poisson summation on a determinant-one lattice with polynomial decay
on both sides, using the normalized real Fourier transform. -/
theorem formula (hd : |A.det| = 1) (hc : Continuous f) (hf : Decay C f) (ht : Decay C (𝓕 f)) :
    Summable (fun m : Fin n → ℤ => f (WithLp.toLp 2 (A *ᵥ r m))) ∧
    Summable (fun k : Fin n → ℤ => (𝓕 f) (WithLp.toLp 2 (y A k))) ∧
    (∑' m : Fin n → ℤ, f (WithLp.toLp 2 (A *ᵥ r m))) =
    ∑' k : Fin n → ℤ, (𝓕 f) (WithLp.toLp 2 (y A k)) := by
  have hb : |((Aᵀ)⁻¹).det| = 1 := by
    rw [det_nonsing_inv, det_transpose, Ring.inverse_eq_inv', abs_inv, hd, inv_one]
  have st := grid_sum hb ht
  refine ⟨grid_sum hd hf, st, ?_⟩
  let u : C(UnitAddTorus (Fin n), ℂ) := ⟨onTorus A f, contTorus hd hc hf⟩
  have sc : Summable (mFourierCoeff u) := by
    change Summable (mFourierCoeff (onTorus A f))
    rw [funext (coeff hd hc hf)]
    exact st
  have h := (Torus.series u sc (proj 0)).tsum_eq
  change _ = onTorus A f (proj 0) at h
  rw [onProj, periodize] at h
  simp only [zero_add] at h
  rw [← h]
  refine tsum_congr fun k => ?_
  have o : mFourier k (proj (0 : Fin n → ℝ)) = 1 := by simp [mFourier, proj]
  change mFourierCoeff (onTorus A f) k * _ = _
  rw [o, mul_one, coeff hd hc hf]

end Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost1.Poisson

