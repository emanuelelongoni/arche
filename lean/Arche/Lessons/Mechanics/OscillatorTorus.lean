import Arche.Lessons.CompactSpaces.StoneWeierstrass
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Tactic

/-!
A straight line on the torus: it is dense if and only if its speeds have no relation with integral
coefficients. The proof takes averages over time. The angle `θ_j` is `2π x_j` with `x_j` in
`ℝ/ℤ`, and the waves `e^{i ∑ k_j θ_j}` are Mathlib's functions `mFourier k`.
-/

open Set Filter Topology MeasureTheory UnitAddTorus Real

namespace Arche.Lessons.Mechanics.OscillatorTorus

variable {d : Type*} [Fintype d]

/-- The point with the angles `θ_j = ω_j t + α_j`. -/
noncomputable def line (ω α : d → ℝ) (t : ℝ) : UnitAddTorus d :=
  fun j => (((ω j * t + α j) / (2 * π) : ℝ) : UnitAddCircle)

variable {ω α : d → ℝ}

omit [Fintype d] in
lemma line_continuous : Continuous (line ω α) :=
  continuous_pi fun j => (AddCircle.continuous_mk' 1).comp (by fun_prop)

/-- The value of a wave at the point with the angles `θ_j`. -/
lemma wave_angles (k : d → ℤ) (θ : d → ℝ) :
    mFourier k (fun j => ((θ j / (2 * π) : ℝ) : UnitAddCircle)) =
      Complex.exp (Complex.I * (∑ j, k j * θ j : ℝ)) := by
  rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [AddCircle.fourier_coe_apply]
  congr 1
  have : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  push_cast
  field_simp

/-- On the line, the wave is `e^{iκt}` with `κ = ∑ k_j ω_j`, up to a constant factor. -/
lemma wave_line (k : d → ℤ) (t : ℝ) : mFourier k (line ω α t) =
    Complex.exp (Complex.I * (∑ j, k j * α j : ℝ)) *
      Complex.exp ((∑ j, k j * ω j : ℝ) * Complex.I * t) := by
  refine (wave_angles k fun j => ω j * t + α j).trans ?_
  rw [← Complex.exp_add]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- A wave with `k ≠ 0` has the value `-1` somewhere, so it is not constant. -/
lemma wave_not_constant {k : d → ℤ} (hk : k ≠ 0) : ∃ x, mFourier k x = -1 := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hk
  have hj' : (k j : ℂ) ≠ 0 := by exact_mod_cast hj
  refine ⟨_, (wave_angles k (Pi.single j (π / k j))).trans ?_⟩
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp), ← Complex.exp_pi_mul_I]
  congr 1
  simp only [Pi.single_eq_same]
  push_cast
  field_simp

/-! ### Step 2 -/

/-- If `∑ k_j ω_j = 0`, the line is not dense: a wave is constant on it. -/
lemma not_dense {k : d → ℤ} (hk : k ≠ 0) (rel : ∑ j, k j * ω j = 0) :
    ¬ Dense (range (line ω α)) := by
  intro h
  have same : (mFourier k : UnitAddTorus d → ℂ) = fun _ => mFourier k (line ω α 0) := by
    refine (mFourier k).continuous.ext_on h continuous_const ?_
    rintro _ ⟨t, rfl⟩
    simp only [wave_line, rel]
    simp
  obtain ⟨x, hx⟩ := wave_not_constant hk
  have a := congrFun same x
  have b := congrFun same 0
  rw [← b, hx] at a
  have : mFourier k (0 : UnitAddTorus d) = 1 := by simp [mFourier]
  rw [this] at a
  norm_num at a

/-! ### Step 3 -/

/-- The average on the torus, the integral for the invariant measure with total mass 1. -/
noncomputable def mean : Measure (UnitAddTorus d) := Measure.addHaarMeasure ⊤

instance : (mean (d := d)).IsAddHaarMeasure := by unfold mean; infer_instance

instance : IsProbabilityMeasure (mean (d := d)) :=
  ⟨Measure.addHaarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (UnitAddTorus d)))⟩

/-- The average of a wave with `k ≠ 0` on the torus is `0`, since the measure is invariant. -/
lemma mean_wave {k : d → ℤ} (hk : k ≠ 0) : ∫ x, mFourier k x ∂mean (d := d) = 0 := by
  obtain ⟨a, ha⟩ := wave_not_constant hk
  have shift : ∀ x, mFourier k (a + x) = -mFourier k x := by
    intro x
    have : mFourier k (a + x) = mFourier k a * mFourier k x := by
      simp [mFourier, Finset.prod_mul_distrib, AddCircle.fourier_apply, AddCircle.toCircle_add]
    rw [this, ha, neg_one_mul]
  have h := integral_add_left_eq_self (μ := mean (d := d)) (fun x => mFourier k x) a
  simp only [shift, integral_neg] at h
  have two : (2 : ℂ) * ∫ x, mFourier k x ∂mean (d := d) = 0 := by linear_combination -h
  exact (mul_eq_zero.mp two).resolve_left two_ne_zero

/-- The average over the time `[0, T]`. -/
noncomputable def average (ω α : d → ℝ) (f : UnitAddTorus d → ℂ) (T : ℝ) : ℂ :=
  (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, f (line ω α t)

/-- The claim of step 3: the averages over time tend to the average on the torus. -/
def Claim (ω α : d → ℝ) (f : UnitAddTorus d → ℂ) : Prop :=
  Tendsto (average ω α f) atTop (𝓝 (∫ x, f x ∂mean))

lemma claim_wave (free : ∀ k : d → ℤ, k ≠ 0 → ∑ j, k j * ω j ≠ 0) (k : d → ℤ) :
    Claim ω α (mFourier k) := by
  by_cases hk : k = 0
  · -- both sides are `1`
    subst hk
    have one : ∀ x : UnitAddTorus d, mFourier 0 x = 1 := fun x => by simp [mFourier]
    simp only [Claim, one, integral_const, probReal_univ, one_smul]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    have : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    simp [average, one, this]
  · -- the integral is `(e^{iκT} - 1)/(iκ)` up to a constant factor
    rw [Claim, mean_wave hk]
    set κ : ℝ := ∑ j, k j * ω j with hκ
    have κ0 : κ ≠ 0 := free k hk
    have c0 : (κ : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast κ0) Complex.I_ne_zero
    have bound : ∀ᶠ T : ℝ in atTop, ‖average ω α (mFourier k) T‖ ≤ 2 / |κ| / T := by
      filter_upwards [eventually_gt_atTop 0] with T hT
      simp only [average, wave_line, ← hκ]
      rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex c0]
      have n1 : ‖Complex.exp (Complex.I * (∑ j, k j * α j : ℝ))‖ = 1 := by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      have n2 : ‖Complex.exp (κ * Complex.I * T) - Complex.exp (κ * Complex.I * (0 : ℝ))‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        have : ∀ s : ℝ, ‖Complex.exp (κ * Complex.I * s)‖ = 1 := fun s => by
          rw [show (κ : ℂ) * Complex.I * s = ((κ * s : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        rw [this, this]
        norm_num
      rw [norm_mul, norm_mul, n1, one_mul, norm_div, norm_mul, Complex.norm_I, mul_one,
        norm_inv, Complex.norm_real, Complex.norm_real, norm_of_nonneg hT.le, norm_eq_abs,
        div_eq_inv_mul _ T]
      gcongr
    exact squeeze_zero_norm' bound (tendsto_const_nhds.div_atTop tendsto_id)

omit [Fintype d] in
lemma line_integrable (f : C(UnitAddTorus d, ℂ)) (T : ℝ) :
    IntervalIntegrable (fun t => f (line ω α t)) volume 0 T :=
  (f.continuous.comp line_continuous).intervalIntegrable _ _

lemma torus_integrable (f : C(UnitAddTorus d, ℂ)) : Integrable (fun x => f x) (mean (d := d)) :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- So the claim holds for finite sums of waves. -/
lemma claim_sum (free : ∀ k : d → ℤ, k ≠ 0 → ∑ j, k j * ω j ≠ 0) {f : C(UnitAddTorus d, ℂ)}
    (hf : f ∈ mFourierSubalgebra d) : Claim ω α f := by
  have hf' : f ∈ Submodule.span ℂ (range (mFourier (d := d))) := by
    rw [← mFourierSubalgebra_coe]
    exact hf
  clear hf
  induction hf' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    exact claim_wave free k
  | zero =>
    have e : average ω α (0 : C(UnitAddTorus d, ℂ)) = fun _ => 0 := by
      funext T
      simp [average]
    rw [Claim, e]
    simp
  | add x y _ _ hx hy =>
    have e : average ω α (x + y : C(UnitAddTorus d, ℂ)) =
        fun T => average ω α x T + average ω α y T := by
      funext T
      simp only [average, add_apply]
      rw [intervalIntegral.integral_add (line_integrable x T) (line_integrable y T), mul_add]
    rw [Claim, e]
    simp only [add_apply]
    rw [integral_add (torus_integrable x) (torus_integrable y)]
    exact hx.add hy
  | smul c x _ hx =>
    have e : average ω α (c • x : C(UnitAddTorus d, ℂ)) = fun T => c * average ω α x T := by
      funext T
      simp only [average, smul_apply, smul_eq_mul]
      rw [intervalIntegral.integral_const_mul]
      ring
    rw [Claim, e]
    simp only [smul_apply, smul_eq_mul]
    rw [integral_const_mul]
    exact hx.const_mul c

/-- By the theorem of Stone and Weierstrass the claim holds for all continuous functions. -/
lemma claim (free : ∀ k : d → ℤ, k ≠ 0 → ∑ j, k j * ω j ≠ 0) (f : C(UnitAddTorus d, ℂ)) :
    Claim ω α f := by
  rw [Claim, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g, hg, near⟩ := Arche.Lessons.CompactSpaces.StoneWeierstrass.complexApprox
    (mFourierSubalgebra d).toSubalgebra (fun k hk => star_mem (S := StarSubalgebra ℂ C(UnitAddTorus d, ℂ)) (s := mFourierSubalgebra d) hk)
    (fun x y hxy => by
      obtain ⟨_, ⟨k, hk, rfl⟩, ne⟩ := mFourierSubalgebra_separatesPoints hxy
      exact ⟨k, hk, ne⟩) f (show 0 < ε / 4 by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (claim_sum (α := α) free hg) (ε / 2) (by positivity)
  refine ⟨max N 1, fun T hT => ?_⟩
  have hT0 : 0 < T := one_pos.trans_le ((le_max_right _ _).trans hT)
  have a : ‖average ω α f T - average ω α g T‖ ≤ ε / 4 := by
    have e : average ω α f T - average ω α g T =
        (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, (f (line ω α t) - g (line ω α t)) := by
      rw [average, average, ← mul_sub, intervalIntegral.integral_sub (line_integrable f T)
        (line_integrable g T)]
    have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
      (f := fun t => f (line ω α t) - g (line ω α t)) (C := ε / 4) fun t _ => near _
    rw [e, norm_mul, norm_inv, Complex.norm_real, norm_of_nonneg hT0.le, inv_mul_le_iff₀ hT0]
    rwa [sub_zero, abs_of_pos hT0, mul_comm] at b
  have b : ‖(∫ x, g x ∂mean (d := d)) - ∫ x, f x ∂mean‖ ≤ ε / 4 := by
    rw [← integral_sub (torus_integrable g) (torus_integrable f)]
    have := norm_integral_le_of_norm_le_const (μ := mean (d := d)) (C := ε / 4)
      (f := fun x => g x - f x) (ae_of_all _ fun x => by rw [norm_sub_rev]; exact near x)
    simpa using this
  have c := hN T ((le_max_left _ _).trans hT)
  rw [dist_eq_norm] at c ⊢
  calc ‖average ω α f T - ∫ x, f x ∂mean‖
      = ‖(average ω α f T - average ω α g T) + (average ω α g T - ∫ x, g x ∂mean) +
          ((∫ x, g x ∂mean) - ∫ x, f x ∂mean)‖ := by congr 1; ring
    _ ≤ _ := norm_add₃_le
    _ < ε := by linarith

/-- If there is no relation, the line is dense, already for the times `t ≥ 0`. -/
lemma dense (free : ∀ k : d → ℤ, k ≠ 0 → ∑ j, k j * ω j ≠ 0) :
    Dense (line ω α '' Ici 0) := by
  rw [dense_iff_inter_open]
  intro W oW ⟨x₀, hx₀⟩
  by_contra missed
  have out : ∀ t ∈ Ici (0 : ℝ), line ω α t ∈ Wᶜ := fun t ht hW =>
    missed ⟨_, hW, mem_image_of_mem _ ht⟩
  have ne : (Wᶜ).Nonempty := ⟨_, out 0 self_mem_Ici⟩
  -- a continuous function that is positive exactly in `W`
  let b : UnitAddTorus d → ℝ := fun x => Metric.infDist x Wᶜ
  have cb : Continuous b := Metric.continuous_infDist_pt _
  have hb : ∀ x, 0 ≤ b x := fun x => Metric.infDist_nonneg
  let f : C(UnitAddTorus d, ℂ) := ⟨fun x => (b x : ℂ), Complex.continuous_ofReal.comp cb⟩
  -- the average over time is `0`
  have zero : average ω α f =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [eventually_ge_atTop 0] with T hT
    have : ∫ t in (0 : ℝ)..T, f (line ω α t) = ∫ t in (0 : ℝ)..T, (0 : ℂ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hT] at ht
      change ((b (line ω α t) : ℝ) : ℂ) = 0
      rw [show b (line ω α t) = 0 from Metric.infDist_zero_of_mem (out t ht.1),
        Complex.ofReal_zero]
    rw [average, this]
    simp
  have lim := (tendsto_congr' zero).mp (claim free f)
  -- the average on the torus is positive
  have eq : ∫ x, f x ∂mean (d := d) = 0 := (tendsto_nhds_unique tendsto_const_nhds lim).symm
  have eq' : ∫ x, b x ∂mean (d := d) = 0 := by
    have : ∫ x, f x ∂mean (d := d) = ((∫ x, b x ∂mean (d := d) : ℝ) : ℂ) := integral_ofReal
    rw [this] at eq
    exact_mod_cast eq
  have pos : 0 < ∫ x, b x ∂mean (d := d) := by
    refine cb.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (HasCompactSupport.of_compactSpace b) hb (x := x₀) ?_
    exact ((oW.isClosed_compl.notMem_iff_infDist_pos ne).mp (by simpa using hx₀)).ne'
  exact pos.ne' eq'

/-- The line is dense in the torus if and only if there is no relation. -/
theorem dense_iff : Dense (range (line ω α)) ↔ ¬ ∃ k : d → ℤ, k ≠ 0 ∧ ∑ j, k j * ω j = 0 := by
  constructor
  · rintro h ⟨k, hk, rel⟩
    exact not_dense hk rel h
  · intro h
    push Not at h
    exact (dense h).mono (image_subset_range _ _)

end Arche.Lessons.Mechanics.OscillatorTorus
