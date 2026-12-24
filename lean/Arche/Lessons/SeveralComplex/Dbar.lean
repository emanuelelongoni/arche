import Mathlib
import Arche.Lessons.SeveralComplex.Cauchy
import Arche.Lessons.SeveralComplex.Pompeiu
import Arche.Lessons.SeveralComplex.Shared

namespace Arche.Lessons.SeveralComplex.Dbar
noncomputable section
open MeasureTheory Complex Set Metric Function Filter
open scoped ContDiff Topology Real
open Arche.Lessons.SeveralComplex.Cauchy

variable {n : ℕ}

/-- The derivative ∂u/∂z̄ⱼ = ½(∂u/∂xⱼ + i ∂u/∂yⱼ) at z. -/
def dbar (j : Fin n) (u : Point n → ℂ) (z : Point n) : ℂ :=
  (fderiv ℝ u z (Pi.single j 1) + I * fderiv ℝ u z (Pi.single j I)) / 2

lemma slice_deriv {u : Point n → ℂ} {z : Point n} (hu : DifferentiableAt ℝ u z) (j : Fin n) :
    HasFDerivAt (fun t => u (update z j t))
      ((fderiv ℝ u z).comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => ℂ) j)) (z j) := by
  have h : HasFDerivAt u (fderiv ℝ u z) (update z j (z j)) := by
    rw [update_eq_self]; exact hu.hasFDerivAt
  have e : ContinuousLinearMap.single ℝ (fun _ : Fin n => ℂ) j =
      ContinuousLinearMap.pi (Pi.single j (ContinuousLinearMap.id ℝ ℂ)) := by
    refine ContinuousLinearMap.ext fun v => funext fun k => ?_
    by_cases e : k = j
    · subst e; simp
    · simp [e]
  rw [e]
  exact h.comp (z j) (hasFDerivAt_update (𝕜 := ℝ) z (z j))

/-- All derivatives ∂u/∂z̄ⱼ are 0 on an open set exactly if u is holomorphic there. -/
lemma holomorphic_iff {U : Set (Point n)} {u : Point n → ℂ}
    (hu : ∀ z ∈ U, DifferentiableAt ℝ u z) :
    (∀ z ∈ U, ∀ j, dbar j u z = 0) ↔ holomorphic U u := by
  have key (z) (hz : z ∈ U) (j) :
      dbar j u z = 0 ↔ DifferentiableAt ℂ (fun t => u (update z j t)) (z j) := by
    have s := slice_deriv (hu z hz) j
    rw [differentiableAt_complex_iff_differentiableAt_real, s.fderiv]
    simp only [s.differentiableAt, true_and, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.single_apply, smul_eq_mul, dbar]
    generalize fderiv ℝ u z (Pi.single j 1) = a
    generalize fderiv ℝ u z (Pi.single j I) = b
    constructor
    · intro h
      linear_combination (-2 * I) * h + b * I_sq
    · rintro rfl
      linear_combination a / 2 * I_sq
  refine ⟨fun h => ⟨fun z hz => (hu z hz).continuousAt.continuousWithinAt,
    fun z hz j => (key z hz j).mp (h z hz j)⟩, fun h z hz j => (key z hz j).mpr (h.2 z hz j)⟩

/-- The integral of step 2, with g(z₁-ζ,z₂,...) for the coordinate i in place of the first. -/
def solution (i : Fin n) (g : Point n → ℂ) (z : Point n) : ℂ :=
  (π : ℂ)⁻¹ * ∫ ζ : ℂ, ζ⁻¹ * g (z - Pi.single i ζ)

@[fun_prop] lemma continuous_single' (i : Fin n) :
    Continuous fun ζ : ℂ => (Pi.single i ζ : Point n) :=
  (ContinuousLinearMap.single ℝ (fun _ : Fin n => ℂ) i).continuous

lemma shift (z : Point n) (i : Fin n) (ζ : ℂ) :
    z - Pi.single i ζ = update z i (z i - ζ) := by
  ext k; by_cases e : k = i
  · subst e; simp
  · simp [e]

lemma support_bound {g : Point n → ℂ} (hc : HasCompactSupport g) :
    ∃ B : ℝ, 0 < B ∧ ∀ z, B ≤ ‖z‖ → z ∉ tsupport g := by
  obtain ⟨B, hB⟩ := (show IsCompact (tsupport g) from hc).isBounded.exists_norm_le
  refine ⟨max 1 (B+1), by positivity, fun z hz h => ?_⟩
  have := (le_max_right 1 (B+1)).trans (hz.trans (hB z h))
  linarith

/-- u is smooth. -/
lemma solution_smooth (i : Fin n) {g : Point n → ℂ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) : ContDiff ℝ ∞ (solution i g) := by
  have e : solution i g = fun z => (π : ℂ)⁻¹ * (convolution (fun ζ : ℂ => ζ⁻¹)
      (fun w => g (update z i w)) (ContinuousLinearMap.mul ℝ ℂ) volume) (z i) := by
    funext z
    simp only [solution, convolution_def, ContinuousLinearMap.mul_apply', shift]
  rw [e]
  apply contDiff_const.mul
  rw [← contDiffOn_univ]
  apply contDiffOn_convolution_right_with_param_comp (n := ⊤) (ContinuousLinearMap.mul ℝ ℂ)
    (v := fun z : Point n => z i) (g := fun z w => g (update z i w)) (f := fun ζ : ℂ => ζ⁻¹)
    (k := (fun x : Point n => x i) '' tsupport g) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) i).contDiff.contDiffOn isOpen_univ
    (IsCompact.image hc (continuous_apply i)) ?_ Pompeiu.kernel_local ?_
  · intro p x _ hx
    apply image_eq_zero_of_notMem_tsupport
    exact fun h => hx ⟨_, h, by simp⟩
  · apply ContDiff.contDiffOn
    refine hg.comp (contDiff_pi.mpr fun k => ?_)
    by_cases h : k = i
    · subst h; simpa using contDiff_snd
    · simp only [ne_eq, h, not_false_eq_true, update_of_ne]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) k).contDiff.comp
        contDiff_fst

/-- For y near z the integrand is 0 outside a fixed disc, on which 1/|ζ| is integrable. -/
lemma dominated {K : Set (Point n)} {B : ℝ} (far : ∀ z, B ≤ ‖z‖ → z ∉ K) {φ : Point n → ℂ}
    (h0 : ∀ z ∉ K, φ z = 0) {C : ℝ} (hC : ∀ z, ‖φ z‖ ≤ C) (i : Fin n) {y : Point n} {r : ℝ}
    (hy : ‖y‖ ≤ r) (ζ : ℂ) :
    ‖ζ⁻¹ * φ (y - Pi.single i ζ)‖ ≤ (closedBall (0:ℂ) (r + B)).indicator (fun ζ => C * ‖ζ⁻¹‖) ζ := by
  by_cases h : ζ ∈ closedBall (0:ℂ) (r + B)
  · rw [indicator_of_mem h, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  · rw [indicator_of_notMem h, h0 _ (far _ ?_), mul_zero, norm_zero]
    have h2 : r + B < ‖ζ‖ := by simpa using h
    have h3 : ‖(Pi.single i ζ : Point n)‖ = ‖ζ‖ := Pi.norm_single _
    have := norm_sub_norm_le (Pi.single i ζ : Point n) y
    rw [norm_sub_rev] at this
    linarith

lemma bound_integrable (C r : ℝ) :
    Integrable ((closedBall (0:ℂ) r).indicator fun ζ => C * ‖ζ⁻¹‖) :=
  (integrable_indicator_iff measurableSet_closedBall).mpr
    ((Pompeiu.kernel_integrable r).norm.const_mul C)

lemma integrand_measurable {φ : Point n → ℂ} (hφ : Continuous φ) (i : Fin n) (y : Point n) :
    AEStronglyMeasurable (fun ζ : ℂ => ζ⁻¹ * φ (y - Pi.single i ζ)) :=
  measurable_inv.aestronglyMeasurable.mul
    (hφ.comp (continuous_const.sub (continuous_single' i))).aestronglyMeasurable

/-- Differentiate under the integral, in the direction v. -/
lemma solution_deriv (i : Fin n) {g : Point n → ℂ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (z v : Point n) :
    fderiv ℝ (solution i g) z v =
        (π : ℂ)⁻¹ * ∫ ζ : ℂ, ζ⁻¹ * fderiv ℝ g (z - Pi.single i ζ) v ∧
      Integrable fun ζ : ℂ => ζ⁻¹ * fderiv ℝ g (z - Pi.single i ζ) v := by
  obtain ⟨B, hB, far⟩ := support_bound hc
  have cg := hg.continuous
  let D := fun y => fderiv ℝ g y v
  have cD : Continuous D := (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨C, hC⟩ := cD.bounded_above_of_compact_support (hc.fderiv_apply ℝ v)
  obtain ⟨C₀, hC₀⟩ := cg.bounded_above_of_compact_support hc
  have g0 (y) (hy : y ∉ tsupport g) : g y = 0 := image_eq_zero_of_notMem_tsupport hy
  have D0 (y) (hy : y ∉ tsupport g) : D y = 0 := by
    have : fderiv ℝ g y = 0 := image_eq_zero_of_notMem_tsupport
      fun hm => hy (tsupport_fderiv_subset ℝ hm)
    simp [D, this]
  let p := fun t : ℝ => z + t • v
  have hp (t : ℝ) (ht : t ∈ ball (0:ℝ) 1) : ‖p t‖ ≤ ‖z‖ + ‖v‖ := by
    have h1 : ‖t‖ ≤ 1 := by simpa using (mem_ball.mp ht).le
    have h2 : ‖z + t • v‖ ≤ ‖z‖ + ‖t • v‖ := norm_add_le _ _
    have h3 : ‖t • v‖ = ‖t‖ * ‖v‖ := norm_smul _ _
    have := mul_le_mul_of_nonneg_right h1 (norm_nonneg v)
    change ‖z + t • v‖ ≤ _
    linarith
  have p0 : p 0 = z := by simp [p]
  let F := fun (t : ℝ) (ζ : ℂ) => ζ⁻¹ * g (p t - Pi.single i ζ)
  let F' := fun (t : ℝ) (ζ : ℂ) => ζ⁻¹ * D (p t - Pi.single i ζ)
  have mF (t : ℝ) : AEStronglyMeasurable (F t) := integrand_measurable cg i (p t)
  have mF' : AEStronglyMeasurable (F' 0) := integrand_measurable cD i (p 0)
  have iF : Integrable (F 0) := (bound_integrable C₀ (‖z‖ + ‖v‖ + B)).mono' (mF 0)
    (ae_of_all _ fun ζ => dominated far g0 hC₀ i (hp 0 (mem_ball_self one_pos)) ζ)
  have bF' (ζ : ℂ) (t : ℝ) (ht : t ∈ ball (0:ℝ) 1) : ‖F' t ζ‖ ≤
      (closedBall (0:ℂ) (‖z‖ + ‖v‖ + B)).indicator (fun ζ => C * ‖ζ⁻¹‖) ζ :=
    dominated far D0 hC i (hp t ht) ζ
  have dF (ζ : ℂ) (t : ℝ) : HasDerivAt (fun t => F t ζ) (F' t ζ) t := by
    have l : HasDerivAt (fun t => p t - Pi.single i ζ) v t := by
      simpa [p] using (((hasDerivAt_id t).smul_const v).const_add z).sub_const (Pi.single i ζ)
    have dg : HasFDerivAt g (fderiv ℝ g (p t - Pi.single i ζ)) (p t - Pi.single i ζ) :=
      (hg.differentiable (by simp) _).hasFDerivAt
    exact (dg.comp_hasDerivAt t l).const_mul ζ⁻¹
  have K : Integrable (F' 0) ∧ HasDerivAt (fun t => ∫ ζ : ℂ, F t ζ) (∫ ζ : ℂ, F' 0 ζ) 0 :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds (0:ℝ) one_pos)
      (Eventually.of_forall mF) iF mF' (ae_of_all _ bF')
      (bound_integrable C (‖z‖ + ‖v‖ + B)) (ae_of_all _ fun ζ t _ => dF ζ t)
  simp only [F, F'] at K
  rw [p0] at K
  have goal : fderiv ℝ (solution i g) z v = (π : ℂ)⁻¹ * ∫ ζ : ℂ, ζ⁻¹ * D (z - Pi.single i ζ) := by
    have l : HasDerivAt p v 0 := by
      simpa [p] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add z
    have d := ((solution_smooth i hg hc).differentiable (by simp) (p 0)).hasFDerivAt.comp_hasDerivAt
      0 l
    have k : HasDerivAt (solution i g ∘ p)
        ((π : ℂ)⁻¹ * ∫ ζ : ℂ, ζ⁻¹ * D (z - Pi.single i ζ)) 0 := K.2.const_mul _
    rw [p0] at d
    exact d.unique k
  exact ⟨goal, K.1⟩

/-- ana.several-complex.dbar.proof, step 2: all equations, by the assumption on the derivatives
and step 1 in the variable zᵢ. -/
lemma solution_equation {g : Fin n → Point n → ℂ} (hg : ∀ j, ContDiff ℝ ∞ (g j))
    (hc : ∀ j, HasCompactSupport (g j)) (compat : ∀ j k z, dbar k (g j) z = dbar j (g k) z)
    (i j : Fin n) (z : Point n) : dbar j (solution i (g i)) z = g j z := by
  obtain ⟨e1, i1⟩ := solution_deriv i (hg i) (hc i) z (Pi.single j 1)
  obtain ⟨e2, i2⟩ := solution_deriv i (hg i) (hc i) z (Pi.single j I)
  have under : dbar j (solution i (g i)) z =
      (π : ℂ)⁻¹ * ∫ ζ : ℂ, ζ⁻¹ * dbar j (g i) (z - Pi.single i ζ) := by
    have s (ζ : ℂ) : ζ⁻¹ * dbar j (g i) (z - Pi.single i ζ) =
        (ζ⁻¹ * fderiv ℝ (g i) (z - Pi.single i ζ) (Pi.single j 1) +
          I * (ζ⁻¹ * fderiv ℝ (g i) (z - Pi.single i ζ) (Pi.single j I))) / 2 := by
      simp only [dbar]; ring
    simp only [s]
    rw [integral_div, integral_add i1 (i2.const_mul I), integral_const_mul, dbar, e1, e2]
    ring
  rw [under]
  simp only [compat i j]
  -- step 1 for the function zᵢ ↦ gⱼ(z)
  let h := fun w : ℂ => g j (update z i w)
  have smooth : ContDiff ℝ 1 h := ((hg j).of_le (by simp)).comp (contDiff_update 1 z i)
  have cpt : HasCompactSupport h := by
    refine HasCompactSupport.intro (IsCompact.image (hc j) (continuous_apply i)) fun w hw => ?_
    change g j (update z i w) = 0
    apply image_eq_zero_of_notMem_tsupport
    exact fun hm => hw ⟨_, hm, by simp⟩
  have H := Pompeiu.pompeiu smooth cpt (z i)
  simp only [h, update_eq_self] at H
  rw [H]
  congr 2
  funext ζ
  congr 1
  have s := slice_deriv ((hg j).differentiable (by simp) (z - Pi.single i ζ)) i
  have e : (fun t => g j (update (z - Pi.single i ζ) i t)) = h := by
    funext t; simp only [shift, update_idem, h]
  have e' : (z - Pi.single i ζ : Point n) i = z i - ζ := by simp
  rw [e, e'] at s
  simp only [dbar, Pompeiu.dbar]
  change _ = (fderiv ℝ h _ 1 + I * fderiv ℝ h _ I) / 2
  rw [s.fderiv]
  simp

/-- ana.several-complex.dbar.proof, step 3: u is 0 where another variable is large, and hence
outside a ball. -/
lemma solution_support {g : Fin n → Point n → ℂ} (hg : ∀ j, ContDiff ℝ ∞ (g j))
    (hc : ∀ j, HasCompactSupport (g j)) (compat : ∀ j k z, dbar k (g j) z = dbar j (g k) z)
    {i l : Fin n} (ne : l ≠ i) : HasCompactSupport (solution i (g i)) := by
  choose B pB far using fun j => support_bound (hc j)
  let R := ∑ j, B j
  have hR (j) : B j ≤ R := Finset.single_le_sum (fun j _ => (pB j).le) (Finset.mem_univ j)
  have R0 : 0 < R := (pB i).trans_le (hR i)
  have smooth := solution_smooth i (hg i) (hc i)
  let O := {z : Point n | ‖z‖ ∈ Ioi R}
  have oO : IsOpen O := isOpen_Ioi.preimage continuous_norm
  have cO : IsConnected O := Shared.radial_connected (Shared.rank_pi (Fin.pos i))
    isConnected_Ioi fun _ h => R0.trans h
  have holo : holomorphic O (solution i (g i)) :=
    (holomorphic_iff fun z _ => smooth.differentiable (by simp) z).mp fun z hz j => by
      rw [solution_equation hg hc compat]
      exact image_eq_zero_of_notMem_tsupport (far j z ((hR j).trans (mem_Ioi.mp hz).le))
  let W := {z : Point n | R < ‖z l‖}
  have oW : IsOpen W := isOpen_lt continuous_const (by fun_prop)
  have WO : W ⊆ O := fun z hz => lt_of_lt_of_le hz (norm_le_pi_norm z l)
  have nW : W.Nonempty := ⟨fun _ => ((R + 1 : ℝ) : ℂ), by
    change R < ‖((R + 1 : ℝ) : ℂ)‖
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith⟩
  have zero : EqOn (solution i (g i)) 0 W := by
    intro z hz
    have v (ζ : ℂ) : g i (z - Pi.single i ζ) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      apply far i
      have := norm_le_pi_norm (z - Pi.single i ζ) l
      simp only [Pi.sub_apply, Pi.single_eq_of_ne ne, sub_zero] at this
      exact (hR i).trans ((le_of_lt hz).trans this)
    simp [solution, v]
  have all := zeros oO cO holo oW nW WO zero
  exact HasCompactSupport.intro (isCompact_closedBall (0 : Point n) R) fun z hz =>
    all (show R < ‖z‖ by simpa using hz)

/-! ### Step 4 -/

lemma partial_integrable {u : Point n → ℂ} (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (v : Point n) : Integrable (fun z => fderiv ℝ u z v) := by
  have h := hu.continuous_fderiv (by simp)
  exact (h.clm_apply continuous_const).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v)

lemma partial_zero {u : Point n → ℂ} (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (v : Point n) : (∫ z, fderiv ℝ u z v) = 0 := by
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ : Point n => (1 : ℂ)) (g := u) (v := v)
    (by simp) (by simpa using partial_integrable hu hc v)
    (by simpa using hu.continuous.integrable_of_hasCompactSupport (μ := volume) hc)
    (fun _ _ => differentiableAt_const _) (fun z _ => hu.differentiable (by simp) z)
  simpa using h

/-- The integral of ∂u/∂z̄ⱼ is 0: integrate over xⱼ and over yⱼ. -/
theorem obstruction {u : Point n → ℂ} (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (j : Fin n) : (∫ z, dbar j u z) = 0 := by
  unfold dbar
  rw [integral_div, integral_add (partial_integrable hu hc _)
    ((partial_integrable hu hc _).const_mul I), integral_const_mul,
    partial_zero hu hc, partial_zero hu hc]
  simp

/-- ana.several-complex.dbar.proof, step 4: for n = 1 there is a g without a solution. -/
theorem counterexample : ∃ g : Point 1 → ℂ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
    ¬ ∃ u : Point 1 → ℂ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ dbar 0 u = g := by
  let b : ContDiffBump (0 : Point 1) := ⟨1, 2, by norm_num, by norm_num⟩
  let g := fun z => (b.normed volume z : ℂ)
  have mass : (∫ z, g z) = 1 := by
    unfold g
    rw [integral_complex_ofReal, b.integral_normed, ofReal_one]
  refine ⟨g, Complex.ofRealCLM.contDiff.comp b.contDiff_normed,
    b.hasCompactSupport_normed.comp_left Complex.ofReal_zero, ?_⟩
  rintro ⟨u, hu, hc, he⟩
  rw [← he, obstruction hu hc] at mass
  exact zero_ne_one mass

/-- The solution of the equations for n ≥ 2. -/
theorem solve (hn : 2 ≤ n) {g : Fin n → Point n → ℂ} (hg : ∀ j, ContDiff ℝ ∞ (g j))
    (hc : ∀ j, HasCompactSupport (g j)) (compat : ∀ j k z, dbar k (g j) z = dbar j (g k) z) :
    ∃ u : Point n → ℂ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ ∀ j z, dbar j u z = g j z := by
  let i : Fin n := ⟨0, by omega⟩
  have ne : (⟨1, by omega⟩ : Fin n) ≠ i := by simp [i]
  exact ⟨solution i (g i), solution_smooth i (hg i) (hc i), solution_support hg hc compat ne,
    fun j z => solution_equation hg hc compat i j z⟩

/-- ana.several-complex.dbar.proof: the derivatives of a smooth function are all 0 exactly if it
is holomorphic; the equations with compact support for n ≥ 2; no solution in general for n = 1,
where the integral of g must be 0. -/
theorem equations :
    (∀ (n : ℕ) (u : Point n → ℂ), ContDiff ℝ ∞ u →
      ((∀ j z, dbar j u z = 0) ↔ holomorphic univ u)) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ g : Fin n → Point n → ℂ, (∀ j, ContDiff ℝ ∞ (g j)) →
      (∀ j, HasCompactSupport (g j)) → (∀ j k z, dbar k (g j) z = dbar j (g k) z) →
      ∃ u : Point n → ℂ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ ∀ j z, dbar j u z = g j z) ∧
    (∀ g u : Point 1 → ℂ, ContDiff ℝ ∞ u → HasCompactSupport u → dbar 0 u = g →
      ∫ z, g z = 0) ∧
    ∃ g : Point 1 → ℂ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ¬ ∃ u : Point 1 → ℂ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ dbar 0 u = g := by
  refine ⟨fun n u hu => ?_, fun n hn g hg hc co => solve hn hg hc co, ?_, counterexample⟩
  · rw [← holomorphic_iff (U := univ) fun z _ => hu.differentiable (by simp) z]
    exact ⟨fun h z _ j => h j z, fun h j z => h z (mem_univ z) j⟩
  · rintro g u hu hc rfl
    exact obstruction hu hc 0

end
end Arche.Lessons.SeveralComplex.Dbar
