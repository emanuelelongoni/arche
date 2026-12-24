import Arche.Lessons.GaussianVectors.Poincare

/-!
Gaussian concentration by the covariance of a function with its own exponential.
-/

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped Gradient RealInnerProductSpace

namespace Arche.Lessons.GaussianVectors.ConcentrationCovariance

open SharedAnalysis

variable {n : ℕ}

/-- The derivative of the exponential mean of a bounded function. -/
lemma meanDeriv {f : E n → ℝ} (hf : Continuous f) {K : ℝ} (bf : ∀ x, |f x| ≤ K) (t : ℝ) :
    HasDerivAt (fun t => ∫ x, rexp (t * f x) ∂(gauss n))
      (∫ x, f x * rexp (t * f x) ∂(gauss n)) t := by
  have K0 := (abs_nonneg _).trans (bf 0)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t one_pos)
    (F := fun t x => rexp (t * f x)) (F' := fun t x => f x * rexp (t * f x))
    (bound := fun _ => K * rexp ((|t| + 1) * K)) (Eventually.of_forall fun s => ?_) ?_ ?_
    (ae_of_all _ fun x s hs => ?_) (integrable_const _) (ae_of_all _ fun x s _ => ?_)).2
  · exact (by fun_prop : Continuous fun x => rexp (s * f x)).aestronglyMeasurable
  · refine (integrable_const (rexp (|t| * K))).mono'
      (by fun_prop : Continuous fun x => rexp (t * f x)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (exp_nonneg _)]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul]; gcongr; exact bf x
  · exact (by fun_prop : Continuous fun x => f x * rexp (t * f x)).aestronglyMeasurable
  · rw [norm_mul, Real.norm_of_nonneg (exp_nonneg _)]
    have : |s| ≤ |t| + 1 := by
      have h1 : |s - t| < 1 := by simpa [Real.dist_eq] using hs
      have := abs_sub_abs_le_abs_sub s t
      linarith
    refine mul_le_mul (bf x) (Real.exp_le_exp.2 ?_) (exp_nonneg _) K0
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul this (bf x) (abs_nonneg _) (by positivity)
  · have := ((hasDerivAt_id s).mul_const (f x)).exp
    exact this.congr_deriv (by simp [mul_comm])

/-- Step 1 for a function with mean `0` and `λ ≥ 0`. -/
lemma centred {f : E n → ℝ} {L K : ℝ} (hL : 0 < L) (hf : ContDiff ℝ 1 f) (bf : ∀ x, |f x| ≤ K)
    (h : Lip L f) (m0 : ∫ x, f x ∂(gauss n) = 0) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, rexp (t * f x) ∂(gauss n) ≤ rexp (t^2 * L^2 / 2) := by
  have K0 := (abs_nonneg _).trans (bf 0)
  have fc := hf.continuous
  let ψ : ℝ → ℝ := fun t => ∫ x, rexp (t * f x) ∂(gauss n)
  have eb {s : ℝ} (hs : 0 ≤ s) (x) : rexp (s * f x) ≤ rexp (s * K) :=
    Real.exp_le_exp.2 (by gcongr; exact (le_abs_self _).trans (bf x))
  -- the derivative is a covariance, and the covariance formula bounds it
  have grow {s : ℝ} (hs : 0 ≤ s) : ∫ x, f x * rexp (s * f x) ∂(gauss n) ≤ s * L^2 * ψ s := by
    let g : E n → ℝ := fun x => rexp (s * f x)
    have gC : ContDiff ℝ 1 g := (contDiff_const.mul hf).exp
    have gd (x : E n) : ∇ g x = (s * g x) • ∇ f x := by
      refine HasGradientAt.gradient ?_
      rw [hasGradientAt_iff_hasFDerivAt]
      have h1 := (((hf.differentiable one_ne_zero) x).hasFDerivAt.const_mul s).exp
      refine HasFDerivAt.congr_fderiv h1 ?_
      rw [map_smul, toDual_gradient, smul_smul, mul_comm]
    have gb (x : E n) : g x ≤ rexp (s * K) := eb hs x
    have g0 (x : E n) : 0 ≤ g x := exp_nonneg _
    set C := K + rexp (s*K) + L + s * rexp (s*K) * L with hC
    have c1 : 0 ≤ s * rexp (s*K) * L := by positivity
    have c2 := exp_nonneg (s*K)
    have b1 : ∀ x, |f x| ≤ C := fun x => (bf x).trans (by linarith)
    have b2 : ∀ x, |g x| ≤ C := fun x => by rw [abs_of_nonneg (g0 x)]; linarith [gb x]
    have b3 : ∀ x, ‖∇ f x‖ ≤ C := fun x => (h.grad hL x).trans (by linarith)
    have b4 : ∀ x, ‖∇ g x‖ ≤ C := fun x => by
      rw [gd, norm_smul, Real.norm_of_nonneg (mul_nonneg hs (g0 x))]
      have : s * g x * ‖∇ f x‖ ≤ s * rexp (s*K) * L := by
        gcongr
        · exact gb x
        · exact h.grad hL x
      linarith
    have cov := Poincare.formula hf gC b1 b2 b3 b4
    rw [m0, zero_mul, sub_zero] at cov
    change ∫ x, f x * g x ∂(gauss n) ≤ _
    rw [cov]
    have each (τ : ℝ) (hτ : τ ∈ Icc (0:ℝ) 1) : Poincare.D f g τ ≤ s * L^2 * ψ s := by
      have gi : Integrable (fun p : E n × E n => g (Poincare.U τ p))
          ((gauss n).prod (gauss n)) :=
        (integrable_const (rexp (s*K))).mono'
          (gC.continuous.comp (Poincare.contU τ)).aestronglyMeasurable
          (ae_of_all _ fun p => by rw [Real.norm_of_nonneg (g0 _)]; exact gb _)
      calc Poincare.D f g τ
          ≤ ∫ p, s * L^2 * g (Poincare.U τ p) ∂((gauss n).prod (gauss n)) := by
            refine integral_mono ?_ (gi.const_mul _) fun p => ?_
            · exact (integrable_const (C * C)).mono' (((gradCont hf).comp continuous_fst).inner
                ((gradCont gC).comp (Poincare.contU τ))).aestronglyMeasurable
                (ae_of_all _ fun p => (norm_inner_le_norm _ _).trans
                  (mul_le_mul (b3 _) (b4 _) (norm_nonneg _) ((norm_nonneg _).trans (b3 0))))
            · simp only [gd, inner_smul_right]
              have l1 : ⟪∇ f p.1, ∇ f (Poincare.U τ p)⟫ ≤ L * L :=
                (real_inner_le_norm _ _).trans (mul_le_mul (h.grad hL _) (h.grad hL _)
                  (norm_nonneg _) hL.le)
              calc _ ≤ s * g (Poincare.U τ p) * (L * L) :=
                    mul_le_mul_of_nonneg_left l1 (mul_nonneg hs (g0 _))
                _ = _ := by ring
        _ = s * L^2 * ψ s := by
            rw [integral_const_mul, Poincare.intU hτ gC.continuous]
    calc ∫ τ in (0:ℝ)..1, Poincare.D f g τ ≤ ∫ τ in (0:ℝ)..1, s * L^2 * ψ s :=
          intervalIntegral.integral_mono_on zero_le_one
            ((Poincare.contD hf gC b3 b4).intervalIntegrable _ _) (by simp) each
      _ = _ := by simp
  -- so `ψ(λ) exp(-λ²L²/2)` does not increase
  have dq (s : ℝ) : HasDerivAt (fun s => ψ s * rexp (-(s^2 * L^2 / 2)))
      ((∫ x, f x * rexp (s * f x) ∂(gauss n) - s * L^2 * ψ s) * rexp (-(s^2 * L^2 / 2))) s := by
    have e : HasDerivAt (fun s : ℝ => rexp (-(s^2 * L^2 / 2))) _ s :=
      (((hasDerivAt_pow 2 s).mul_const (L^2)).div_const 2).neg.exp
    refine ((meanDeriv fc bf s).mul e).congr_deriv ?_
    simp only [ψ, Pi.neg_apply]
    push_cast; ring
  have anti : AntitoneOn (fun s => ψ s * rexp (-(s^2 * L^2 / 2))) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s _ => (dq s).continuousAt.continuousWithinAt)
      (fun s _ => (dq s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [interior_Ici] at hs
    rw [(dq s).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (grow (le_of_lt hs))) (exp_nonneg _)
  have := anti (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  simp only [ψ] at this
  simp at this
  rwa [Real.exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)] at this

/-- Step 1: smooth bounded functions and all real `λ`. -/
lemma smooth {L : ℝ} (hL : 0 < L) (t : ℝ) (f : E n → ℝ) (hf : ContDiff ℝ 1 f)
    (hb : ∃ K, ∀ x, |f x| ≤ K) (h : Lip L f) : Bound L t f := by
  obtain ⟨K, bf⟩ := hb
  have fi := h.int hL
  -- the claim for `λ ≥ 0`, after the mean is subtracted
  have main {f : E n → ℝ} (hf : ContDiff ℝ 1 f) (bf : ∀ x, |f x| ≤ K) (h : Lip L f) {t : ℝ}
      (ht : 0 ≤ t) : Bound L t f := by
    set m := ∫ x, f x ∂(gauss n) with hm
    have c := centred (f := fun x => f x - m) (K := K + |m|) hL (hf.sub contDiff_const)
      (fun x => (abs_sub _ _).trans (by gcongr; exact bf x)) (fun x y => by simpa using h x y)
      (by rw [integral_sub (h.int hL) (integrable_const _)]; simp [hm]) ht
    have e (x : E n) : rexp (t * f x) = rexp (t * m) * rexp (t * (f x - m)) := by
      rw [← Real.exp_add]; ring_nf
    unfold Bound
    simp_rw [e]
    rw [integral_const_mul, Real.exp_add]
    gcongr
  rcases le_total 0 t with ht | ht
  · exact main hf bf h ht
  · have := main (f := fun x => -f x) hf.neg (fun x => by rw [abs_neg]; exact bf x)
      (fun x y => by rw [← abs_neg]; simpa [neg_sub, add_comm, sub_eq_add_neg] using h x y)
      (neg_nonneg.2 ht)
    unfold Bound at this ⊢
    simpa [integral_neg] using this

/-- `prob.gaussian.concentration.proof-by-covariance`. A Lipschitz function of a standard
Gaussian vector is integrable, and satisfies the bound (a) on its exponential mean for all real
`λ` and the tail bound (b) for all `r ≥ 0`. For a coordinate function and `L = 1` there is
equality in (a), so the constant `1/2` in the exponent is the best one. -/
theorem concentration {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → E n} (hZ : HasLaw Z (gauss n) P) :
    (∀ (L : ℝ), 0 < L → ∀ f : E n → ℝ, (∀ x y, |f x - f y| ≤ L * ‖x - y‖) →
      Integrable (fun ω => f (Z ω)) P ∧
      (∀ t : ℝ, Integrable (fun ω => rexp (t * (f (Z ω) - ∫ ω, f (Z ω) ∂P))) P ∧
        ∫ ω, rexp (t * (f (Z ω) - ∫ ω, f (Z ω) ∂P)) ∂P ≤ rexp (t^2 * L^2 / 2)) ∧
      ∀ r : ℝ, 0 ≤ r →
        P.real {ω | r ≤ f (Z ω) - ∫ ω, f (Z ω) ∂P} ≤ rexp (-r^2 / (2 * L^2))) ∧
    ∀ i : Fin n, (∀ x y : E n, |x i - y i| ≤ 1 * ‖x - y‖) ∧
      (∀ t : ℝ, ∫ ω, rexp (t * (Z ω i - ∫ ω, Z ω i ∂P)) ∂P = rexp (t^2 * 1^2 / 2)) ∧
      ∀ c : ℝ, (∀ f : E n → ℝ, (∀ x y, |f x - f y| ≤ 1 * ‖x - y‖) → ∀ t : ℝ,
        ∫ ω, rexp (t * (f (Z ω) - ∫ ω, f (Z ω) ∂P)) ∂P ≤ rexp (c * t^2 * 1^2)) → 1/2 ≤ c :=
  ⟨fun _ hL _ h => conclude hL hZ h fun t => fromBounded hL
    (fun _ _ bf h => fromSmooth hL (smooth hL t) bf h) h, fun i => exact hZ i⟩

end Arche.Lessons.GaussianVectors.ConcentrationCovariance
