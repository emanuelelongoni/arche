import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-!
Auxiliary steps for the Gaussian inequalities: the standard vector in Euclidean space,
integration by parts in one coordinate, rotations of a pair, and a cut-off.
-/

open MeasureTheory ProbabilityTheory Real Filter Set Topology WithLp
open scoped Gradient RealInnerProductSpace ENNReal NNReal

namespace Arche.Lessons.GaussianVectors.SharedAnalysis

/-- Euclidean space of dimension `n`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The law of a standard Gaussian vector in `ℝⁿ`: independent coordinates, each with the
density `exp (-x²/2) / √(2π)`. -/
noncomputable def gauss (n : ℕ) : Measure (E n) :=
  (Measure.pi fun _ : Fin n => gaussianReal 0 1).map (toLp 2)

variable {n : ℕ}

lemma gauss_eq : gauss n = stdGaussian (E n) := map_pi_eq_stdGaussian

instance : IsProbabilityMeasure (gauss n) := by rw [gauss_eq]; infer_instance
instance : IsGaussian (gauss n) := by rw [gauss_eq]; infer_instance

lemma normInt : Integrable (fun x : E n => ‖x‖) (gauss n) := IsGaussian.integrable_id.norm

lemma normSqInt : Integrable (fun x : E n => ‖x‖^2) (gauss n) :=
  (IsGaussian.memLp_two_id (μ := gauss n)).integrable_norm_pow (by simp)

lemma normGrad (g : E n → ℝ) (x : E n) : ‖∇ g x‖ = ‖fderiv ℝ g x‖ := by simp [gradient]

lemma gradCont {g : E n → ℝ} (hg : ContDiff ℝ 1 g) : Continuous (∇ g) :=
  (InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp (hg.continuous_fderiv one_ne_zero)

/-! ### Integration by parts -/

/-- A function on the line with a bounded derivative grows at most linearly. -/
lemma growth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : V → ℝ} {C : ℝ}
    (hk : Differentiable ℝ k) (hb : ∀ x, ‖fderiv ℝ k x‖ ≤ C) (x : V) :
    |k x| ≤ |k 0| + C * ‖x‖ := by
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := k) (s := univ) (C := C)
    (fun x _ => hk x) (fun x _ => hb x) convex_univ (mem_univ 0) (mem_univ x)
  rw [sub_zero, Real.norm_eq_abs] at this
  have h2 := abs_sub_abs_le_abs_sub (k x) (k 0)
  linarith

lemma pdf_deriv (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-(x * gaussianPDFReal 0 1 x)) x := by
  have : gaussianPDFReal 0 1 = fun x => (√(2*π))⁻¹ * rexp (-x^2/2) := by
    ext y; simp [gaussianPDFReal]
  rw [this]
  have h := (((hasDerivAt_pow 2 x).neg.div_const 2).exp).const_mul (√(2*π))⁻¹
  convert h using 1
  simp; ring

lemma toVol {g : ℝ → ℝ} (h : Integrable g (gaussianReal 0 1)) :
    Integrable (fun x => g x * gaussianPDFReal 0 1 x) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero] at h
  have := (integrable_withDensity_iff (measurable_gaussianPDF 0 1)
    (ae_of_all _ fun x => gaussianPDF_lt_top)).1 h
  simpa [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 _)] using this

lemma ofVol (g : ℝ → ℝ) :
    ∫ x, g x ∂(gaussianReal 0 1) = ∫ x, g x * gaussianPDFReal 0 1 x := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp [mul_comm]

/-- Integration by parts on the line for the standard normal law. -/
lemma line {k k' : ℝ → ℝ} {C : ℝ} (hk : ∀ x, HasDerivAt k (k' x) x) (hc : Continuous k')
    (hb : ∀ x, |k' x| ≤ C) :
    ∫ x, x * k x ∂(gaussianReal 0 1) = ∫ x, k' x ∂(gaussianReal 0 1) := by
  have kc : Continuous k := continuous_iff_continuousAt.2 fun x => (hk x).continuousAt
  have gr : ∀ x, |k x| ≤ |k 0| + C * |x| := by
    refine growth (fun x => (hk x).differentiableAt) fun x => ?_
    rw [← norm_deriv_eq_norm_fderiv, (hk x).deriv]; exact hb x
  have i1 : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).norm
  have i2 : Integrable (fun x : ℝ => x^2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have ik : Integrable k (gaussianReal 0 1) :=
    ((integrable_const |k 0|).add (i1.const_mul C)).mono' kc.aestronglyMeasurable
      (ae_of_all _ gr)
  have ixk : Integrable (fun x => x * k x) (gaussianReal 0 1) := by
    refine ((i1.const_mul |k 0|).add (i2.const_mul C)).mono'
      (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [norm_mul]
    calc |x| * |k x| ≤ |x| * (|k 0| + C * |x|) := by gcongr; exact gr x
      _ = _ := by simp only [Pi.add_apply]; rw [← sq_abs x]; ring
  have ik' : Integrable k' (gaussianReal 0 1) :=
    (integrable_const C).mono' hc.aestronglyMeasurable (ae_of_all _ hb)
  rw [ofVol, ofVol]
  have := integral_mul_deriv_eq_deriv_mul_of_integrable (u := k) (v := gaussianPDFReal 0 1)
    (fun x _ => hk x) (fun x _ => pdf_deriv x)
    ((toVol ixk).neg.congr (ae_of_all _ fun x => by simp only [Pi.neg_apply, Pi.mul_apply]; ring))
    (toVol ik') (toVol ik)
  rw [← neg_inj, ← this, ← integral_neg]
  congr with x; ring

lemma piSq : Integrable (fun z : Fin n → ℝ => ‖toLp 2 z‖^2)
    (Measure.pi fun _ : Fin n => gaussianReal 0 1) :=
  (integrable_map_measure (g := fun x : E n => ‖x‖^2) (f := toLp 2) (by fun_prop) (by fun_prop)).1
    (normSqInt (n := n))

lemma piNorm : Integrable (fun z : Fin n → ℝ => ‖toLp 2 z‖)
    (Measure.pi fun _ : Fin n => gaussianReal 0 1) :=
  (integrable_map_measure (g := fun x : E n => ‖x‖) (f := toLp 2) (by fun_prop) (by fun_prop)).1
    (normInt (n := n))

lemma supLe (z : Fin n → ℝ) : ‖z‖ ≤ ‖toLp 2 z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => PiLp.norm_apply_le (toLp 2 z) i

/-- Integration by parts in the coordinate `l` of a vector with independent standard
coordinates. -/
lemma coord {k : (Fin n → ℝ) → ℝ} (hk : ContDiff ℝ 1 k) {C : ℝ}
    (hb : ∀ z, ‖fderiv ℝ k z‖ ≤ C) (l : Fin n) :
    ∫ z, z l * k z ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)
      = ∫ z, fderiv ℝ k z (Pi.single l 1) ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
  obtain _ | m := n
  · exact l.elim0
  have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => gaussianReal 0 1) l).symm
  have gr := growth (hk.differentiable one_ne_zero) hb
  have dc : Continuous (fun z => fderiv ℝ k z (Pi.single l 1)) :=
    (hk.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have db : ∀ z, |fderiv ℝ k z (Pi.single l 1)| ≤ C := fun z => by
    have := (fderiv ℝ k z).le_of_opNorm_le (hb z) (Pi.single l 1)
    simpa [Pi.norm_single] using this
  have int1 : Integrable (fun z : Fin (m+1) → ℝ => z l * k z)
      (Measure.pi fun _ : Fin (m+1) => gaussianReal 0 1) := by
    refine ((piNorm.const_mul |k 0|).add (piSq.const_mul C)).mono'
      ((continuous_apply l).mul hk.continuous).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [norm_mul]
    calc ‖z l‖ * ‖k z‖ ≤ ‖toLp 2 z‖ * (|k 0| + C * ‖toLp 2 z‖) := by
          have C0 : 0 ≤ C := (norm_nonneg _).trans (hb 0)
          have := supLe z
          gcongr
          · exact (norm_le_pi_norm z l).trans this
          · exact (gr z).trans (by gcongr)
      _ = _ := by simp only [Pi.add_apply]; ring
  have int2 : Integrable (fun z => fderiv ℝ k z (Pi.single l 1))
      (Measure.pi fun _ : Fin (m+1) => gaussianReal 0 1) :=
    (integrable_const C).mono' dc.aestronglyMeasurable (ae_of_all _ db)
  rw [← mp.integral_comp', ← mp.integral_comp', integral_prod_symm, integral_prod_symm]
  rotate_left
  · exact mp.integrable_comp_of_integrable int2
  · exact mp.integrable_comp_of_integrable int1
  congr with y
  have ins (x : ℝ) : HasDerivAt (fun x => l.insertNth (α := fun _ => ℝ) x y)
      (Pi.single l (1:ℝ)) x := by
    rw [hasDerivAt_pi]
    intro i
    refine Fin.succAboveCases l ?_ (fun j => ?_) i
    · simpa using hasDerivAt_id' x
    · simpa [Fin.succAbove_ne] using hasDerivAt_const x (y j)
  have insc : Continuous (fun x => l.insertNth (α := fun _ => ℝ) x y) :=
    continuous_iff_continuousAt.2 fun x => (ins x).continuousAt
  have := line (k := fun x => k (l.insertNth (α := fun _ => ℝ) x y))
    (k' := fun x => fderiv ℝ k (l.insertNth (α := fun _ => ℝ) x y) (Pi.single l 1))
    (fun x => ((hk.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt x (ins x))
    (dc.comp insc) (fun x => db _)
  have e (x : ℝ) : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) l).symm (x, y)
      = l.insertNth (α := fun _ => ℝ) x y := rfl
  simpa [e] using this

/-- The same in Euclidean space, for the component of the vector in the direction `w`. -/
lemma parts {k : E n → ℝ} (hk : ContDiff ℝ 1 k) {C : ℝ} (hb : ∀ v, ‖fderiv ℝ k v‖ ≤ C)
    (w : E n) : ∫ v, ⟪w, v⟫ * k v ∂(gauss n) = ∫ v, fderiv ℝ k v w ∂(gauss n) := by
  set L : (Fin n → ℝ) ≃L[ℝ] E n := (EuclideanSpace.equiv (Fin n) ℝ).symm with hL
  have me : MeasurableEmbedding (toLp 2 : (Fin n → ℝ) → E n) :=
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
  have fd (z) : fderiv ℝ (fun z => k (toLp 2 z)) z = (fderiv ℝ k (toLp 2 z)).comp
      (L : (Fin n → ℝ) →L[ℝ] E n) :=
    (((hk.differentiable one_ne_zero) _).hasFDerivAt.comp z L.hasFDerivAt).fderiv
  have hk2 : ContDiff ℝ 1 (fun z : Fin n → ℝ => k (toLp 2 z)) := hk.comp L.contDiff
  have hb2 (z : Fin n → ℝ) : ‖fderiv ℝ (fun z => k (toLp 2 z)) z‖
      ≤ C * ‖(L : (Fin n → ℝ) →L[ℝ] E n)‖ := by
    rw [fd]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr; exact hb _)
  have gr := growth (hk2.differentiable one_ne_zero) hb2
  rw [gauss, me.integral_map, me.integral_map]
  have ex (z : Fin n → ℝ) : ⟪w, toLp 2 z⟫ * k (toLp 2 z)
      = ∑ l, w l * (z l * k (toLp 2 z)) := by
    simp only [PiLp.inner_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by simp; ring
  have ex2 (z : Fin n → ℝ) : fderiv ℝ k (toLp 2 z) w
      = ∑ l, w l * fderiv ℝ (fun z => k (toLp 2 z)) z (Pi.single l 1) := by
    have h := LinearMap.pi_apply_eq_sum_univ
      (fderiv ℝ (fun z => k (toLp 2 z)) z).toLinearMap (ofLp w)
    have e : fderiv ℝ k (toLp 2 z) w = fderiv ℝ (fun z => k (toLp 2 z)) z (ofLp w) := by
      rw [fd]; rfl
    rw [e]
    refine h.trans (Finset.sum_congr rfl fun l _ => ?_)
    have : (fun j => if l = j then (1:ℝ) else 0) = Pi.single l 1 := by
      ext j; simp [Pi.single_apply, eq_comm]
    rw [smul_eq_mul, this]; rfl
  have i1 (l : Fin n) : Integrable (fun z : Fin n → ℝ => z l * k (toLp 2 z))
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
    refine ((piNorm.const_mul |k (toLp 2 0)|).add (piSq.const_mul
      (C * ‖(L : (Fin n → ℝ) →L[ℝ] E n)‖))).mono'
      ((continuous_apply l).mul hk2.continuous).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [norm_mul]
    have C0 := (norm_nonneg _).trans (hb2 0)
    have := supLe z
    calc ‖z l‖ * ‖k (toLp 2 z)‖ ≤ ‖toLp 2 z‖ * (|k (toLp 2 0)| +
          C * ‖(L : (Fin n → ℝ) →L[ℝ] E n)‖ * ‖toLp 2 z‖) := by
          gcongr
          · exact (norm_le_pi_norm z l).trans this
          · exact (gr z).trans (by gcongr)
      _ = _ := by simp only [Pi.add_apply]; ring
  have i2 (l : Fin n) : Integrable (fun z => fderiv ℝ (fun z => k (toLp 2 z)) z (Pi.single l 1))
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
    refine (integrable_const (C * ‖(L : (Fin n → ℝ) →L[ℝ] E n)‖)).mono'
      ((hk2.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    have := (fderiv ℝ (fun z => k (toLp 2 z)) z).le_of_opNorm_le (hb2 z) (Pi.single l 1)
    simpa [Pi.norm_single] using this
  simp_rw [ex, ex2]
  rw [integral_finsetSum _ fun l _ => (i1 l).const_mul _,
    integral_finsetSum _ fun l _ => (i2 l).const_mul _]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_const_mul, integral_const_mul, coord hk2 hb2 l]

/-! ### Rotations of a pair -/

/-- If `τ² + κ² = 1`, then `(τ Z + κ Z', κ Z - τ Z')` is again a pair of independent standard
vectors. -/
lemma rotate {τ κ : ℝ} (h : τ^2 + κ^2 = 1) :
    ((gauss n).prod (gauss n)).map (fun p => (τ • p.1 + κ • p.2, κ • p.1 - τ • p.2))
      = (gauss n).prod (gauss n) := by
  let R : E n × E n →L[ℝ] E n × E n :=
    ContinuousLinearMap.prod
      (τ • ContinuousLinearMap.fst ℝ (E n) (E n) + κ • ContinuousLinearMap.snd ℝ (E n) (E n))
      (κ • ContinuousLinearMap.fst ℝ (E n) (E n) - τ • ContinuousLinearMap.snd ℝ (E n) (E n))
  change ((gauss n).prod (gauss n)).map R = _
  apply Measure.ext_of_charFunDual
  ext L
  simp only [charFunDual_map, charFunDual_prod, gauss_eq, charFunDual_stdGaussian,
    ← Complex.exp_add]
  set A := L.comp (.inl ℝ (E n) (E n))
  set B := L.comp (.inr ℝ (E n) (E n))
  have e1 : (L.comp R).comp (.inl ℝ (E n) (E n)) = τ • A + κ • B := by
    ext x
    have : (τ • x, κ • x) = τ • (x, (0 : E n)) + κ • ((0 : E n), x) := by simp
    simp [A, B, R, this, -Prod.smul_mk, -Prod.mk_add_mk]
  have e2 : (L.comp R).comp (.inr ℝ (E n) (E n)) = κ • A - τ • B := by
    ext x
    have : (κ • x, -(τ • x)) = κ • (x, (0 : E n)) - τ • ((0 : E n), x) := by simp
    simp [A, B, R, this, -Prod.smul_mk, -Prod.mk_sub_mk]
  rw [e1, e2]
  have key : ‖τ • A + κ • B‖^2 + ‖κ • A - τ • B‖^2 = ‖A‖^2 + ‖B‖^2 := by
    let J := (InnerProductSpace.toDual ℝ (E n)).symm
    have nj (T : StrongDual ℝ (E n)) : ‖T‖ = ‖J T‖ := (J.norm_map T).symm
    rw [nj, nj, nj A, nj B, map_add, map_sub]
    have s (c : ℝ) (T : StrongDual ℝ (E n)) : J (c • T) = c • J T := by
      simp [J]
    rw [s, s, s, s, @norm_add_sq_real, @norm_sub_sq_real]
    simp only [norm_smul, inner_smul_left, inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs]
    simp only [conj_trivial]
    linear_combination (‖J A‖^2 + ‖J B‖^2) * h
  congr 1
  have := congrArg (fun x : ℝ => (x : ℂ)) key
  push_cast at this
  linear_combination -(1/2 : ℂ) * this

/-- If `τ² + κ² = 1`, then `τ Z + κ Z'` is standard. -/
lemma turned {τ κ : ℝ} (h : τ^2 + κ^2 = 1) :
    ((gauss n).prod (gauss n)).map (fun p => τ • p.1 + κ • p.2) = gauss n := by
  have := congrArg (Measure.map Prod.fst) (rotate (n := n) h)
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at this
  simpa [Function.comp_def] using this

/-! ### A cut-off -/

/-- A smooth function with values in `[0,1]` that is `1` on the unit ball, `0` outside the ball
of radius `2`, and has a bounded derivative. -/
lemma cutoff (n : ℕ) : ∃ χ : E n → ℝ, ContDiff ℝ 1 χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
    (∀ x, ‖x‖ ≤ 1 → χ x = 1) ∧ (∀ x, 2 ≤ ‖x‖ → χ x = 0) ∧
    ∃ c, 0 ≤ c ∧ ∀ x, ‖fderiv ℝ χ x‖ ≤ c := by
  let b : ContDiffBump (0 : E n) := ⟨1, 2, one_pos, one_lt_two⟩
  have hc : ContDiff ℝ 1 b := b.contDiff
  obtain ⟨c, hc'⟩ := (hc.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (b.hasCompactSupport.fderiv ℝ)
  exact ⟨b, hc, fun x => ⟨b.nonneg, b.le_one⟩,
    fun x hx => b.one_of_mem_closedBall (by simpa using hx),
    fun x hx => b.zero_of_le_dist (by simpa using hx), c, (norm_nonneg _).trans (hc' 0), hc'⟩

/-- The functions `χ(x/R) f(x)` for `R = m+1`: they are bounded with bounded gradients, are
at most `|f|`, their gradients are at most `|∇f| + c|f|`, and they agree with `f` near each
point for all large `m`. -/
lemma cut {f : E n → ℝ} (hf : ContDiff ℝ 1 f) : ∃ (F : ℕ → E n → ℝ) (c : ℝ), 0 ≤ c ∧
    (∀ m, ContDiff ℝ 1 (F m)) ∧ (∀ m, ∃ C, ∀ x, |F m x| ≤ C ∧ ‖∇ (F m) x‖ ≤ C) ∧
    (∀ m x, |F m x| ≤ |f x|) ∧ (∀ m x, ‖∇ (F m) x‖ ≤ ‖∇ f x‖ + c * |f x|) ∧
    (∀ x, ∀ᶠ m in atTop, F m x = f x ∧ ∇ (F m) x = ∇ f x) := by
  obtain ⟨χ, h1, h2, h3, h4, c, c0, h5⟩ := cutoff n
  have cs (m : ℕ) : ContDiff ℝ 1 (fun x : E n => χ (((m:ℝ)+1)⁻¹ • x)) :=
    h1.comp (contDiff_const_smul _)
  have hF (m : ℕ) : ContDiff ℝ 1 (fun x : E n => χ (((m:ℝ)+1)⁻¹ • x) * f x) := (cs m).mul hf
  have sup (m : ℕ) : HasCompactSupport (fun x : E n => χ (((m:ℝ)+1)⁻¹ • x) * f x) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E n) (2*((m:ℝ)+1))) fun x hx => ?_
    by_contra hn
    apply hx
    have : 2 ≤ ‖((m:ℝ)+1)⁻¹ • x‖ := by
      have hm : (0:ℝ) < (m:ℝ)+1 := by positivity
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hm.le, inv_mul_eq_div, le_div_iff₀ hm]
      simp at hn; linarith
    simp [h4 _ this]
  refine ⟨fun m x => χ (((m:ℝ)+1)⁻¹ • x) * f x, c, c0, hF, fun m => ?_, fun m x => ?_,
    fun m x => ?_, fun x => ?_⟩
  · obtain ⟨C1, g1⟩ := (hF m).continuous.bounded_above_of_compact_support (sup m)
    obtain ⟨C2, g2⟩ := ((hF m).continuous_fderiv one_ne_zero).bounded_above_of_compact_support
      ((sup m).fderiv ℝ)
    exact ⟨max C1 C2, fun x => ⟨(g1 x).trans (le_max_left _ _),
      (normGrad _ x).trans_le ((g2 x).trans (le_max_right _ _))⟩⟩
  · rw [abs_mul, abs_of_nonneg (h2 _).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (h2 _).2
  · rw [normGrad, normGrad]
    have d1 : HasFDerivAt (fun x : E n => χ (((m:ℝ)+1)⁻¹ • x))
        ((fderiv ℝ χ (((m:ℝ)+1)⁻¹ • x)).comp (((m:ℝ)+1)⁻¹ • ContinuousLinearMap.id ℝ (E n))) x :=
      ((h1.differentiable one_ne_zero) _).hasFDerivAt.comp x
        ((hasFDerivAt_id x).const_smul (((m:ℝ)+1)⁻¹))
    change ‖fderiv ℝ ((fun x : E n => χ (((m:ℝ)+1)⁻¹ • x)) * f) x‖ ≤ _
    rw [(d1.mul ((hf.differentiable one_ne_zero) x).hasFDerivAt).fderiv]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg (h2 _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (h2 _).2
    · rw [norm_smul, Real.norm_eq_abs, mul_comm c]
      gcongr
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [norm_smul, norm_inv]
      have k1 : ‖(m:ℝ)+1‖⁻¹ ≤ 1 := by
        rw [Real.norm_of_nonneg (by positivity)]
        exact inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])
      have k2 := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E n)
      calc _ ≤ c * (1 * 1) := by gcongr; exact h5 _
        _ = c := by ring
  · obtain ⟨M, hM⟩ := exists_nat_gt ‖x‖
    filter_upwards [eventually_ge_atTop M] with m hm
    have ev : (fun x => χ (((m:ℝ)+1)⁻¹ • x) * f x) =ᶠ[𝓝 x] f := by
      have : ‖x‖ < (m:ℝ)+1 := hM.trans_le (by have : (M:ℝ) ≤ m := by exact_mod_cast hm
                                              linarith)
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds this] with y hy
      have hy : ‖y‖ < (m:ℝ)+1 := hy
      rw [h3, one_mul]
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), inv_mul_eq_div,
        div_le_one (by positivity)]
      exact hy.le
    exact ⟨ev.eq_of_nhds, ev.gradient_eq⟩

/-! ### Smoothing -/

lemma rhoInt {b : ℝ} (hb : 0 < b) : Integrable (fun v : E n => rexp (-b * ‖v‖^2)) := by
  have := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E n) (b := (b:ℂ))
    (by simpa using hb) 0 0).norm
  refine this.congr (ae_of_all _ fun v => ?_)
  simp [Complex.norm_exp, ← Complex.ofReal_pow]

/-- The constant of the density. -/
noncomputable def con (n : ℕ) : ℝ := ((2*π)^((n:ℝ)/2))⁻¹

lemma con_pos : 0 < con n := by unfold con; positivity

/-- The standard vector has the density `(2π)^(-n/2) exp (-|v|²/2)`. -/
lemma density : gauss n = (volume : Measure (E n)).withDensity
    fun v => ENNReal.ofReal (con n * rexp (-(1/2) * ‖v‖^2)) := by
  have i := (rhoInt (n := n) (b := 1/2) (by norm_num)).const_mul (con n)
  have := isFiniteMeasure_withDensity_ofReal i.2
  apply Measure.ext_of_charFun
  ext t
  rw [gauss_eq, charFun_stdGaussian, charFun_apply,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => by simp)]
  have e (v : E n) : (ENNReal.ofReal (con n * rexp (-(1/2) * ‖v‖^2))).toReal •
      Complex.exp (⟪v, t⟫ * Complex.I)
      = con n * Complex.exp (-(1/2 : ℂ) * ‖v‖^2 + Complex.I * ⟪t, v⟫) := by
    rw [ENNReal.toReal_ofReal (by have := con_pos (n := n); positivity), Complex.real_smul,
      Complex.exp_add, real_inner_comm]
    push_cast; ring_nf
  simp_rw [e]
  rw [integral_const_mul, GaussianFourier.integral_cexp_neg_mul_sq_norm_add (by norm_num)]
  have : ((con n : ℝ) : ℂ) * (π / (1/2 : ℂ)) ^ (Module.finrank ℝ (E n) / 2 : ℂ) = 1 := by
    have h2 : (π / (1/2 : ℂ)) = ((2*π : ℝ) : ℂ) := by push_cast; ring
    have h3 : (Module.finrank ℝ (E n) / 2 : ℂ) = (((n:ℝ)/2 : ℝ) : ℂ) := by simp
    rw [h2, h3, ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_mul, con,
      inv_mul_cancel₀ (by positivity)]
    simp
  rw [← mul_assoc, this, one_mul]
  congr 1
  rw [Complex.I_sq]; ring

lemma densityInt (q : E n → ℝ) :
    ∫ v, q v ∂(gauss n) = ∫ v, con n * rexp (-(1/2) * ‖v‖^2) * q v := by
  rw [density, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => by simp)]
  congr with v
  rw [ENNReal.toReal_ofReal (by have := con_pos (n := n); positivity), smul_eq_mul]

lemma momentInt {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : E n => (‖v‖ + 1) * rexp (-b * ‖v‖^2)) := by
  refine ((rhoInt (n := n) (half_pos hb)).const_mul (2 + 1/b)).mono' (by fun_prop)
    (ae_of_all _ fun v => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : ‖v‖ + 1 ≤ (2 + 1/b) * rexp (b/2 * ‖v‖^2) := by
    have h2 := add_one_le_exp (b/2 * ‖v‖^2)
    have h3 : ‖v‖ + 1 ≤ (2 + 1/b) * (b/2 * ‖v‖^2 + 1) := by
      have : (2 + 1/b) * (b/2 * ‖v‖^2 + 1) = b * ‖v‖^2 + ‖v‖^2/2 + 2 + 1/b := by
        field_simp; ring
      rw [this]
      have : 0 < 1/b := by positivity
      nlinarith [sq_nonneg (‖v‖ - 1), mul_nonneg hb.le (sq_nonneg ‖v‖)]
    exact h3.trans (by gcongr)
  calc _ ≤ (2 + 1/b) * rexp (b/2 * ‖v‖^2) * rexp (-b * ‖v‖^2) := by gcongr
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf

/-- An average of a bounded continuous function over a standard vector has continuous first
derivatives: after a substitution the variable stands only in the smooth density. -/
lemma average {g : E n → ℝ} (hg : Continuous g) {K : ℝ} (bg : ∀ x, |g x| ≤ K) :
    ContDiff ℝ 1 fun w => ∫ z, g (w + z) ∂(gauss n) := by
  have K0 := (abs_nonneg _).trans (bg 0)
  have cp := con_pos (n := n)
  let r : E n → ℝ := fun v => con n * rexp (-(1/2) * ‖v‖^2)
  have rc : Continuous r := by fun_prop
  have rd (v : E n) : HasFDerivAt r (-(r v) • innerSL ℝ v) v := by
    have h1 := (hasStrictFDerivAt_norm_sq v).hasFDerivAt
    have h2 := ((h1.const_mul (-(1/2) : ℝ)).exp).const_mul (con n)
    refine HasFDerivAt.congr_fderiv h2 ?_
    simp only [r]; module
  have form (w : E n) : ∫ z, g (w + z) ∂(gauss n) = ∫ y, r (y - w) * g y := by
    rw [densityInt, ← integral_add_right_eq_self (fun y => r (y - w) * g y) w]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [r, add_sub_cancel_right, add_comm w z]
  rw [show (fun w => ∫ z, g (w + z) ∂(gauss n)) = fun w => ∫ y, r (y - w) * g y from
    funext form]
  rw [contDiff_one_iff_hasFDerivAt]
  refine ⟨fun w => ∫ y, (g y * r (y - w)) • innerSL ℝ (y - w), ?_, fun w₀ => ?_⟩
  · have e (w : E n) : ∫ y, (g y * r (y - w)) • innerSL ℝ (y - w)
        = ∫ v, (g (v + w) * r v) • innerSL ℝ v := by
      rw [← integral_add_right_eq_self (fun y => (g y * r (y - w)) • innerSL ℝ (y - w)) w]
      simp
    simp_rw [e]
    refine continuous_of_dominated
      (bound := fun v => K * con n * ((‖v‖+1) * rexp (-(1/2) * ‖v‖^2)))
      (fun w => ?_) (fun w => ae_of_all _ fun v => ?_)
      ((momentInt (by norm_num)).const_mul _) (ae_of_all _ fun v => ?_)
    · exact (((by fun_prop : Continuous fun v => g (v + w) * r v)).smul
        (innerSL ℝ).continuous).aestronglyMeasurable
    · rw [norm_smul, norm_mul, innerSL_apply_norm, Real.norm_of_nonneg (by positivity : 0 ≤ r v)]
      calc _ ≤ K * r v * (‖v‖+1) := by gcongr; exacts [bg _, by linarith]
        _ = _ := by simp only [r]; ring
    · exact (by fun_prop : Continuous fun w => g (v + w) * r v).smul continuous_const
  · refine hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds w₀ one_pos)
      (F := fun w y => r (y - w) * g y)
      (F' := fun w y => (g y * r (y - w)) • innerSL ℝ (y - w))
      (bound := fun y => K * con n * rexp (1/2) *
        ((‖y - w₀‖ + 1) * rexp (-(1/4) * ‖y - w₀‖^2)))
      (Eventually.of_forall fun w => ?_) ?_ ?_ (ae_of_all _ fun y w hw => ?_) ?_
      (ae_of_all _ fun y w _ => ?_)
    · exact (by fun_prop : Continuous fun y => r (y - w) * g y).aestronglyMeasurable
    · have i := ((rhoInt (n := n) (b := 1/2) (by norm_num)).const_mul (con n)).comp_sub_right w₀
      exact (i.mul_const K).mono'
        (by fun_prop : Continuous fun y => r (y - w₀) * g y).aestronglyMeasurable
        (ae_of_all _ fun y => by
          rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ r (y - w₀))]
          gcongr; exact bg _)
    · exact ((by fun_prop : Continuous fun y => g y * r (y - w₀)).smul
        ((innerSL ℝ).continuous.comp (by fun_prop))).aestronglyMeasurable
    · have hw : ‖w - w₀‖ < 1 := by simpa [dist_eq_norm] using hw
      have t1 : ‖y - w‖ ≤ ‖y - w₀‖ + 1 := by
        have := norm_sub_le (y - w₀) (w - w₀)
        rw [sub_sub_sub_cancel_right] at this; linarith
      have t2 : ‖y - w₀‖ ≤ ‖y - w‖ + 1 := by
        have := norm_add_le (y - w) (w - w₀)
        rw [sub_add_sub_cancel] at this; linarith
      have t3 : rexp (-(1/2) * ‖y - w‖^2) ≤ rexp (1/2) * rexp (-(1/4) * ‖y - w₀‖^2) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.2
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) t2 2, sq_nonneg (‖y - w‖ - 1)]
      rw [norm_smul, norm_mul, innerSL_apply_norm,
        Real.norm_of_nonneg (by positivity : 0 ≤ r (y - w))]
      calc _ ≤ K * (con n * (rexp (1/2) * rexp (-(1/4) * ‖y - w₀‖^2))) * (‖y - w₀‖+1) := by
            gcongr
            · exact bg _
            · exact mul_le_mul_of_nonneg_left t3 cp.le
        _ = _ := by ring
    · exact ((momentInt (n := n) (b := 1/4) (by norm_num)).comp_sub_right w₀).const_mul _
    · have a : HasFDerivAt (fun w : E n => y - w) (-ContinuousLinearMap.id ℝ (E n)) w :=
        (hasFDerivAt_id w).const_sub y
      have := ((rd (y - w)).comp w a).mul_const (g y)
      refine HasFDerivAt.congr_fderiv this ?_
      ext u; simp; ring

/-- The Lipschitz condition of the concentration theorem. -/
abbrev Lip (L : ℝ) (f : E n → ℝ) : Prop := ∀ x y, |f x - f y| ≤ L * ‖x - y‖

lemma Lip.toWith {L : ℝ} (hL : 0 < L) {f : E n → ℝ} (h : Lip L f) :
    LipschitzWith ⟨L, hL.le⟩ f :=
  LipschitzWith.of_dist_le_mul fun x y => by rw [Real.dist_eq, dist_eq_norm]; exact h x y

lemma Lip.grad {L : ℝ} (hL : 0 < L) {f : E n → ℝ} (h : Lip L f) (x : E n) : ‖∇ f x‖ ≤ L := by
  rw [normGrad]; exact norm_fderiv_le_of_lipschitz ℝ (h.toWith hL)

lemma Lip.int {L : ℝ} (hL : 0 < L) {f : E n → ℝ} (h : Lip L f) : Integrable f (gauss n) := by
  refine ((integrable_const |f 0|).add (normInt.const_mul L)).mono'
    (h.toWith hL).continuous.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have h1 := h x 0
  rw [sub_zero] at h1
  have := abs_sub_abs_le_abs_sub (f x) (f 0)
  simp only [Pi.add_apply, Real.norm_eq_abs]; linarith

/-- The means `f_δ(x) = E f(x + δ Z)` of a bounded function `f`: they are bounded, satisfy the
same Lipschitz condition, have continuous first derivatives and are uniformly near `f`. -/
lemma smoothing {f : E n → ℝ} {L K : ℝ} (hL : 0 < L) (h : Lip L f) (bf : ∀ x, |f x| ≤ K)
    {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ 1 (fun x => ∫ z, f (x + δ • z) ∂(gauss n)) ∧
    (∀ x, |∫ z, f (x + δ • z) ∂(gauss n)| ≤ K) ∧
    Lip L (fun x => ∫ z, f (x + δ • z) ∂(gauss n)) ∧
    ∀ x, |∫ z, f (x + δ • z) ∂(gauss n) - f x| ≤ L * δ * ∫ z, ‖z‖ ∂(gauss n) := by
  have fc := (h.toWith hL).continuous
  have i (x : E n) : Integrable (fun z => f (x + δ • z)) (gauss n) :=
    (integrable_const K).mono' (by fun_prop) (ae_of_all _ fun z => bf _)
  refine ⟨?_, fun x => ?_, fun x y => ?_, fun x => ?_⟩
  · have := (average (g := fun v => f (δ • v)) (by fun_prop) (fun x => bf _)).comp
      (contDiff_const_smul (δ⁻¹ : ℝ) : ContDiff ℝ 1 fun x : E n => δ⁻¹ • x)
    have e : (fun x => ∫ z, f (x + δ • z) ∂(gauss n))
        = (fun w => ∫ z, f (δ • (w + z)) ∂(gauss n)) ∘ fun x : E n => δ⁻¹ • x := by
      ext x; simp [smul_add, smul_smul, hδ.ne']
    rw [e]; exact this
  · have := norm_integral_le_of_norm_le_const (μ := gauss n) (f := fun z => f (x + δ • z))
      (C := K) (ae_of_all _ fun z => bf _)
    simpa using this
  · rw [← integral_sub (i x) (i y)]
    have := norm_integral_le_of_norm_le_const (μ := gauss n) (C := L * ‖x - y‖)
      (f := fun z => f (x + δ • z) - f (y + δ • z))
      (ae_of_all _ fun z => by simpa using h (x + δ • z) (y + δ • z))
    simpa using this
  · have : ∫ z, f (x + δ • z) ∂(gauss n) - f x = ∫ z, (f (x + δ • z) - f x) ∂(gauss n) := by
      rw [integral_sub (i x) (integrable_const _)]; simp
    rw [this, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (f := fun z => f (x + δ • z) - f x)
      (normInt.const_mul _) (ae_of_all _ fun z => ?_)
    have := h (x + δ • z) x
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le] at this
    rw [mul_assoc]; exact this

/-! ### From smooth bounded functions to all Lipschitz functions -/

/-- The bound of part (a) for `f` and `t`, without the mean subtracted. -/
def Bound (L t : ℝ) (f : E n → ℝ) : Prop :=
  ∫ x, rexp (t * f x) ∂(gauss n) ≤ rexp (t * ∫ x, f x ∂(gauss n) + t^2 * L^2 / 2)

/-- Bounded functions, from smooth ones by `f_δ → f`. -/
lemma fromSmooth {L t : ℝ} (hL : 0 < L)
    (H : ∀ f : E n → ℝ, ContDiff ℝ 1 f → (∃ K, ∀ x, |f x| ≤ K) → Lip L f → Bound L t f)
    {f : E n → ℝ} {K : ℝ} (bf : ∀ x, |f x| ≤ K) (h : Lip L f) : Bound L t f := by
  let δ : ℕ → ℝ := fun m => 1/((m:ℝ)+1)
  have δ0 (m) : 0 < δ m := by simp only [δ]; positivity
  have δt : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let F : ℕ → E n → ℝ := fun m x => ∫ z, f (x + δ m • z) ∂(gauss n)
  have S (m) := smoothing hL h bf (δ0 m)
  have Ft (x : E n) : Tendsto (fun m => F m x) atTop (𝓝 (f x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => (S m).2.2.2 x) ?_
    simpa using (δt.const_mul L).mul_const (∫ z : E n, ‖z‖ ∂(gauss n))
  have t1 : Tendsto (fun m => ∫ x, rexp (t * F m x) ∂(gauss n)) atTop
      (𝓝 (∫ x, rexp (t * f x) ∂(gauss n))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => rexp (|t| * K))
      (fun m => ?_) (integrable_const _) (fun m => ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => ((Ft x).const_mul t).rexp)
    · have := (S m).1.continuous
      exact (by fun_prop : Continuous fun x => rexp (t * F m x)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (exp_nonneg _)]
      apply Real.exp_le_exp.2
      refine (le_abs_self _).trans ?_
      rw [abs_mul]; gcongr; exact (S m).2.1 x
  have t2 : Tendsto (fun m => ∫ x, F m x ∂(gauss n)) atTop (𝓝 (∫ x, f x ∂(gauss n))) :=
    tendsto_integral_of_dominated_convergence (fun _ => K)
      (fun m => (S m).1.continuous.aestronglyMeasurable) (integrable_const _)
      (fun m => ae_of_all _ fun x => (S m).2.1 x) (ae_of_all _ Ft)
  exact le_of_tendsto_of_tendsto' t1 (((t2.const_mul t).add_const _).rexp)
    fun m => H _ (S m).1 ⟨K, (S m).2.1⟩ (S m).2.2.1

/-- All Lipschitz functions, from bounded ones by cutting the values at `±k`, dominated
convergence and Fatou's lemma. -/
lemma fromBounded {L t : ℝ} (hL : 0 < L)
    (H : ∀ (f : E n → ℝ) (K : ℝ), (∀ x, |f x| ≤ K) → Lip L f → Bound L t f)
    {f : E n → ℝ} (h : Lip L f) :
    Integrable (fun x => rexp (t * f x)) (gauss n) ∧ Bound L t f := by
  have fc := (h.toWith hL).continuous
  have fi := h.int hL
  let F : ℕ → E n → ℝ := fun k x => max (-(k:ℝ)) (min (f x) k)
  have Fc (k) : Continuous (F k) := by fun_prop
  have Fb (k : ℕ) (x) : |F k x| ≤ k := by
    have : (0:ℝ) ≤ k := Nat.cast_nonneg k
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have Ff (k : ℕ) (x) : |F k x| ≤ |f x| := by
    have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    simp only [F]
    rcases le_total 0 (f x) with q | q
    · rw [abs_of_nonneg q, abs_of_nonneg (le_max_of_le_right (le_min q k0))]
      exact max_le (by linarith) (min_le_left _ _)
    · rw [min_eq_left (q.trans k0), abs_of_nonpos q, abs_of_nonpos (max_le (by linarith) q)]
      exact neg_le_neg (le_max_right _ _)
  have Fl (k : ℕ) : Lip L (F k) := fun x y => by
    refine ((abs_max_sub_max_le_max _ _ _ _).trans ?_).trans (h x y)
    rw [sub_self, abs_zero]
    refine max_le (abs_nonneg _) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
    simp
  have Ft (x : E n) : ∀ᶠ k in atTop, F k x = f x := by
    obtain ⟨M, hM⟩ := exists_nat_ge |f x|
    filter_upwards [eventually_ge_atTop M] with k hk
    have : |f x| ≤ k := hM.trans (by exact_mod_cast hk)
    rw [abs_le] at this
    simp only [F]
    rw [min_eq_left this.2, max_eq_right this.1]
  have t2 : Tendsto (fun k => ∫ x, F k x ∂(gauss n)) atTop (𝓝 (∫ x, f x ∂(gauss n))) :=
    tendsto_integral_of_dominated_convergence (fun x => |f x|)
      (fun k => (Fc k).aestronglyMeasurable) fi.abs (fun k => ae_of_all _ fun x => Ff k x)
      (ae_of_all _ fun x => tendsto_const_nhds.congr' ((Ft x).mono fun k hk => hk.symm))
  set B := rexp (t * ∫ x, f x ∂(gauss n) + t^2 * L^2 / 2) with hB
  have fatou : ∫⁻ x, ENNReal.ofReal (rexp (t * f x)) ∂(gauss n) ≤ ENNReal.ofReal B := by
    calc _ = ∫⁻ x, liminf (fun k => ENNReal.ofReal (rexp (t * F k x))) atTop ∂(gauss n) := by
          refine lintegral_congr fun x => ?_
          refine (Tendsto.liminf_eq ?_).symm
          exact tendsto_const_nhds.congr' ((Ft x).mono fun k hk => by simp only [hk])
      _ ≤ liminf (fun k => ∫⁻ x, ENNReal.ofReal (rexp (t * F k x)) ∂(gauss n)) atTop :=
          lintegral_liminf_le fun k => by have := Fc k; fun_prop
      _ ≤ liminf (fun k => ENNReal.ofReal
            (rexp (t * ∫ x, F k x ∂(gauss n) + t^2 * L^2 / 2))) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun k => ?_)
          have i : Integrable (fun x => rexp (t * F k x)) (gauss n) := by
            refine (integrable_const (rexp (|t| * k))).mono'
              (by have := Fc k; fun_prop) (ae_of_all _ fun x => ?_)
            rw [Real.norm_of_nonneg (exp_nonneg _)]
            apply Real.exp_le_exp.2
            refine (le_abs_self _).trans ?_
            rw [abs_mul]; gcongr; exact Fb k x
          rw [← ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun x => exp_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (H _ k (Fb k) (Fl k))
      _ = ENNReal.ofReal B :=
          (ENNReal.tendsto_ofReal (((t2.const_mul t).add_const _).rexp)).liminf_eq
  have m : AEStronglyMeasurable (fun x => rexp (t * f x)) (gauss n) :=
    (by fun_prop : Continuous fun x => rexp (t * f x)).aestronglyMeasurable
  refine ⟨⟨m, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => exp_nonneg _)]
    exact fatou.trans_lt ENNReal.ofReal_lt_top
  · unfold Bound
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => exp_nonneg _) m]
    exact ENNReal.toReal_le_of_le_ofReal (exp_nonneg _) fatou

/-- Part (b) of the concentration theorem from part (a). -/
lemma tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {L : ℝ} (hL : 0 < L)
    (H : ∀ t : ℝ, Integrable (fun ω => rexp (t * X ω)) P ∧
      ∫ ω, rexp (t * X ω) ∂P ≤ rexp (t^2 * L^2 / 2)) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | r ≤ X ω} ≤ rexp (-r^2 / (2 * L^2)) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp
  have t0 : 0 ≤ r / L^2 := by positivity
  refine (measure_ge_le_exp_mul_mgf r t0 (H _).1).trans ?_
  calc _ ≤ rexp (-(r/L^2) * r) * rexp ((r/L^2)^2 * L^2 / 2) := by gcongr; exact (H _).2
    _ = _ := by rw [← Real.exp_add]; congr 1; field_simp; ring

/-- The law of one coordinate. -/
lemma coordLaw (i : Fin n) : HasLaw (fun x : E n => x i) (gaussianReal 0 1) (gauss n) := by
  refine ⟨by fun_prop, ?_⟩
  rw [gauss, Measure.map_map (by fun_prop) (by fun_prop)]
  exact (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i).map_eq

lemma coordLip (i : Fin n) : Lip 1 (fun x : E n => x i) := fun x y => by
  simpa using PiLp.norm_apply_le (x - y) i

/-- Equality in (a) for a coordinate. -/
lemma coordExact (i : Fin n) (t : ℝ) : ∫ x : E n, x i ∂(gauss n) = 0 ∧
    ∫ x : E n, rexp (t * x i) ∂(gauss n) = rexp (t^2/2) := by
  have := mgf_gaussianReal (coordLaw i) t
  refine ⟨?_, by simpa [mgf] using this⟩
  rw [(coordLaw i).integral_eq]; simp

/-- The passage from the bound of (a) for functions on `ℝⁿ` to a random vector `Z`, with the
tail bound (b) and the case of equality. -/
lemma conclude {L : ℝ} (hL : 0 < L) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → E n} (hZ : HasLaw Z (gauss n) P) {f : E n → ℝ} (h : Lip L f)
    (H : ∀ t : ℝ, Integrable (fun x => rexp (t * f x)) (gauss n) ∧ Bound L t f) :
    Integrable (fun ω => f (Z ω)) P ∧
    (∀ t : ℝ, Integrable (fun ω => rexp (t * (f (Z ω) - ∫ ω, f (Z ω) ∂P))) P ∧
      ∫ ω, rexp (t * (f (Z ω) - ∫ ω, f (Z ω) ∂P)) ∂P ≤ rexp (t^2 * L^2 / 2)) ∧
    ∀ r : ℝ, 0 ≤ r →
      P.real {ω | r ≤ f (Z ω) - ∫ ω, f (Z ω) ∂P} ≤ rexp (-r^2 / (2 * L^2)) := by
  have fc := (h.toWith hL).continuous
  have one {q : E n → ℝ} (hq : Continuous q) : ∫ ω, q (Z ω) ∂P = ∫ x, q x ∂(gauss n) := by
    rw [← hZ.map_eq, integral_map hZ.aemeasurable hq.aestronglyMeasurable]
  have onei {q : E n → ℝ} (hq : Continuous q) (i : Integrable q (gauss n)) :
      Integrable (fun ω => q (Z ω)) P := by
    rw [← hZ.map_eq, integrable_map_measure hq.aestronglyMeasurable hZ.aemeasurable] at i
    exact i
  set m := ∫ ω, f (Z ω) ∂P with hm
  have hm' : m = ∫ x, f x ∂(gauss n) := one fc
  have A (t : ℝ) : Integrable (fun ω => rexp (t * (f (Z ω) - m))) P ∧
      ∫ ω, rexp (t * (f (Z ω) - m)) ∂P ≤ rexp (t^2 * L^2 / 2) := by
    have e (y : ℝ) : rexp (t * (y - m)) = rexp (-(t * m)) * rexp (t * y) := by
      rw [← Real.exp_add]; ring_nf
    simp_rw [e]
    have c : Continuous fun x => rexp (t * f x) := by fun_prop
    refine ⟨(onei c (H t).1).const_mul _, ?_⟩
    rw [integral_const_mul, one c]
    calc _ ≤ rexp (-(t*m)) * rexp (t * ∫ x, f x ∂(gauss n) + t^2 * L^2 / 2) := by
          gcongr; exact (H t).2
      _ = _ := by rw [← Real.exp_add, ← hm']; ring_nf
  exact ⟨onei fc (h.int hL), A, fun r hr => tail hL A hr⟩

/-- Equality in (a) for a coordinate function, and no smaller exponent than `λ²/2`. -/
lemma exact {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → E n} (hZ : HasLaw Z (gauss n) P) (i : Fin n) :
    (Lip 1 fun x : E n => x i) ∧
    (∀ t : ℝ, ∫ ω, rexp (t * (Z ω i - ∫ ω, Z ω i ∂P)) ∂P = rexp (t^2 * 1^2 / 2)) ∧
    ∀ c : ℝ, (∀ f : E n → ℝ, Lip 1 f → ∀ t : ℝ,
      ∫ ω, rexp (t * (f (Z ω) - ∫ ω, f (Z ω) ∂P)) ∂P ≤ rexp (c * t^2 * 1^2)) → 1/2 ≤ c := by
  have m0 : ∫ ω, Z ω i ∂P = 0 := by
    rw [← (coordExact i 0).1, ← hZ.map_eq,
      integral_map hZ.aemeasurable (by fun_prop : Continuous fun x : E n =>
        x i).aestronglyMeasurable]
  have E1 (t : ℝ) : ∫ ω, rexp (t * (Z ω i - ∫ ω, Z ω i ∂P)) ∂P = rexp (t^2 * 1^2 / 2) := by
    rw [m0]
    simp only [sub_zero, one_pow, mul_one]
    rw [← (coordExact i t).2, ← hZ.map_eq,
      integral_map hZ.aemeasurable (by fun_prop : Continuous fun x : E n =>
        rexp (t * x i)).aestronglyMeasurable]
  refine ⟨coordLip i, E1, fun c hc => ?_⟩
  have := hc _ (coordLip i) 1
  rw [E1 1, Real.exp_le_exp] at this
  linarith

end Arche.Lessons.GaussianVectors.SharedAnalysis
