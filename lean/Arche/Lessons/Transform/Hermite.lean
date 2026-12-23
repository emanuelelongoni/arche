import Mathlib

open MeasureTheory FourierTransform Real Filter Set Topology
open scoped FourierTransform SchwartzMap NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Arche.Lessons.Transform.Hermite
open Polynomial
open scoped ContDiff

private def A (p : ℝ[X]) := C (4*π) * X * p - derivative p
private def B (p : ℝ[X]) := derivative p
private def D (p : ℝ[X]) := derivative p - C (2*π) * X * p
def P : ℕ → ℝ[X]
  | 0 => 1
  | n+1 => A (P n)

private def W (p : ℝ[X]) (x : ℝ) : ℂ := ↑(p.eval x * exp (-π*x^2))
def h (n : ℕ) := W (P n)

private lemma degreeP (n : ℕ) : (P n).natDegree = n ∧ P n ≠ 0 := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    have hd : (C (4*π) * X * P n).natDegree = n+1 := by
      rw [mul_assoc, natDegree_C_mul (by positivity), natDegree_X_mul ih.2, ih.1]
    have hl := natDegree_derivative_le (P n)
    have he : (P (n+1)).natDegree = n+1 := by
      rw [P, A, natDegree_sub_eq_left_of_natDegree_lt (by omega), hd]
    exact ⟨he, fun hz => by simp [hz] at he⟩

private lemma dW (p : ℝ[X]) (x : ℝ) : HasDerivAt (W p) (W (D p) x) x := by
  have he := (((hasDerivAt_id' x).pow 2).const_mul (-π)).exp
  convert ((p.hasDerivAt x).mul he).ofReal_comp using 1
  · rfl
  simp [D, W]
  ring

private lemma up (p : ℝ[X]) (x : ℝ) :
    W (A p) x = 2 * π * x * W p x - W (D p) x := by
  simp [A, D, W]
  ring

private lemma down (p : ℝ[X]) (x : ℝ) :
    W (B p) x = 2 * π * x * W p x + W (D p) x := by
  simp [B, D, W]
  ring

private lemma weighted (p : ℝ[X]) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => p.eval x * exp (-b*x^2)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa [add_mul] using! hp.add hq
  | monomial n c =>
    simpa [Real.rpow_natCast, mul_assoc] using
      (integrable_rpow_mul_exp_neg_mul_sq hb (show (-1:ℝ) < (n:ℝ) by linarith [Nat.cast_nonneg (α := ℝ) n])).const_mul c

private lemma L1 (p : ℝ[X]) : Integrable (W p) :=
  (weighted p pi_pos).ofReal

private lemma L2w (p : ℝ[X]) : MemLp (W p) 2 := by
  apply (memLp_two_iff_integrable_sq_norm (L1 p).aestronglyMeasurable).mpr
  convert weighted (p^2) (show 0 < 2*π by positivity) using 1
  funext x
  rw [W, Complex.norm_real, norm_eq_abs, sq_abs, mul_pow, eval_pow,
    sq (exp _), ← exp_add]
  ring_nf

set_option maxHeartbeats 650000 in
private lemma eigen (n : ℕ) : 𝓕 (h n) = fun x => (-Complex.I)^n * h n x := by
  induction n with
  | zero =>
    unfold h W
    simpa [P] using
      (fourier_gaussian_pi (b := 1) (by simp))
  | succ n ih =>
    let p := P n
    have hd : deriv (W p) = W (D p) := funext fun x => (dW p x).deriv
    have hx : Integrable (fun x : ℝ => x • W p x) := by
      convert L1 (X * p) using 1
      funext y
      simp [W, Complex.real_smul, mul_assoc]
    have hm := Real.deriv_fourier (L1 p) hx
    have ht := Real.fourier_deriv (L1 p) (fun x => (dW p x).differentiableAt)
      (by rw [hd]; exact L1 _)
    rw [hd] at ht
    change 𝓕 (W p) = fun x => (-Complex.I)^n * W p x at ih
    rw [ih] at ht hm
    funext x
    have hz := congrFun hm x
    rw [((dW p x).const_mul ((-Complex.I)^n)).deriv] at hz
    let m := fun y : ℝ => (-2 * (π:ℂ) * Complex.I * y) • W p y
    have hl : 𝓕 (W (A p)) x = Complex.I * 𝓕 m x - 𝓕 (W (D p)) x := by
      have hi (g : ℝ → ℂ) (hg : Integrable g) :
          Integrable (fun y : ℝ => Complex.exp (↑(-2 * π * y * x) * Complex.I) * g y) :=
        hg.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
          (by filter_upwards with y; simp [Complex.norm_exp])
      have hmi : Integrable m := by
        simpa [m, Complex.real_smul, mul_assoc] using hx.const_mul (-2 * (π:ℂ) * Complex.I)
      simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
      rw [← integral_const_mul, ← integral_sub ((hi m hmi).const_mul _) (hi _ (L1 _))]
      congr 1
      funext y
      rw [up]
      simp only [m, smul_eq_mul]
      ring_nf
      simp [Complex.I_sq]
    change 𝓕 (W (A p)) x = (-Complex.I)^(n+1) * W (A p) x
    rw [hl, ht, up, show 𝓕 m x = _ from hz.symm, pow_succ]
    ring

private lemma lower (n : ℕ) : B (P (n+1)) = C (4*π*(n+1:ℝ)) * P n := by
  have comm (p : ℝ[X]) : B (A p) = A (B p) + C (4*π)*p := by
    simp [B, A, derivative_mul]
    ring
  induction n with
  | zero => simp [P, B, A]
  | succ n ih =>
    rw [P, comm, ih, P]
    simp only [A, derivative_C_mul]
    simp only [Nat.cast_succ, map_mul, map_add, map_natCast, map_one]
    ring

private lemma prodI (p q : ℝ[X]) : Integrable (fun x => W p x * W q x) :=
  (L2w p).integrable_mul (L2w q)

private lemma adj (p q : ℝ[X]) :
    (∫ x, W (A p) x * W q x) = ∫ x, W p x * W (B q) x := by
  have hd (r : ℝ[X]) (x : ℝ) : fderiv ℝ (W r) x 1 = W (D r) x := by
    rw [fderiv_apply_one_eq_deriv, (dW r x).deriv]
  have hi := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (v := (1:ℝ)) (by simp_rw [hd]; exact prodI _ _) (by simp_rw [hd]; exact prodI _ _)
    (prodI p q) (fun x _ => (dW _ x).differentiableAt) (fun x _ => (dW _ x).differentiableAt)
  simp_rw [hd] at hi
  have he (x : ℝ) : W p x * W (B q) x =
      W (A p) x * W q x + (W (D p) x * W q x + W p x * W (D q) x) := by
    rw [up, down]
    ring
  simp_rw [he]
  rw [integral_add (prodI _ _) ((prodI _ _).add (prodI _ _) : Integrable (fun x => W (D p) x * W q x + W p x * W (D q) x)),
    integral_add (prodI _ _) (prodI _ _), hi, add_neg_cancel, add_zero]

private lemma ortho (n m : ℕ) :
    (∫ x, h n x * h m x) =
      if n = m then (4*(π:ℂ))^n * n.factorial / ↑(√2) else 0 := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero =>
      have he (x : ℝ) : h 0 x * h 0 x = ↑(exp (-(2*π)*x^2)) := by
        simp only [h, P, W, eval_one, one_mul, ← Complex.ofReal_mul, ← exp_add]
        ring_nf
      simp_rw [he]
      rw [integral_complex_ofReal, integral_gaussian, show π / (2*π) = 1/2 by field_simp,
        sqrt_div (by norm_num)]
      simp
    | succ m =>
      simp_rw [mul_comm (h 0 _)]
      change (∫ x, W (A (P m)) x * W (P 0) x) = _
      rw [adj]
      simp [B, P, W]
  | succ n ih =>
    change (∫ x, W (A (P n)) x * W (P m) x) = _
    rw [adj]
    cases m with
    | zero => simp [B, P, W]
    | succ m =>
      rw [lower]
      have he (x : ℝ) : W (P n) x * W (C (4*π*(m+1:ℝ)) * P m) x =
          (↑(4*π*(m+1:ℝ)) : ℂ) * (h n x * h m x) := by
        simp [h, W]; ring
      simp_rw [he]
      rw [integral_const_mul, ih]
      by_cases hn : n = m
      · subst m
        simp [Nat.factorial_succ, pow_succ]
        ring
      · simp [hn]

private lemma moments {f : ℝ → ℂ} (hf : MemLp f 2) (hz : ∀ n, (∫ x, h n x * f x) = 0)
    (p : ℝ[X]) : (∫ x, W p x * f x) = 0 := by
  let S : Polynomial.Sequence ℝ := ⟨P, fun i => by
    rw [degree_eq_natDegree (degreeP i).2, (degreeP i).1]⟩
  have hs : Submodule.span ℝ (range P) = ⊤ :=
    S.span fun i => isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (degreeP i).2)
  have hp : p ∈ Submodule.span ℝ (range P) := by rw [hs]; trivial
  have hi (q : ℝ[X]) : Integrable (fun x => W q x * f x) := (L2w q).integrable_mul hf
  induction hp using Submodule.span_induction with
  | mem q hq => obtain ⟨i,rfl⟩ := hq; exact hz i
  | zero => simp [W]
  | add q r _ _ hq hr =>
    have he (x : ℝ) : W (q+r) x * f x = W q x * f x + W r x * f x := by
      simp [W, add_mul]
    simp_rw [he]
    rw [integral_add (hi q) (hi r), hq, hr, add_zero]
  | smul c q _ hq =>
    have he (x : ℝ) : W (c • q) x * f x = (c:ℂ) * (W q x * f x) := by
      simp [W, mul_assoc]
    simp_rw [he]
    rw [integral_const_mul, hq, mul_zero]

private lemma majorant {f : ℝ → ℂ} (hf : MemLp f 2) (z : ℂ) :
    Integrable (fun x : ℝ => exp ‖z * (x:ℂ)‖ * ‖W 1 x * f x‖) := by
  have hm : MemLp (fun x : ℝ => exp (-(π/2)*x^2)) 2 := by
    apply (memLp_two_iff_integrable_sq_norm (Continuous.aestronglyMeasurable (by fun_prop))).mpr
    convert integrable_exp_neg_mul_sq pi_pos using 1
    funext x
    rw [norm_eq_abs, sq_abs, sq, ← exp_add]
    ring_nf
  apply ((hm.integrable_mul hf.norm).const_mul (exp (‖z‖^2/(2*π)))).mono'
    ((show Continuous (fun x : ℝ => exp ‖z * (x:ℂ)‖) by fun_prop).aestronglyMeasurable.mul
      ((L1 1).aestronglyMeasurable.mul hf.aestronglyMeasurable).norm)
  filter_upwards with x
  simp only [W, eval_one, one_mul, norm_mul, abs_norm, Complex.norm_real, norm_eq_abs,
    abs_of_pos (exp_pos _), Pi.mul_apply, ← mul_assoc, ← exp_add]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [exp_le_exp]
  have := sq_nonneg (‖z‖ - π * |x|)
  field_simp
  nlinarith [sq_abs x, congrArg (fun r : ℝ => π^2 * r) (sq_abs x)]
private lemma pair (g : 𝓢(ℝ, ℂ)) {f : ℝ → ℂ} (hf : Integrable f) :
    (∫ x, (𝓕 g) x • f x) = ∫ x, g x • 𝓕 f x := by
  simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner g.integrable hf)

private def test (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    𝓢(ℝ, ℂ) :=
  (hc.comp_left (g := Complex.ofReal) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)

private lemma unique {f : ℝ → ℂ} (hf : Integrable f) (hz : 𝓕 f = 0) :
    ∀ᵐ x, f x = 0 := by
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable
  intro g hg hc
  have h := pair (𝓕⁻ (test g hg hc)) hf
  rw [fourier_fourierInv_eq, hz] at h
  simpa [test, Complex.real_smul] using! h


set_option maxHeartbeats 650000 in
private lemma complete {f : ℝ → ℂ} (hf : MemLp f 2) (hz : ∀ n, (∫ x, h n x * f x) = 0) :
    ∀ᵐ x, f x = 0 := by
  let u := fun x => W 1 x * f x
  have hu : Integrable u := (L2w 1).integrable_mul hf
  have ht : 𝓕 u = 0 := by
    funext t
    let z := -2 * (π:ℂ) * t * Complex.I
    let F := fun (n : ℕ) (x : ℝ) => (z * x)^n / (n.factorial : ℂ) * u x
    let G := fun (n : ℕ) (x : ℝ) => ‖z * (x:ℂ)‖^n / n.factorial * ‖u x‖
    have hg (x : ℝ) : HasSum (fun n => G n x) (exp ‖z * (x:ℂ)‖ * ‖u x‖) := by
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.expSeries_div_hasSum_exp ‖z * (x:ℂ)‖).mul_right (‖u x‖)
    have hs : HasSum (fun n => ∫ x, F n x) (∫ x : ℝ, Complex.exp (z*x) * u x) := by
      apply hasSum_integral_of_dominated_convergence (F := F) G
      · intro n
        exact (show Continuous (fun x : ℝ => (z * x)^n / (n.factorial : ℂ)) by
          fun_prop).aestronglyMeasurable.mul hu.aestronglyMeasurable
      · intro n
        filter_upwards with x
        simp [F, G, norm_pow]
      · exact Eventually.of_forall fun x => (hg x).summable
      · simp_rw [(hg _).tsum_eq]
        exact majorant hf z
      · filter_upwards with x
        rw [Complex.exp_eq_exp_ℂ]
        exact (NormedSpace.expSeries_div_hasSum_exp (z * (x:ℂ))).mul_right (u x)
    have he (n : ℕ) : (∫ x, F n x) = 0 := by
      have e (x : ℝ) : F n x = z^n / n.factorial * (W (X^n) x * f x) := by
        simp [F, u, W, mul_pow]
        ring
      simp_rw [e]
      rw [integral_const_mul, moments hf hz, mul_zero]
    simp_rw [he] at hs
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine Eq.trans ?_ (hs.unique hasSum_zero)
    congr 1
    funext x
    unfold z
    rw [smul_eq_mul]
    push_cast
    ring_nf
  filter_upwards [unique hu ht] with x hx
  exact (mul_eq_zero.mp hx).resolve_left (by simp [W])

/-- ana.transform.hermite.proof (a,b). The Gaussian ladder, its Fourier
eigenvalues, lowering factors and all bilinear integrals. -/
theorem ladder (n : ℕ) :
    (∀ x, h 0 x = ↑(exp (-π*x^2))) ∧
    (∀ x, h (n+1) x = 2*π*x*h n x - deriv (h n) x) ∧
    (P n).degree = n ∧ (∀ x, h n x = ↑((P n).eval x * exp (-π*x^2))) ∧
    (∀ x, 𝓕 (h n) x = (-Complex.I)^n * h n x) ∧
    (∀ x, 2*π*x*h (n+1) x + deriv (h (n+1)) x = 4*π*(n+1:ℂ)*h n x) ∧
    (∀ m, (∫ x, h n x * h m x) =
      if n = m then (4*(π:ℂ))^n * n.factorial / ↑(√2) else 0) := by
  refine ⟨by simp [h, W, P], ?_, ?_, fun _ => rfl, congrFun (eigen n), ?_, ortho n⟩
  · intro x
    unfold h
    rw [P, up, (dW _ x).deriv]
  · rw [degree_eq_natDegree (degreeP n).2, (degreeP n).1]
  · intro x
    unfold h
    rw [(dW _ x).deriv, ← down, lower]
    simp [W]; ring

private abbrev E := Lp ℂ 2 (volume : Measure ℝ)
def v (n : ℕ) : E := (L2w (P n)).toLp _
private lemma pairing (n : ℕ) (f : E) : inner ℂ (v n) f = ∫ x, h n x * f x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(L2w (P n)).coeFn_toLp] with x hx
  rw [show v n x = _ from hx, RCLike.inner_apply, mul_comm]
  simp only [W, h, Complex.conj_ofReal]

private lemma gram (n m : ℕ) : inner ℂ (v n) (v m) =
    if n = m then (4*(π:ℂ))^n * n.factorial / ↑(√2) else 0 := by
  rw [pairing, ← ortho]
  apply integral_congr_ae
  filter_upwards [(L2w (P m)).coeFn_toLp] with x hx
  rw [show v m x = h m x from hx]

private lemma nz (n : ℕ) : ‖v n‖ ≠ 0 := by
  intro hn
  have H := gram n n
  rw [norm_eq_zero.mp hn, inner_zero_right, ite_eq_left rfl] at H
  exact (div_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr pi_ne_zero))) (by exact_mod_cast n.factorial_ne_zero))
    (Complex.ofReal_ne_zero.mpr (by positivity))) H.symm

/-- ana.transform.hermite.proof (c). The normalized Hermite functions are
a Hilbert basis, by moment vanishing and Fourier uniqueness. -/
theorem basis : ∃ b : HilbertBasis ℕ ℂ E, ∀ n, b n = (‖v n‖ : ℂ)⁻¹ • v n := by
  let e := fun n => (‖v n‖ : ℂ)⁻¹ • v n
  have he : Orthonormal ℂ e := by
    constructor
    · intro n
      simp [e, norm_smul, inv_mul_cancel₀ (nz n)]
    · intro n m hnm
      simp [e, inner_smul_left, inner_smul_right, gram, hnm]
  have hc : (Submodule.span ℂ (range e))ᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro f hf
    have hz (n : ℕ) : (∫ x, h n x * f x) = 0 := by
      have hh := (Submodule.mem_orthogonal _ _).mp hf (e n)
        (Submodule.subset_span (mem_range_self n))
      rw [← pairing]
      simpa [e, inner_smul_left, nz n] using hh
    change f = 0
    apply Lp.ext
    refine EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
    exact complete (Lp.memLp f) hz
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot he hc, ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact fun _ => rfl

end Arche.Lessons.Transform.Hermite
