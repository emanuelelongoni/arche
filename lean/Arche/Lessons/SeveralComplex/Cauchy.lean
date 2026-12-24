import Mathlib
import Arche.Lessons.ComplexAnalysis.CauchyFormula
import TauCeti.Analysis.Analytic.MultiIndex.Coeff
import TauCeti.Analysis.SpecificLimits.Normed

namespace Arche.Lessons.SeveralComplex.Cauchy
noncomputable section
open Real Complex Metric Function Set Filter MeasureTheory
open scoped Topology ContDiff

variable {n : ℕ}
abbrev Point (n : ℕ) := Fin n → ℂ

def closedPoly (a : Point n) (r : ℝ) := {x : Point n | ∀ j, dist (x j) (a j) ≤ r}
def openPoly (a : Point n) (r : ℝ) := {x : Point n | ∀ j, dist (x j) (a j) < r}

/-- Continuous, and holomorphic in each variable when the others are fixed. -/
def holomorphic (U : Set (Point n)) (f : Point n → ℂ) :=
  ContinuousOn f U ∧ ∀ x ∈ U, ∀ j, DifferentiableAt ℂ (fun t => f (update x j t)) (x j)

/-- The repeated integral over |ζ₁-a₁| = r, ..., |ζₙ-aₙ| = r, the last variable innermost. -/
def repeated : (n : ℕ) → (Point n → ℂ) → Point n → ℝ → ℂ
  | 0, f, a, _ => f a
  | n+1, f, a, r => ∮ t in C(a 0, r), repeated n (fun y => f (Fin.cons t y)) (Fin.tail a) r

lemma repeated_const_mul (c : ℂ) (f : Point n → ℂ) (a : Point n) (r : ℝ) :
    repeated n (fun x => c * f x) a r = c * repeated n f a r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [repeated, ih]
    exact circleIntegral.integral_const_mul _ _ _ _

def torus (a : Point n) (r : ℝ) := {x : Point n | ∀ j, x j ∈ sphere (a j) r}

lemma repeated_congr {f g : Point n → ℂ} {a : Point n} {r : ℝ} (hr : 0 ≤ r)
    (h : EqOn f g (torus a r)) : repeated n f a r = repeated n g a r := by
  induction n with
  | zero => exact h (fun j => j.elim0)
  | succ n ih =>
    apply circleIntegral.integral_congr hr
    intro t ht
    exact ih fun y hy => h (Fin.cases ht hy)

lemma cons_closed {a : Point (n+1)} {r : ℝ} {t : ℂ} {y : Point n} (ht : dist t (a 0) ≤ r)
    (hy : y ∈ closedPoly (Fin.tail a) r) : (Fin.cons t y : Point (n+1)) ∈ closedPoly a r :=
  Fin.cases ht hy

lemma holomorphic.slice {U : Set (Point (n+1))} {f : Point (n+1) → ℂ} (hf : holomorphic U f)
    (t : ℂ) : holomorphic {y : Point n | (Fin.cons t y : Point (n+1)) ∈ U}
      (fun y => f (Fin.cons t y)) := by
  refine ⟨hf.1.comp (by fun_prop) fun _ h => h, fun y hy j => ?_⟩
  simpa only [Fin.cons_update, Fin.cons_succ] using hf.2 _ hy j.succ

/-- ana.several-complex.cauchy.proof, step 1: the formula in the first variable, and then for
each value of it the formula in the others. -/
theorem formula {U : Set (Point n)} (ho : IsOpen U) {f : Point n → ℂ} {a z : Point n} {r : ℝ}
    (hr : 0 < r) (hf : holomorphic U f) (hU : closedPoly a r ⊆ U) (hz : z ∈ openPoly a r) :
    f z = ((2 * π * I : ℂ) ^ n)⁻¹ * repeated n (fun ζ => f ζ / ∏ j, (ζ j - z j)) a r := by
  induction n with
  | zero => simp [repeated, Subsingleton.elim a z]
  | succ n ih =>
    have tl : Fin.tail z ∈ openPoly (Fin.tail a) r := fun j => hz j.succ
    have inner : ∀ t ∈ sphere (a 0) r,
        repeated n (fun y => f (Fin.cons t y) /
          ∏ j, ((Fin.cons t y : Point (n+1)) j - z j)) (Fin.tail a) r =
        (2 * π * I : ℂ) ^ n * (f (Fin.cons t (Fin.tail z)) / (t - z 0)) := by
      intro t ht
      have sub : closedPoly (Fin.tail a) r ⊆ {y | (Fin.cons t y : Point (n+1)) ∈ U} :=
        fun y hy => hU (cons_closed (mem_sphere.mp ht).le hy)
      have H := ih (ho.preimage (by fun_prop : Continuous fun y : Point n =>
        (Fin.cons t y : Point (n+1)))) (hf.slice t) sub tl
      have e : (fun y : Point n => f (Fin.cons t y) /
          ∏ j, ((Fin.cons t y : Point (n+1)) j - z j)) =
          fun y => (t - z 0)⁻¹ * (f (Fin.cons t y) / ∏ j, (y j - Fin.tail z j)) := by
        funext y
        simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail]
        rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]
        ring
      rw [e, repeated_const_mul, H, mul_comm (t - z 0)⁻¹, div_eq_mul_inv, ← mul_assoc,
        mul_inv_cancel_left₀ (pow_ne_zero _ two_pi_I_ne_zero)]
    let V := {t : ℂ | (Fin.cons t (Fin.tail z) : Point (n+1)) ∈ U}
    have oV : IsOpen V := ho.preimage (by fun_prop)
    have dV : DifferentiableOn ℂ (fun t => f (Fin.cons t (Fin.tail z))) V := by
      intro t ht
      have := hf.2 _ ht 0
      simp only [Fin.update_cons_zero, Fin.cons_zero] at this
      exact this.differentiableWithinAt
    have one := (ComplexAnalysis.CauchyFormula.cauchyFormula oV dV hr
      (fun t ht => hU (cons_closed ht fun j => (tl j).le))).2.1 (z 0)
        (by rw [← dist_eq_norm]; exact hz 0)
    simp only [Fin.cons_self_tail] at one
    rw [repeated, circleIntegral.integral_congr hr.le inner, circleIntegral.integral_const_mul,
      one, pow_succ, mul_inv]
    have ne := pow_ne_zero n two_pi_I_ne_zero
    field_simp

/-! ### Step 2 -/

lemma torusMap_mem (a : Point n) {r : ℝ} (hr : 0 ≤ r) (θ : Fin n → ℝ) :
    torusMap a (fun _ => r) θ ∈ torus a r := fun j => circleMap_mem_sphere (a j) hr (θ j)

lemma continuous_torusMap (a : Point n) (r : ℝ) : Continuous (torusMap a fun _ => r) :=
  continuous_pi fun j => (continuous_circleMap (a j) r).comp (continuous_apply j)

/-- Combine the repeated integral of a continuous function to one integral over the torus. -/
lemma repeated_eq {g : Point n → ℂ} {a : Point n} {r : ℝ} (hr : 0 ≤ r)
    (hg : ContinuousOn g (torus a r)) :
    repeated n g a r = ∯ x in T(a, fun _ => r), g x := by
  induction n with
  | zero => exact (torusIntegral_dim0 _ _ _).symm
  | succ n ih =>
    have ti : TorusIntegrable g a (fun _ => r) :=
      (hg.comp_continuous (continuous_torusMap a r) (torusMap_mem a hr)).integrableOn_Icc
    rw [torusIntegral_succ ti]
    apply circleIntegral.integral_congr hr
    intro t ht
    exact ih (hg.comp (by fun_prop) fun y hy => Fin.cases ht hy)

/-- The coefficient of (z-a)^k as a repeated integral. -/
def coeff (f : Point n → ℂ) (a : Point n) (r : ℝ) (k : Fin n → ℕ) : ℂ :=
  ((2 * π * I : ℂ) ^ n)⁻¹ * repeated n (fun ζ => f ζ / ∏ j, (ζ j - a j) ^ (k j + 1)) a r

lemma torus_sub {a x : Point n} {r : ℝ} (hx : x ∈ torus a r) (j : Fin n) :
    ‖x j - a j‖ = r := by rw [← dist_eq_norm]; exact mem_sphere.mp (hx j)

lemma torus_ne {a x : Point n} {r : ℝ} (hr : 0 < r) (hx : x ∈ torus a r) (j : Fin n) :
    x j - a j ≠ 0 := norm_pos_iff.mp ((torus_sub hx j).symm ▸ hr)

lemma torus_closed {a : Point n} {r : ℝ} : torus a r ⊆ closedPoly a r :=
  fun _ hx j => (mem_sphere.mp (hx j)).le

lemma kernel_cont {f : Point n → ℂ} {a : Point n} {r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (torus a r)) (k : Fin n → ℕ) :
    ContinuousOn (fun ζ => f ζ / ∏ j, (ζ j - a j) ^ (k j + 1)) (torus a r) :=
  hf.div (by fun_prop) fun _ hx =>
    Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (torus_ne hr hx j)

/-- The bound for the coefficients in (b). -/
theorem coeff_bound {f : Point n → ℂ} {a : Point n} {r M : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (torus a r)) (hM : ∀ z ∈ closedPoly a r, ‖f z‖ ≤ M) (k : Fin n → ℕ) :
    ‖coeff f a r k‖ ≤ M * r⁻¹ ^ (∑ j, k j) := by
  rw [coeff, repeated_eq hr.le (kernel_cont hr hf k)]
  have b (θ : Fin n → ℝ) : ‖f (torusMap a (fun _ => r) θ) /
      ∏ j, (torusMap a (fun _ => r) θ j - a j) ^ (k j + 1)‖ ≤ M * (r⁻¹ ^ (∑ j, k j) * r⁻¹ ^ n) := by
    have hx := torusMap_mem a hr.le θ
    rw [norm_div, norm_prod]
    simp only [norm_pow, torus_sub hx]
    rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, div_eq_mul_inv, ← inv_pow, pow_add]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    gcongr
    exact hM _ (torus_closed hx)
  have H := norm_torusIntegral_le_of_norm_le_const
    (f := fun ζ : Point n => f ζ / ∏ j, (ζ j - a j) ^ (k j + 1)) b
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left H (norm_nonneg _)).trans_eq ?_
  simp only [norm_inv, norm_pow, norm_mul, norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos pi_pos, abs_of_pos hr, Complex.norm_ofNat, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  have := pi_pos
  rw [inv_pow r n]
  field_simp

/-- ana.several-complex.cauchy.proof, step 2: expand each factor of the kernel into a geometric
series and integrate the product series term by term. -/
theorem series {U : Set (Point n)} (ho : IsOpen U) {f : Point n → ℂ} {a z : Point n} {r : ℝ}
    (hr : 0 < r) (hf : holomorphic U f) (hU : closedPoly a r ⊆ U) (hz : z ∈ openPoly a r) :
    HasSum (fun k : Fin n → ℕ => coeff f a r k * ∏ j, (z j - a j) ^ k j) (f z) := by
  have cf := hf.1.mono (torus_closed.trans hU)
  let T := torusMap a fun _ => r
  have mT (θ : Fin n → ℝ) : T θ ∈ torus a r := torusMap_mem a hr.le θ
  let q : Fin n → ℝ := fun j => ‖z j - a j‖ / r
  have hq (j) : ‖q j‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity), div_lt_one hr, ← dist_eq_norm]; exact hz j
  have sq : Summable fun k : Fin n → ℕ => ∏ j, q j ^ k j :=
    (TauCeti.hasSum_prod_geometric_of_norm_lt_one hq).summable
  let J := fun θ : Fin n → ℝ => ∏ j : Fin n, (r : ℂ) * exp (θ j * I) * I
  let F := fun (k : Fin n → ℕ) (ζ : Point n) =>
    (∏ j, (z j - a j) ^ k j) * (f ζ / ∏ j, (ζ j - a j) ^ (k j + 1))
  have cT := continuous_torusMap a r
  have cfT : Continuous fun θ => f (T θ) := cf.comp_continuous cT mT
  have expand (x) (hx : x ∈ torus a r) : HasSum (fun k => F k x) (f x / ∏ j, (x j - z j)) := by
    have h := (TauCeti.hasSum_prod_geometric_div (z := fun j => x j - a j) (w := fun j => z j - a j)
      (fun j => by simpa only [torus_sub hx, ← dist_eq_norm] using hz j)).mul_left (f x)
    convert h using 1
    · funext k
      simp only [F, div_pow, div_div, ← pow_succ, Finset.prod_div_distrib]
      ring
    · simp only [sub_sub_sub_cancel_right, Finset.prod_inv_distrib, div_eq_mul_inv]
  have size (k) (x) (hx : x ∈ torus a r) : ‖F k x‖ = ‖f x‖ * r⁻¹ ^ n * ∏ j, q j ^ k j := by
    simp only [F, norm_mul, norm_div, norm_prod, norm_pow, torus_sub hx, q, div_pow,
      Finset.prod_div_distrib, pow_succ, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, inv_pow]
    field_simp
  have sJ (θ) : ‖J θ‖ = r ^ n := by
    simp [J, norm_prod, abs_of_pos hr]
  have cF (k) : ContinuousOn (F k) (torus a r) := continuousOn_const.mul (kernel_cont hr cf k)
  have swap : HasSum (fun k => ∯ x in T(a, fun _ => r), F k x)
      (∯ x in T(a, fun _ => r), f x / ∏ j, (x j - z j)) := by
    unfold torusIntegral
    apply hasSum_integral_of_dominated_convergence
      (fun k θ => ‖f (T θ)‖ * ∏ j, q j ^ k j)
    · intro k
      have : Continuous fun θ => F k (T θ) := (cF k).comp_continuous cT mT
      have cJ : Continuous J := by fun_prop
      exact (cJ.smul this).aestronglyMeasurable
    · intro k
      refine ae_of_all _ fun θ => ?_
      change ‖J θ • F k (T θ)‖ ≤ _
      rw [norm_smul, sJ, size k _ (mT θ)]
      rw [inv_pow]
      apply le_of_eq
      field_simp
    · exact ae_of_all _ fun θ => sq.mul_left _
    · simp only [tsum_mul_left]
      exact (cfT.norm.mul continuous_const).integrableOn_Icc
    · exact ae_of_all _ fun θ => (expand _ (mT θ)).const_smul _
  have whole : ContinuousOn (fun x => f x / ∏ j, (x j - z j)) (torus a r) :=
    cf.div (by fun_prop) fun x hx => Finset.prod_ne_zero_iff.mpr fun j _ e => by
      have h := hz j
      rw [← sub_eq_zero.mp e, mem_sphere.mp (hx j)] at h
      exact lt_irrefl _ h
  rw [formula ho hr hf hU hz, repeated_eq hr.le whole]
  convert swap.mul_left ((2 * π * I : ℂ) ^ n)⁻¹ using 1
  funext k
  simp only [F, torusIntegral_const_mul]
  rw [coeff, repeated_eq hr.le (kernel_cont hr cf k)]
  ring

lemma bounded {a : Point n} {r : ℝ} {f : Point n → ℂ} (hf : ContinuousOn f (closedPoly a r)) :
    ∃ M, ∀ z ∈ closedPoly a r, ‖f z‖ ≤ M := by
  have e : closedPoly a r = univ.pi fun j => closedBall (a j) r := by
    ext x; simp [closedPoly]
  rw [e] at hf ⊢
  exact (isCompact_univ_pi fun j => isCompact_closedBall (a j) r).exists_bound_of_continuousOn hf

/-- The series in (b) converges absolutely, uniformly on smaller polydiscs. -/
theorem absolutely {f : Point n → ℂ} {a : Point n} {r s : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (closedPoly a r)) (hs : 0 ≤ s) (hsr : s < r) :
    Summable fun k : Fin n → ℕ => ‖coeff f a r k‖ * s ^ (∑ j, k j) := by
  obtain ⟨M, hM⟩ := bounded hf
  have q : ‖s / r‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]; exact (div_lt_one hr).mpr hsr
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((TauCeti.hasSum_prod_geometric_of_norm_lt_one (fun _ : Fin n => q)).summable.mul_left M)
  refine (mul_le_mul_of_nonneg_right (coeff_bound hr (hf.mono torus_closed) hM k)
    (by positivity)).trans_eq ?_
  rw [Finset.prod_pow_eq_pow_sum, div_pow, inv_pow]
  ring

/-- "Power series can be differentiated term by term": the series is the Taylor series of f. The
coefficients c_k are recorded by `mvCoeff`, so they do not depend on r. -/
theorem taylor {U : Set (Point n)} (ho : IsOpen U) {f : Point n → ℂ} {a : Point n} {r s : ℝ}
    (hf : holomorphic U f) (hU : closedPoly a r ⊆ U) (hs : 0 < s) (hsr : s < r) :
    ∃ p : FormalMultilinearSeries ℂ (Point n) ℂ,
      HasFPowerSeriesOnBall f p a (ENNReal.ofReal s) ∧ ∀ k, p.mvCoeff k = coeff f a r k := by
  have hr := hs.trans hsr
  have es : ((s.toNNReal : NNReal) : ℝ) = s := Real.coe_toNNReal _ hs.le
  refine TauCeti.exists_hasFPowerSeriesOnBall_of_hasSum (Real.toNNReal_pos.mpr hs)
    (by rw [es]; exact absolutely hr (hf.1.mono hU) hs.le hsr) fun y hy => ?_
  rw [es] at hy
  have H := series ho (z := a + y) hr hf hU fun j => by
    simpa using ((norm_le_pi_norm y j).trans_lt hy).trans hsr
  simpa [mul_comm] using H

lemma polyNhds {U : Set (Point n)} (ho : IsOpen U) {a : Point n} (ha : a ∈ U) :
    ∃ r, 0 < r ∧ closedPoly a r ⊆ U := by
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds ha)
  exact ⟨r, hr, fun x hx => h (mem_closedBall.mpr ((dist_pi_le_iff hr.le).mpr hx))⟩

/-- The two notions of a holomorphic function on an open set agree. -/
theorem analytic_iff {U : Set (Point n)} (ho : IsOpen U) {f : Point n → ℂ} :
    holomorphic U f ↔ AnalyticOnNhd ℂ f U := by
  refine ⟨fun hf a ha => ?_, fun hf => ⟨hf.continuousOn, fun x hx j => ?_⟩⟩
  · obtain ⟨r, hr, h⟩ := polyNhds ho ha
    obtain ⟨p, hp, _⟩ := taylor ho hf h (half_pos hr) (half_lt_self hr)
    exact hp.analyticAt
  · have h : DifferentiableAt ℂ f (update x j (x j)) := by
      rw [update_eq_self]; exact (hf x hx).differentiableAt
    exact h.comp (x j) (hasFDerivAt_update x (x j)).differentiableAt

/-- The coefficient c_k, times k₁!⋯kₙ!, is a partial derivative of f at a. -/
theorem coeff_deriv {U : Set (Point n)} (ho : IsOpen U) {f : Point n → ℂ} {a : Point n} {r : ℝ}
    (hr : 0 < r) (hf : holomorphic U f) (hU : closedPoly a r ⊆ U) (k : Fin n → ℕ) :
    ∃ v : Fin (∑ j, k j) → Point n,
      (∏ j, ((k j).factorial : ℂ)) * coeff f a r k = iteratedFDeriv ℂ (∑ j, k j) f a v := by
  obtain ⟨p, hp, hc⟩ := taylor ho hf hU (half_pos hr) (half_lt_self hr)
  obtain ⟨v, hv⟩ := TauCeti.exists_forall_card_filter_eq (α := Fin (∑ j, k j))
    (d := k) (by simp)
  refine ⟨fun i => Pi.single (v i) 1, ?_⟩
  rw [hp.iteratedFDeriv_eq_sum_of_completeSpace, ← p.prod_factorial_smul_mvCoeff v (α := k)
    (by simpa [Fintype.card_subtype] using hv), hc]
  simp

lemma coeff_radius {U V : Set (Point n)} (ho : IsOpen U) (hv : IsOpen V) {f : Point n → ℂ}
    {a : Point n} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hf : holomorphic U f)
    (hg : holomorphic V f) (hU : closedPoly a r ⊆ U) (hV : closedPoly a s ⊆ V) :
    coeff f a r = coeff f a s := by
  obtain ⟨p, hp, hc⟩ := taylor ho hf hU (half_pos hr) (half_lt_self hr)
  obtain ⟨q, hq, hd⟩ := taylor hv hg hV (half_pos hs) (half_lt_self hs)
  funext k
  rw [← hc, ← hd]
  exact hp.hasFPowerSeriesAt.mvCoeff_eq_of_eventuallyEq hq.hasFPowerSeriesAt EventuallyEq.rfl k

/-- ana.several-complex.cauchy.proof, step 3: the points near which f = 0 form an open set that
contains its limits in U, as all derivatives are continuous. -/
theorem zeros {U : Set (Point n)} (ho : IsOpen U) (hc : IsConnected U) {f : Point n → ℂ}
    (hf : holomorphic U f) {W : Set (Point n)} (oW : IsOpen W) (nW : W.Nonempty) (hW : W ⊆ U)
    (h0 : EqOn f 0 W) : EqOn f 0 U := by
  let V := {a : Point n | ∀ᶠ x in 𝓝 a, f x = 0}
  have oV : IsOpen V := isOpen_setOfPred_eventually_nhds
  have an := (analytic_iff ho).mp hf
  have sub : U ⊆ V := by
    apply hc.isPreconnected.subset_of_closure_inter_subset oV
    · obtain ⟨w, hw⟩ := nW
      exact ⟨w, hW hw, mem_of_superset (oW.mem_nhds hw) h0⟩
    rintro a ⟨hcl, ha⟩
    have derivs (m : ℕ) : iteratedFDeriv ℂ m f a = 0 := by
      have ct : ContinuousAt (iteratedFDeriv ℂ m f) a := (an.iteratedFDeriv m a ha).continuousAt
      by_contra ne
      obtain ⟨x, hx, xV⟩ := (mem_closure_iff_nhds.mp hcl) _ (ct.eventually_ne ne)
      apply hx
      have e : f =ᶠ[𝓝 x] fun _ => 0 := xV
      rw [(e.iteratedFDeriv ℂ m).eq_of_nhds]
      simp
    obtain ⟨r, hr, hU⟩ := polyNhds ho ha
    have cz (k : Fin n → ℕ) : coeff f a r k = 0 := by
      obtain ⟨v, hv⟩ := coeff_deriv ho hr hf hU k
      rw [derivs] at hv
      refine (mul_eq_zero.mp (hv.trans (by simp))).resolve_left ?_
      exact Finset.prod_ne_zero_iff.mpr fun j _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    refine mem_of_superset (ball_mem_nhds a hr) fun z hz => ?_
    have H := series ho hr hf hU (z := z) ((dist_pi_lt_iff hr).mp (mem_ball.mp hz))
    simp only [cz, zero_mul] at H
    exact H.unique hasSum_zero
  exact fun x hx => (sub hx).self_of_nhds

/-- ana.several-complex.cauchy.proof: Cauchy's formula with a repeated integral, the absolutely
convergent power series with the bound for its coefficients, smoothness, and the identity
theorem. -/
theorem cauchy {U : Set (Point n)} (ho : IsOpen U) {f : Point n → ℂ} (hf : holomorphic U f) :
    (∀ (a : Point n) (r : ℝ), 0 < r → closedPoly a r ⊆ U →
      (∀ z ∈ openPoly a r,
        f z = ((2 * π * I : ℂ) ^ n)⁻¹ * repeated n (fun ζ => f ζ / ∏ j, (ζ j - z j)) a r) ∧
      ∃ c : (Fin n → ℕ) → ℂ,
        (∀ z ∈ openPoly a r, (Summable fun k => ‖c k * ∏ j, (z j - a j) ^ k j‖) ∧
          HasSum (fun k => c k * ∏ j, (z j - a j) ^ k j) (f z)) ∧
        ∀ M, (∀ z ∈ closedPoly a r, ‖f z‖ ≤ M) → ∀ k, ‖c k‖ ≤ M * r⁻¹ ^ (∑ j, k j)) ∧
    ContDiffOn ℝ ∞ f U ∧
    (IsConnected U → ∀ W ⊆ U, IsOpen W → W.Nonempty → EqOn f 0 W → EqOn f 0 U) := by
  refine ⟨fun a r hr hU => ⟨fun z hz => formula ho hr hf hU hz, coeff f a r, fun z hz => ?_,
    fun M hM k => coeff_bound hr (hf.1.mono (torus_closed.trans hU)) hM k⟩, ?_,
    fun hc W hW oW nW h0 => zeros ho hc hf oW nW hW h0⟩
  · have H := series ho hr hf hU hz
    exact ⟨H.summable.norm, H⟩
  · exact (((analytic_iff ho).mp hf).contDiffOn ho.uniqueDiffOn).restrict_scalars ℝ

end
end Arche.Lessons.SeveralComplex.Cauchy
