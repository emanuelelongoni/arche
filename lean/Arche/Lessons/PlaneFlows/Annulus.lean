import Arche.Lessons.PlaneFlows.PoincareBendixson
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Certificate of `x.ana.plane-flows.annulus.solution`. The point `(x, y)` is `x + iy ∈ ℂ`. -/

open Set Filter Topology Metric Complex
namespace Arche.Lessons.PlaneFlows.Annulus

/-- The right side of the system. -/
noncomputable def f (z : ℂ) : ℂ :=
  ⟨z.re - z.im - z.re * (z.re^2 + 2 * z.im^2), z.re + z.im - z.im * (z.re^2 + 2 * z.im^2)⟩

/-- `x² + 2y²`. -/
def m (z : ℂ) : ℝ := z.re^2 + 2 * z.im^2

/-- The ellipse. -/
def ellipse : Set ℂ := {z | 5 * z.re^2 - 2 * (z.re * z.im) + 7 * z.im^2 = 4}

lemma f_eq (z : ℂ) : f z = ((1 - m z : ℝ) + I) * z := by
  apply Complex.ext <;>
    simp only [f, mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im] <;>
    unfold m <;> ring

lemma smooth : ContDiff ℝ 1 f := by
  have h1 : ContDiff ℝ 1 (fun z : ℂ => z.re) := reCLM.contDiff
  have h2 : ContDiff ℝ 1 (fun z : ℂ => z.im) := imCLM.contDiff
  have hm : ContDiff ℝ 1 m := by unfold m; fun_prop
  have h3 : ContDiff ℝ 1 fun z : ℂ => ((1 - m z : ℝ) : ℂ) :=
    ofRealCLM.contDiff.comp (contDiff_const.sub hm)
  rw [show f = fun z => ((1 - m z : ℝ) + I) * z from funext f_eq]
  fun_prop

/-- Step 1: the square of the radius along a solution. -/
lemma radius {x : ℝ → ℂ} {J : Set ℝ} (hx : IsSol f univ x J) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fun t => normSq (x t)) (2 * normSq (x t) * (1 - m (x t))) J t := by
  have a := reCLM.hasFDerivAt.comp_hasDerivWithinAt t (hx t ht).2
  have b := imCLM.hasFDerivAt.comp_hasDerivWithinAt t (hx t ht).2
  have := (a.mul a).add (b.mul b)
  refine this.congr_deriv ?_
  simp [f, m, normSq_apply]
  ring

lemma m_low (z : ℂ) : normSq z ≤ m z := by
  rw [normSq_apply, m]; nlinarith [sq_nonneg z.im]

lemma m_high (z : ℂ) : m z ≤ 2 * normSq z := by
  rw [normSq_apply, m]; nlinarith [sq_nonneg z.re]

/-- The only equilibrium is the origin. -/
lemma equilibrium {z : ℂ} (h : f z = 0) : z = 0 := by
  rw [f_eq, mul_eq_zero] at h
  rcases h with h | h
  · have := congrArg im h
    simp at this
  · exact h

/-- Step 2: the ring is not left. -/
lemma stay {x : ℝ → ℂ} {T a b : ℝ} (hx : IsSol f univ x (Icc 0 T)) (ha : 0 < a) (ha' : a < 1/2)
    (hb : 1 < b) (h0 : normSq (x 0) ∈ Icc a b) : ∀ t ∈ Icc 0 T, normSq (x t) ∈ Icc a b := by
  intro t ht
  constructor
  · have := Shared.barrier (g := fun t => -normSq (x t)) (B := -a)
      (fun t ht => (radius hx ht).neg) (by simpa using h0.1) (fun t _ e => by
        have e' : normSq (x t) = a := by linarith
        have := m_high (x t)
        rw [e'] at this ⊢
        nlinarith) t ht
    simpa using this
  · exact Shared.barrier (fun t ht => radius hx ht) h0.2 (fun t _ e => by
        have := m_low (x t)
        rw [e] at this ⊢
        nlinarith) t ht

/-- The ring. -/
def ring_ (a b : ℝ) : Set ℂ := {z | normSq z ∈ Icc a b}

lemma ring_compact (a b : ℝ) : IsCompact (ring_ a b) := by
  refine (isCompact_closedBall (0:ℂ) (Real.sqrt b)).of_isClosed_subset
    (isClosed_Icc.preimage continuous_normSq) fun z hz => ?_
  rw [mem_closedBall_zero_iff, ← Real.sqrt_sq (norm_nonneg z), ← normSq_eq_norm_sq]
  exact Real.sqrt_le_sqrt hz.2

lemma ring_exists {y : ℂ} (hy : y ≠ 0) : ∃ a b, 0 < a ∧ a < 1/2 ∧ 1 < b ∧ y ∈ ring_ a b := by
  have := normSq_pos.2 hy
  refine ⟨min (normSq y) (1/4), max (normSq y) 2, by positivity,
    (min_le_right _ _).trans_lt (by norm_num), lt_of_lt_of_le (by norm_num) (le_max_right _ _),
    min_le_left _ _, le_max_left _ _⟩

lemma exists_sol {y : ℂ} (hy : y ≠ 0) : ∃ x, IsSol f univ x (Ici 0) ∧ x 0 = y := by
  obtain ⟨a, b, ha, ha', hb, hm⟩ := ring_exists hy
  obtain ⟨x, hx, h0, -⟩ := exists_forward isOpen_univ smooth.contDiffOn (ring_compact a b)
    (subset_univ _) hm fun T _ x hx h0 => stay hx ha ha' hb (by rw [h0]; exact hm)
  exact ⟨x, hx, h0⟩

lemma limit {x : ℝ → ℂ} (hx : IsSol f univ x (Ici 0)) (h0 : x 0 ≠ 0) :
    ClosedOrbit f univ (omega x) := by
  obtain ⟨a, b, ha, ha', hb, hm⟩ := ring_exists h0
  have hK : ∀ t, 0 ≤ t → x t ∈ ring_ a b := fun t ht =>
    stay (hx.mono Icc_subset_Ici_self) ha ha' hb hm t ⟨ht, le_rfl⟩
  refine (PoincareBendixson.poincareBendixson isOpen_univ smooth.contDiffOn).1 x _ hx
    (ring_compact a b) (subset_univ _) hK fun c hc he => ?_
  have := LimitSets.subset (ring_compact a b).isClosed hK hc
  rw [equilibrium he.2] at this
  have := this.1
  simp only [map_zero] at this
  linarith

/-! ### Step 3 -/

/-- The special solution of the linear equation for `1/r²`. -/
noncomputable def q₀ (θ : ℝ) : ℝ := 3/2 - (Real.cos (2*θ) + Real.sin (2*θ)) / 4

lemma q₀_pos (θ : ℝ) : 0 < q₀ θ := by
  unfold q₀; linarith [Real.cos_le_one (2*θ), Real.sin_le_one (2*θ)]

lemma q₀_deriv (θ : ℝ) :
    HasDerivAt q₀ (-2 * q₀ θ + 2 + 2 * Real.sin θ ^ 2) θ := by
  have h2 : HasDerivAt (fun θ : ℝ => 2 * θ) 2 θ := by simpa using (hasDerivAt_id θ).const_mul 2
  have := ((h2.cos.add h2.sin).div_const 4).const_sub (3/2)
  refine this.congr_deriv ?_
  have c : Real.cos (2*θ) = 1 - 2 * Real.sin θ ^ 2 := by
    rw [Real.cos_two_mul, Real.cos_sq']; ring
  unfold q₀
  linear_combination -c

lemma on_ellipse {r θ : ℝ} : (r * exp (θ * I) : ℂ) ∈ ellipse ↔ q₀ θ * r^2 = 1 := by
  have e1 : (r * exp (θ * I) : ℂ).re = r * Real.cos θ := by
    rw [re_ofReal_mul, exp_ofReal_mul_I_re]
  have e2 : (r * exp (θ * I) : ℂ).im = r * Real.sin θ := by
    rw [im_ofReal_mul, exp_ofReal_mul_I_im]
  have key : 5 * (r * Real.cos θ)^2 - 2 * (r * Real.cos θ * (r * Real.sin θ)) +
      7 * (r * Real.sin θ)^2 = 4 * (q₀ θ * r^2) := by
    unfold q₀
    rw [Real.cos_two_mul, Real.sin_two_mul]
    linear_combination 7 * r^2 * Real.sin_sq_add_cos_sq θ
  rw [ellipse, mem_ofPred_eq, e1, e2, key]
  constructor <;> intro h <;> linarith

/-- The angle increases with speed one. -/
lemma angle {x : ℝ → ℂ} (hx : IsSol f univ x univ) : ∃ g : ℝ → ℝ, (∀ t, 0 < g t) ∧
    ∀ t, x t = g t * exp (t * I) * x 0 := by
  have cx : Continuous x := continuousOn_univ.1 hx.continuousOn
  have cm : Continuous fun t => 1 - m (x t) := by unfold m; fun_prop
  let Γ := fun t => ∫ s in (0:ℝ)..t, (1 - m (x s))
  have dΓ (t) : HasDerivAt Γ (1 - m (x t)) t :=
    intervalIntegral.integral_hasDerivAt_right (cm.intervalIntegrable _ _)
      (cm.stronglyMeasurableAtFilter _ _) cm.continuousAt
  let F := fun t : ℝ => exp (-((Γ t : ℝ) + t * I)) * x t
  have dF (t) : HasDerivAt F 0 t := by
    have h1 : HasDerivAt (fun t : ℝ => -(((Γ t : ℝ) : ℂ) + t * I))
        (-(((1 - m (x t) : ℝ) : ℂ) + 1 * I)) t :=
      (((dΓ t).ofReal_comp).add ((hasDerivAt_id t).ofReal_comp.mul_const I)).neg
    refine (h1.cexp.mul (hx.hasDerivAt univ_mem)).congr_deriv ?_
    rw [f_eq]; ring
  have cF (t) : F t = F 0 :=
    is_const_of_deriv_eq_zero (fun t => (dF t).differentiableAt) (fun t => (dF t).deriv) t 0
  refine ⟨fun t => Real.exp (Γ t), fun t => Real.exp_pos _, fun t => ?_⟩
  have := cF t
  have Γ0 : Γ 0 = 0 := intervalIntegral.integral_same
  simp only [F, Γ0, ofReal_zero, zero_mul, add_zero, neg_zero, exp_zero, one_mul] at this
  rw [← this, ofReal_exp, ← Complex.exp_add, ← mul_assoc, ← Complex.exp_add, add_neg_cancel,
    exp_zero, one_mul]

/-- Every closed orbit is the ellipse. -/
lemma only {γ : Set ℂ} (h : ClosedOrbit f univ γ) : γ = ellipse := by
  obtain ⟨x, hx, ⟨P, hP, per⟩, ⟨s, s', hne⟩, rfl⟩ := h
  have nz (t) : x t ≠ 0 := fun e =>
    hx.ne_zero isOpen_univ smooth.contDiffOn ordConnected_univ (mem_univ s) (mem_univ s') hne
      (mem_univ t) (by rw [e]; simp [f_eq])
  obtain ⟨g, hg, e⟩ := angle hx
  -- polar coordinates with the angle `θ₀ + t`
  let θ₀ := arg (x 0)
  let r := fun t => g t * ‖x 0‖
  have hr (t) : 0 < r t := mul_pos (hg t) (norm_pos_iff.2 (nz 0))
  have pol (t) : x t = r t * exp ((θ₀ + t : ℝ) * I) := by
    rw [e t]
    conv_lhs => rw [← norm_mul_exp_arg_mul_I (x 0)]
    simp only [r, θ₀]
    push_cast
    rw [add_mul, Complex.exp_add]; ring
  have nsq (t) : normSq (x t) = r t ^ 2 := by
    rw [pol, normSq_mul, normSq_ofReal, normSq_eq_norm_sq, norm_exp_ofReal_mul_I]; ring
  have msq (t) : m (x t) = r t ^ 2 * (1 + Real.sin (θ₀ + t) ^ 2) := by
    rw [pol, m, re_ofReal_mul, exp_ofReal_mul_I_re, im_ofReal_mul, exp_ofReal_mul_I_im]
    linear_combination r t ^ 2 * Real.sin_sq_add_cos_sq (θ₀ + t)
  -- `1/r²` minus the special solution is a multiple of `e^{-2t}`
  let D := fun t => ((r t ^ 2)⁻¹ - q₀ (θ₀ + t)) * Real.exp (2 * t)
  have dD (t) : HasDerivAt D 0 t := by
    have h1 : HasDerivAt (fun t => r t ^ 2) (2 * r t ^ 2 * (1 - m (x t))) t := by
      have := (radius hx (mem_univ t)).hasDerivAt univ_mem
      simpa only [nsq] using this
    have h2 : HasDerivAt (fun t => q₀ (θ₀ + t)) _ t := (q₀_deriv (θ₀ + t)).comp_const_add θ₀ t
    have h3 : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    have n := (hr t).ne'
    refine (((h1.inv (pow_ne_zero 2 n)).sub h2).mul h3.exp).congr_deriv ?_
    simp only [Pi.sub_apply, Pi.inv_apply]
    rw [msq]
    field_simp
    ring
  have cD (t) : D t = D 0 :=
    is_const_of_deriv_eq_zero (fun t => (dD t).differentiableAt) (fun t => (dD t).deriv) t 0
  -- after one period the angle has increased by a multiple of `2π`
  have rP : r P = r 0 := by
    have : normSq (x P) = normSq (x 0) := by rw [← per 0, zero_add]
    rw [nsq, nsq] at this
    exact (pow_left_inj₀ (hr P).le (hr 0).le two_ne_zero).1 this
  have qP : q₀ (θ₀ + P) = q₀ (θ₀ + 0) := by
    have h : x P = x 0 := by rw [← per 0, zero_add]
    rw [pol, pol 0, rP] at h
    have h' := mul_left_cancel₀ (by exact_mod_cast (hr 0).ne') h
    have c := congrArg re h'
    have s := congrArg im h'
    rw [exp_ofReal_mul_I_re, exp_ofReal_mul_I_re] at c
    rw [exp_ofReal_mul_I_im, exp_ofReal_mul_I_im] at s
    unfold q₀
    rw [Real.cos_two_mul, Real.cos_two_mul, Real.sin_two_mul, Real.sin_two_mul, c, s]
  have D0 : D 0 = 0 := by
    have h := cD P
    simp only [D, rP, qP, mul_zero, Real.exp_zero, mul_one] at h ⊢
    have : 1 < Real.exp (2 * P) := Real.one_lt_exp_iff.2 (by linarith)
    have h' : ((r 0 ^ 2)⁻¹ - q₀ (θ₀ + 0)) * (Real.exp (2 * P) - 1) = 0 := by linarith
    exact (mul_eq_zero.1 h').resolve_right (by linarith)
  have rq (t) : q₀ (θ₀ + t) * r t ^ 2 = 1 := by
    have := (mul_eq_zero.1 ((cD t).trans D0)).resolve_right (Real.exp_pos _).ne'
    rw [← sub_eq_zero.1 this]
    exact inv_mul_cancel₀ (pow_ne_zero 2 (hr t).ne')
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨t, rfl⟩
    rw [pol, on_ellipse]; exact rq t
  · -- each ray meets both sets once
    refine ⟨arg z - θ₀, ?_⟩
    have h1 := rq (arg z - θ₀)
    rw [← norm_mul_exp_arg_mul_I z, on_ellipse] at hz
    rw [add_sub_cancel] at h1
    have h2 : r (arg z - θ₀) = ‖z‖ := by
      refine (pow_left_inj₀ (hr _).le (norm_nonneg z) two_ne_zero).1 ?_
      exact mul_left_cancel₀ (q₀_pos (arg z)).ne' (h1.trans hz.symm)
    rw [pol, h2, add_sub_cancel, norm_mul_exp_arg_mul_I]

/-- The special solution belongs to a closed orbit. -/
lemma special : ∃ γ, ClosedOrbit f univ γ := by
  let r := fun t => (Real.sqrt (q₀ t))⁻¹
  let x := fun t : ℝ => (r t : ℂ) * exp (t * I)
  have hs (t) : 0 < Real.sqrt (q₀ t) := Real.sqrt_pos.2 (q₀_pos t)
  have r2 (t) : r t ^ 2 = (q₀ t)⁻¹ := by simp only [r]; rw [inv_pow, Real.sq_sqrt (q₀_pos t).le]
  have mx (t) : m (x t) = (q₀ t)⁻¹ * (1 + Real.sin t ^ 2) := by
    simp only [x]
    rw [m, re_ofReal_mul, exp_ofReal_mul_I_re, im_ofReal_mul, exp_ofReal_mul_I_im, ← r2]
    linear_combination r t ^ 2 * Real.sin_sq_add_cos_sq t
  have dr (t) : HasDerivAt r (r t * (1 - m (x t))) t := by
    refine (((q₀_deriv t).sqrt (q₀_pos t).ne').inv (hs t).ne').congr_deriv ?_
    rw [mx]
    have h := Real.sq_sqrt (q₀_pos t).le
    have n := (hs t).ne'
    have n' := (q₀_pos t).ne'
    simp only [r]
    rw [h]
    field_simp
    ring
  have dx (t) : HasDerivAt x (f (x t)) t := by
    have h1 : HasDerivAt (fun t : ℝ => (t:ℂ) * I) (1 * I) t :=
      (hasDerivAt_id t).ofReal_comp.mul_const I
    refine ((dr t).ofReal_comp.mul h1.cexp).congr_deriv ?_
    rw [f_eq]
    simp only [x]
    push_cast; ring
  have per (t) : x (t + 2 * Real.pi) = x t := by
    have q : q₀ (t + 2 * Real.pi) = q₀ t := by
      unfold q₀
      rw [show 2 * (t + 2 * Real.pi) = 2 * t + 2 * Real.pi + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_add_two_pi, Real.sin_add_two_pi, Real.sin_add_two_pi]
    simp only [x, r, q]
    push_cast
    rw [add_mul, Complex.exp_add, exp_two_pi_mul_I, mul_one]
  refine ⟨range x, x, isSol_univ.2 fun t => ⟨trivial, dx t⟩, ⟨_, Real.two_pi_pos, per⟩,
    ⟨0, Real.pi, fun e => ?_⟩, rfl⟩
  have := congrArg re e
  simp only [x] at this
  rw [re_ofReal_mul, re_ofReal_mul, exp_ofReal_mul_I_re, exp_ofReal_mul_I_re, Real.cos_zero,
    Real.cos_pi] at this
  have h1 : 0 < r 0 := inv_pos.2 (hs 0)
  have h2 : 0 < r Real.pi := inv_pos.2 (hs _)
  linarith

/-- `x.ana.plane-flows.annulus.solution`: parts (a) and (b). -/
theorem annulus :
    ((∀ y : ℂ, y ≠ 0 → ∃ x, IsSol f univ x (Ici 0) ∧ x 0 = y) ∧
      ∀ x, IsSol f univ x (Ici 0) → x 0 ≠ 0 → ClosedOrbit f univ (omega x)) ∧
    ∀ γ, ClosedOrbit f univ γ ↔ γ = {z : ℂ | 5 * z.re^2 - 2 * (z.re * z.im) + 7 * z.im^2 = 4} := by
  refine ⟨⟨fun y hy => exists_sol hy, fun x hx h0 => limit hx h0⟩, fun γ => ⟨only, ?_⟩⟩
  rintro rfl
  obtain ⟨γ, hγ⟩ := special
  have e := only hγ
  rwa [e] at hγ

end Arche.Lessons.PlaneFlows.Annulus
