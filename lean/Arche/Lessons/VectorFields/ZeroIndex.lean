import Arche.Lessons.VectorFields.Rotation

/-! The index of a plane field at an isolated zero (`top.intersections.index.proof`). -/

open Set Complex Filter
open scoped Real Topology ComplexConjugate
noncomputable section
namespace Arche.Lessons.VectorFields.ZeroIndex
open Rotation

/-- The integer `n` is the index of `v` at `a`: it is the rotation of `v` along all small circles
around `a`. -/
def IsIndex (v : ℂ → ℂ) (a : ℂ) (n : ℤ) : Prop := ∀ᶠ r : ℝ in 𝓝[>] 0, circ v a r = n

/-- The sign of the determinant of a real linear map of the plane. -/
def sgn (A : ℂ →L[ℝ] ℂ) : ℤ := (SignType.sign A.det : ℤ)

lemma det_eq (A : ℂ →L[ℝ] ℂ) : A.det = (A 1).re * (A I).im - (A 1).im * (A I).re := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]
  ring

lemma punctured {a : ℂ} {P : ℂ → Prop} (h : ∀ᶠ x in 𝓝[≠] a, P x) :
    ∃ R > 0, ∀ x, x ≠ a → dist x a < R → P x := by
  obtain ⟨R, hR, H⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  exact ⟨R, hR, fun x hx d => H d hx⟩

lemma circle_ne {a : ℂ} {r : ℝ} (hr : 0 < r) (t : ℝ) : a + r * exp (t * I) ≠ a := by simp [hr.ne']

lemma circle_dist {a : ℂ} {r : ℝ} (hr : 0 < r) (t : ℝ) : dist (a + r * exp (t * I)) a = r := by
  simp [dist_eq_norm, Complex.norm_exp_ofReal_mul_I, abs_of_pos hr]

/-- *Step 1.* In a punctured disc without zeros the rotation is an integer that is the same for
all radii. -/
lemma circ_int {v : ℂ → ℂ} {a : ℂ} {R : ℝ} (hR : 0 < R)
    (cv : ∀ x, x ≠ a → dist x a < R → ContinuousAt v x)
    (nz : ∀ x, x ≠ a → dist x a < R → v x ≠ 0) :
    ∃ n : ℤ, ∀ r, 0 < r → r < R → circ v a r = n := by
  let K : Set ℂ := {x | x ≠ a ∧ dist x a < R}
  have cK : ContinuousOn v K := fun x hx => (cv x hx.1 hx.2).continuousWithinAt
  have mem {q : ℝ} (h : 0 < q) (k : q < R) (t : ℝ) : a + q * exp (t * I) ∈ K :=
    ⟨circle_ne h t, by rwa [circle_dist h]⟩
  have h2 : R / 2 < R := by linarith
  obtain ⟨n, hn⟩ := rot_int (c := fun t : ℝ => v (a + (R / 2 : ℝ) * exp (t * I))) (a := 0)
    (b := 2 * π) (by positivity) (cK.comp (by fun_prop) fun t _ => mem (by positivity) h2 t)
    (fun t _ => nz _ (mem (by positivity) h2 t).1 (mem (by positivity) h2 t).2)
    (by simp only [exp_closed])
  refine ⟨n, fun r h k => (circ_radius cK (fun x hx => nz x hx.1 hx.2) fun q hq t => ?_).trans hn⟩
  rcases mem_uIcc.mp hq with hq | hq
  · exact mem (h.trans_le hq.1) (hq.2.trans_lt h2) t
  · exact mem (lt_of_lt_of_le (by positivity) hq.1) (hq.2.trans_lt k) t

/-- *Step 1.* The comparison with the direction of the radius. -/
lemma circ_radial {v : ℂ → ℂ} {a : ℂ} {r : ℝ}
    (cv : ContinuousOn (fun t : ℝ => v (a + r * exp (t * I))) (Icc 0 (2 * π)))
    (nz : ∀ t ∈ Icc 0 (2 * π), v (a + r * exp (t * I)) ≠ 0) :
    circ v a r = 1 + rot (fun t : ℝ => v (a + r * exp (t * I)) * exp (-(t * I))) 0 (2 * π) := by
  have two : (0:ℝ) ≤ 2 * π := by positivity
  have e := rot_exp two (-1)
  have e' : rot (fun t : ℝ => exp (-(t * I))) 0 (2 * π) = -1 := by
    rw [show (-1 : ℝ) * (2 * π - 0) / (2 * π) = -1 by field_simp; ring] at e
    rw [← e]
    exact rot_congr fun t _ => by push_cast; congr 1; ring
  rw [rot_mul two cv nz (by fun_prop) (fun _ _ => Complex.exp_ne_zero _), e', circ]
  ring

/-- A real linear map as `αz + β z̄`. -/
lemma linear_form (A : ℂ →L[ℝ] ℂ) : ∃ α β : ℂ, (∀ z, A z = α * z + β * conj z) ∧
    A.det = ‖α‖ ^ 2 - ‖β‖ ^ 2 := by
  refine ⟨(A 1 - I * A I) / 2, (A 1 + I * A I) / 2, fun z => ?_, ?_⟩
  · have h : A z = z.re * A 1 + z.im * A I := by
      conv_lhs => rw [← Complex.re_add_im z, show (z.re : ℂ) + z.im * I = z.re • (1:ℂ) + z.im • I by
        simp]
      rw [map_add, map_smul, map_smul, real_smul, real_smul]
    rw [h]
    conv_rhs => rw [← Complex.re_add_im z]
    simp only [map_add, map_mul, conj_ofReal, conj_I]
    linear_combination ((z.im : ℂ) * A I) * Complex.I_sq
  · rw [det_eq, Complex.sq_norm, Complex.sq_norm]
    simp [Complex.normSq_apply]
    ring

/-- The lower bound `μ` of `|Az|` for `|z| = 1`. -/
lemma lower_bound {A : ℂ →L[ℝ] ℂ} (hA : A.det ≠ 0) : ∃ μ > 0, ∀ z, μ * ‖z‖ ≤ ‖A z‖ := by
  obtain ⟨α, β, h, d⟩ := linear_form A
  have ne : ‖α‖ - ‖β‖ ≠ 0 := fun e => hA (by rw [d, sub_eq_zero.mp e, sub_self])
  refine ⟨|‖α‖ - ‖β‖|, abs_pos.mpr ne, fun z => ?_⟩
  have := abs_norm_sub_norm_le (α * z) (-(β * conj z))
  rw [sub_neg_eq_add, ← h, norm_neg, norm_mul, norm_mul, Complex.norm_conj, ← sub_mul, abs_mul,
    abs_norm] at this
  exact this

lemma map_ne {A : ℂ →L[ℝ] ℂ} (hA : A.det ≠ 0) {z : ℂ} (hz : z ≠ 0) : A z ≠ 0 := by
  obtain ⟨μ, hμ, h⟩ := lower_bound hA
  exact norm_pos_iff.mp ((mul_pos hμ (norm_pos_iff.mpr hz)).trans_le (h z))

/-- *Step 2.* A linear map with the sign `ε` of the determinant multiplies the rotation of a
closed path by `ε`. -/
lemma rot_linear {A : ℂ →L[ℝ] ℂ} (hA : A.det ≠ 0) {c : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (cc : ContinuousOn c (Icc a b)) (nz : ∀ t ∈ Icc a b, c t ≠ 0) (closed : c a = c b) :
    rot (fun t => A (c t)) a b = sgn A * rot c a b := by
  obtain ⟨α, β, h, d⟩ := linear_form A
  have c2 : ContinuousOn (fun p : ℝ × ℝ => c p.2) (Icc 0 1 ×ˢ Icc a b) :=
    cc.comp continuousOn_snd fun p hp => hp.2
  have c3 : ContinuousOn (fun p : ℝ × ℝ => conj (c p.2)) (Icc 0 1 ×ˢ Icc a b) :=
    Complex.continuous_conj.comp_continuousOn c2
  have cu : ContinuousOn (fun p : ℝ × ℝ => (p.1 : ℂ)) (Icc 0 1 ×ˢ Icc a b) := by fun_prop
  -- the smaller of the two terms is deformed to `0`
  have small {x y : ℂ} {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hxy : ‖y‖ < ‖x‖) {z : ℂ} (hz : z ≠ 0) :
      x * z + u * (y * conj z) ≠ 0 ∧ u * (y * z) + x * conj z ≠ 0 := by
    have key : ‖(u : ℂ)‖ * (‖y‖ * ‖z‖) < ‖x‖ * ‖z‖ := by
      have hz := norm_pos_iff.mpr hz
      rw [norm_real, Real.norm_of_nonneg hu.1]
      have := mul_lt_mul_of_pos_right hxy hz
      have := mul_le_of_le_one_left (mul_nonneg (norm_nonneg y) hz.le) hu.2
      linarith
    constructor <;> intro e
    · have := congrArg norm (eq_neg_of_add_eq_zero_left e)
      simp only [norm_neg, norm_mul, Complex.norm_conj] at this
      linarith
    · have := congrArg norm (eq_neg_of_add_eq_zero_right e)
      simp only [norm_neg, norm_mul, Complex.norm_conj] at this
      linarith
  rcases lt_or_gt_of_ne hA with neg | pos
  · have lt : ‖α‖ < ‖β‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)
    have H := rot_homotopy (H := fun p : ℝ × ℝ => p.1 * (α * c p.2) + β * conj (c p.2)) hab
      ((cu.mul (continuousOn_const.mul c2)).add (continuousOn_const.mul c3))
      (fun p hp => (small hp.1 lt (nz _ hp.2)).2) (fun u _ => by simp only [closed])
    have hβ : β ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt lt)
    simp only [ofReal_zero, zero_mul, zero_add, ofReal_one, one_mul, ← h] at H
    rw [← H, rot_const_mul (c := fun t => conj (c t)) hab hβ (Complex.continuous_conj.comp_continuousOn cc)
      (fun t ht => (map_ne_zero _).mpr (nz t ht)), rot_conj hab cc nz, sgn, sign_neg neg]
    simp
  · have lt : ‖β‖ < ‖α‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)
    have H := rot_homotopy (H := fun p : ℝ × ℝ => α * c p.2 + p.1 * (β * conj (c p.2))) hab
      ((continuousOn_const.mul c2).add (cu.mul (continuousOn_const.mul c3)))
      (fun p hp => (small hp.1 lt (nz _ hp.2)).1) (fun u _ => by simp only [closed])
    have hα : α ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt lt)
    simp only [ofReal_zero, zero_mul, add_zero, ofReal_one, one_mul, ← h] at H
    rw [← H, rot_const_mul hab hα cc nz, sgn, sign_pos pos]
    simp

/-- The circle turns once. -/
lemma rot_round {r : ℝ} (hr : 0 < r) : rot (fun t : ℝ => (r : ℂ) * exp (t * I)) 0 (2 * π) = 1 := by
  have e := rot_exp (a := 0) (b := 2 * π) (by positivity) 1
  rw [rot_const_mul (by positivity) (by exact_mod_cast hr.ne') (by fun_prop)
    (fun _ _ => Complex.exp_ne_zero _)]
  simp only [one_mul] at e
  rw [e]; field_simp; ring

/-- *Step 3.* A map with an invertible derivative turns along small circles by the sign of the
determinant. -/
lemma circ_deriv {f : ℂ → ℂ} {a : ℂ} {A : ℂ →L[ℝ] ℂ} (hf : HasFDerivAt f A a) (hA : A.det ≠ 0)
    (cf : ∀ᶠ x in 𝓝[≠] a, ContinuousAt f x) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, (∀ t : ℝ, f (a + r * exp (t * I)) ≠ f a) ∧
      circ (fun x => f x - f a) a r = sgn A := by
  obtain ⟨μ, hμ, low⟩ := lower_bound hA
  have near := (hasFDerivAt_iff_isLittleO.mp hf).def (half_pos hμ)
  obtain ⟨R, hR, H⟩ := punctured (cf.and (near.filter_mono nhdsWithin_le_nhds))
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  have est (t : ℝ) (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      A (r * exp (t * I)) + u * (f (a + r * exp (t * I)) - f a - A (r * exp (t * I))) ≠ 0 := by
    have h := (H _ (circle_ne hr.1 t) (by rw [circle_dist hr.1]; exact hr.2)).2
    rw [add_sub_cancel_left] at h
    have l := low (r * exp (t * I))
    have n : ‖(r : ℂ) * exp (t * I)‖ = r := by
      simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos hr.1]
    rw [n] at h l
    intro e
    have k := congrArg norm (eq_neg_of_add_eq_zero_left e)
    rw [norm_neg, norm_mul, norm_real, Real.norm_of_nonneg hu.1] at k
    have := mul_le_of_le_one_left (norm_nonneg
      (f (a + r * exp (t * I)) - f a - A (r * exp (t * I)))) hu.2
    have := mul_pos hμ hr.1
    linarith
  have cfr : Continuous fun t : ℝ => f (a + r * exp (t * I)) :=
    continuous_iff_continuousAt.mpr fun t =>
      ContinuousAt.comp (f := fun t : ℝ => a + r * exp (t * I))
        (H _ (circle_ne hr.1 t) (by rw [circle_dist hr.1]; exact hr.2)).1
        (Continuous.continuousAt (by fun_prop))
  constructor
  · intro t e
    exact est t 1 ⟨zero_le_one, le_rfl⟩ (by simp [e])
  · have G := rot_homotopy (H := fun p : ℝ × ℝ => A (r * exp (p.2 * I)) +
        p.1 * (f (a + r * exp (p.2 * I)) - f a - A (r * exp (p.2 * I)))) (a := 0) (b := 2 * π)
      (by positivity) (by
        have := cfr.comp (continuous_snd (X := ℝ) (Y := ℝ))
        refine Continuous.continuousOn ?_
        refine Continuous.add (by fun_prop) (Continuous.mul (by fun_prop)
          ((this.sub continuous_const).sub (by fun_prop))))
      (fun p hp => est p.2 p.1 hp.1) (fun u _ => by simp only [exp_closed])
    simp only [ofReal_zero, zero_mul, add_zero, ofReal_one, one_mul, add_sub_cancel] at G
    rw [circ, ← G, rot_linear hA (c := fun t : ℝ => r * exp (t * I)) (by positivity) (by fun_prop)
      (fun t _ => mul_ne_zero (by exact_mod_cast hr.1.ne') (Complex.exp_ne_zero _))
      (by simp only [exp_closed]), rot_round hr.1, mul_one]

lemma sgn_sq {A : ℂ →L[ℝ] ℂ} (hA : A.det ≠ 0) : (sgn A : ℝ) * sgn A = 1 := by
  rcases lt_or_gt_of_ne hA with h | h
  · simp [sgn, sign_neg h]
  · simp [sgn, sign_pos h]

/-- *Step 4.* The index does not depend on the coordinates. -/
lemma coordinates {U : Set ℂ} (hU : IsOpen U) {a : ℂ} (ha : a ∈ U) {v w φ : ℂ → ℂ}
    {φ' : ℂ → ℂ →L[ℝ] ℂ} (cv : ContinuousOn v (U \ {a})) (nz : ∀ᶠ x in 𝓝[≠] a, v x ≠ 0)
    (hφ : ∀ x ∈ U, HasFDerivAt φ (φ' x) x) (cφ : ContinuousOn φ' U) (det : ∀ x ∈ U, (φ' x).det ≠ 0)
    (hw : ∀ x ∈ U \ {a}, w (φ x) = φ' x (v x)) {n : ℤ} (hn : IsIndex v a n) :
    IsIndex w (φ a) n := by
  have dA := det a ha
  have inU : ∀ᶠ x in 𝓝[≠] a, x ∈ U := mem_nhdsWithin_of_mem_nhds (hU.mem_nhds ha)
  have open_map (x : ℂ) (hx : x ∈ U) : map φ (𝓝 x) = 𝓝 (φ x) := by
    have st : HasStrictFDerivAt φ (φ' x) x := hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
      (by filter_upwards [hU.mem_nhds hx] with y hy using hφ y hy) (cφ.continuousAt (hU.mem_nhds hx))
    have ker : (φ' x).ker = ⊥ := LinearMap.ker_eq_bot'.mpr fun z hz => by
      by_contra h; exact map_ne (det x hx) h hz
    have ran : (φ' x).range = ⊤ := LinearMap.range_eq_top.mpr
      (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp ker))
    exact st.map_nhds_eq_of_surj ran
  -- the field in the new coordinates is continuous and without zeros near `φ a`
  have goodw : ∀ᶠ y in 𝓝[≠] φ a, ContinuousAt w y ∧ w y ≠ 0 := by
    rw [eventually_nhdsWithin_iff, ← open_map a ha, eventually_map]
    have := eventually_nhdsWithin_iff.mp (inU.and nz)
    filter_upwards [this] with x hx ne
    have xa : x ≠ a := fun e => ne (by rw [e]; rfl)
    obtain ⟨xU, vx⟩ := hx xa
    have xm : x ∈ U \ {a} := ⟨xU, xa⟩
    have oU : IsOpen (U \ {a}) := hU.sdiff isClosed_singleton
    refine ⟨?_, by rw [hw x xm]; exact map_ne (det x xU) vx⟩
    rw [ContinuousAt, ← open_map x xU, tendsto_map'_iff, hw x xm]
    refine Tendsto.congr' ?_ ((cφ.continuousAt (hU.mem_nhds xU)).clm_apply
      (cv.continuousAt (oU.mem_nhds xm)))
    filter_upwards [oU.mem_nhds xm] with y hy using (hw y hy).symm
  obtain ⟨S, hS, HS⟩ := punctured goodw
  have cφa : ContinuousAt φ a := (hφ a ha).continuousAt
  have sm : ∀ᶠ x in 𝓝[≠] a, dist (φ x) (φ a) < S :=
    (cφa.eventually (Metric.ball_mem_nhds _ hS)).filter_mono nhdsWithin_le_nhds
  obtain ⟨R, hR, HR⟩ := punctured (inU.and (nz.and sm))
  have cn : ∀ᶠ x in 𝓝[≠] a, ContinuousAt φ x := inU.mono fun x hx => (hφ x hx).continuousAt
  obtain ⟨r, ⟨⟨ne, turn⟩, hr⟩, r0, rR⟩ :=
    (((circ_deriv (hφ a ha) dA cn).and hn).and (Ioo_mem_nhdsGT hR)).exists
  have two : (0:ℝ) ≤ 2 * π := by positivity
  let p (t : ℝ) : ℂ := a + r * exp (t * I)
  have hp (t : ℝ) := HR (p t) (circle_ne r0 t) (by rw [circle_dist r0]; exact rR)
  have cp : Continuous p := by unfold p; fun_prop
  have pm (t : ℝ) : p t ∈ U \ {a} := ⟨(hp t).1, circle_ne r0 t⟩
  have cvp : Continuous fun t => v (p t) := cv.comp_continuous cp pm
  have closedp : p 0 = p (2 * π) := by simp only [p, exp_closed]
  have cfp : Continuous fun t => φ (p t) - φ a :=
    (ContinuousOn.comp_continuous (fun x hx => (hφ x hx).continuousAt.continuousWithinAt) cp
      fun t => (hp t).1).sub continuous_const
  have nfp (t : ℝ) : φ (p t) - φ a ≠ 0 := sub_ne_zero.mpr (ne t)
  -- first computation
  obtain ⟨θ, cθ, hθ⟩ := lineAngle cfp nfp
  have grow : θ (2 * π) - θ 0 = 2 * π * sgn (φ' a) := by
    have := rot_eq two (fun t _ => nfp t) ⟨cθ.continuousOn, fun t _ => hθ t⟩
    rw [show rot (fun t => φ (p t) - φ a) 0 (2 * π) = sgn (φ' a) from turn] at this
    field_simp at this
    linarith
  have second : rot (fun t => w (φ (p t))) 0 (2 * π) = sgn (φ' a) * n := by
    have mem (q : ℝ × ℝ) (hq : q ∈ Icc (0:ℝ) 1 ×ˢ Icc 0 (2 * π)) :
        a + ((q.1 * r : ℝ) : ℂ) * exp (q.2 * I) ∈ U := by
      rcases hq.1.1.eq_or_lt with h | h
      · rw [← h]; simpa using ha
      · have h' : 0 < q.1 * r := mul_pos h r0
        exact (HR _ (circle_ne h' _) (by
          rw [circle_dist h']; exact (mul_le_of_le_one_left r0.le hq.1.2).trans_lt rR)).1
    have H := rot_homotopy
      (H := fun q : ℝ × ℝ => φ' (a + ((q.1 * r : ℝ) : ℂ) * exp (q.2 * I)) (v (p q.2))) two
      ((cφ.comp (by fun_prop) mem).clm_apply (cvp.comp continuous_snd).continuousOn)
      (fun q hq => map_ne (det _ (mem q hq)) (hp q.2).2.1)
      (fun u _ => by simp only [exp_closed, closedp])
    simp only [zero_mul, ofReal_zero, add_zero, one_mul] at H
    rw [rot_congr fun t _ => hw (p t) (pm t)]
    exact H.symm.trans ((rot_linear dA two cvp.continuousOn (fun t _ => (hp t).2.1)
      (by simp only [closedp])).trans (congrArg _ hr))
  filter_upwards [Ioo_mem_nhdsGT hS] with s hs
  have pt (t : ℝ) {q : ℝ} (h : 0 < q) (k : q < S) : ContinuousAt w (φ a + q * exp (θ t * I)) ∧
      w (φ a + q * exp (θ t * I)) ≠ 0 := HS _ (circle_ne h _) (by rwa [circle_dist h])
  have mix (q : ℝ × ℝ) (hq : q ∈ Icc (0:ℝ) 1 ×ˢ Icc 0 (2 * π)) :
      0 < (1 - q.1) * ‖φ (p q.2) - φ a‖ + q.1 * s ∧
        (1 - q.1) * ‖φ (p q.2) - φ a‖ + q.1 * s < S := by
    have h1 := norm_pos_iff.mpr (nfp q.2)
    have h2 : ‖φ (p q.2) - φ a‖ < S := by rw [← dist_eq_norm]; exact (hp q.2).2.2
    obtain ⟨⟨l, u⟩, _⟩ := hq
    have := convex_Ioo 0 S ⟨h1, h2⟩ hs (sub_nonneg.mpr u) l (by ring)
    simpa using this
  have H := rot_homotopy (H := fun q : ℝ × ℝ => w (φ a +
      (((1 - q.1) * ‖φ (p q.2) - φ a‖ + q.1 * s : ℝ) : ℂ) * exp (θ q.2 * I))) two
    (fun q hq => ContinuousAt.comp_continuousWithinAt
      (f := fun q : ℝ × ℝ => φ a + (((1 - q.1) * ‖φ (p q.2) - φ a‖ + q.1 * s : ℝ) : ℂ)
        * exp (θ q.2 * I)) (pt q.2 (mix q hq).1 (mix q hq).2).1 (by
          have := cfp.comp (continuous_snd (X := ℝ) (Y := ℝ))
          have h1 : Continuous fun q : ℝ × ℝ => ‖φ (p q.2) - φ a‖ := this.norm
          exact Continuous.continuousWithinAt (by fun_prop)))
    (fun q hq => (pt q.2 (mix q hq).1 (mix q hq).2).2) (fun u _ => by
      have e1 := hθ 0
      have e2 := hθ (2 * π)
      rw [closedp] at e1
      have := sameDirection (nfp _) e1 e2
      simp only [closedp, this])
  have first : rot (fun t => w (φ (p t))) 0 (2 * π) = sgn (φ' a) * circ w (φ a) s := by
    have l : rot (fun t => w (φ (p t))) 0 (2 * π) = rot (fun t => w (φ a +
        (((1 - (0:ℝ)) * ‖φ (p t) - φ a‖ + (0:ℝ) * s : ℝ) : ℂ) * exp (θ t * I))) 0 (2 * π) :=
      rot_congr fun t _ => congrArg w (by
        have := hθ t
        rw [show (1 - (0:ℝ)) * ‖φ (p t) - φ a‖ + (0:ℝ) * s = ‖φ (p t) - φ a‖ by ring, ← this]
        ring)
    rw [l, H]
    have on (t : ℝ) := HS _ (circle_ne (a := φ a) hs.1 t) (by rw [circle_dist hs.1]; exact hs.2)
    have C := rot_circle (w := w) (z := φ a) (s := s) (φ := θ)
      (continuous_iff_continuousAt.mpr fun t =>
        ContinuousAt.comp (f := fun t : ℝ => φ a + s * exp (t * I)) (on t).1
          (Continuous.continuousAt (by fun_prop)))
      (fun t => (on t).2) two cθ.continuousOn grow
    simpa [circ] using C
  have e := first.symm.trans second
  have := congrArg (fun x : ℝ => (sgn (φ' a) : ℝ) * x) e
  simp only [← mul_assoc, sgn_sq dA, one_mul] at this
  exact this

/-- A continuous field on a compact set whose zeros are isolated has only finitely many. -/
lemma finite_zeros {K : Set ℂ} (hK : IsCompact K) {g : ℂ → ℂ} (cg : ContinuousOn g K)
    (iso : ∀ z ∈ K, g z = 0 → ∀ᶠ x in 𝓝[≠] z, g x ≠ 0) : {z | z ∈ K ∧ g z = 0}.Finite := by
  by_contra inf
  have closed : IsCompact {z | z ∈ K ∧ g z = 0} := by
    have := cg.preimage_isClosed_of_isClosed hK.isClosed (isClosed_singleton (x := (0:ℂ)))
    exact hK.of_isClosed_subset this fun z hz => hz.1
  obtain ⟨z, hz, acc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact inf closed Subset.rfl
  obtain ⟨x, h, k⟩ := ((accPt_iff_frequently_nhdsNE.mp acc).and_eventually (iso z hz.1 hz.2)).exists
  exact k h.2

/-- A zero with an invertible derivative is isolated. -/
lemma isolated {g : ℂ → ℂ} {z : ℂ} {A : ℂ →L[ℝ] ℂ} (hA : HasFDerivAt g A z) (det : A.det ≠ 0) :
    ∀ᶠ x in 𝓝[≠] z, g x ≠ 0 := by
  obtain ⟨μ, hμ, h⟩ := lower_bound det
  exact hA.eventually_ne ⟨⟨μ⁻¹, (inv_pos.mpr hμ).le⟩, AddMonoidHomClass.antilipschitz_of_bound A fun x => by
    change ‖x‖ ≤ μ⁻¹ * _
    rw [inv_mul_eq_div, le_div_iff₀' hμ]; exact h x⟩

lemma sgn_abs {A : ℂ →L[ℝ] ℂ} : |(sgn A : ℝ)| ≤ 1 := by
  rcases lt_trichotomy A.det 0 with h | h | h
  · simp [sgn, sign_neg h]
  · simp [sgn, h]
  · simp [sgn, sign_pos h]

/-- top.intersections.index.proof. The index exists and is the same integer for all small radii;
(a) comparison with the direction of the radius; (b) the index at a zero with an invertible
derivative; (c) the index in new coordinates. -/
theorem index {U : Set ℂ} (hU : IsOpen U) {a : ℂ} (ha : a ∈ U) {v : ℂ → ℂ}
    (cv : ContinuousOn v (U \ {a})) (nz : ∀ᶠ x in 𝓝[≠] a, v x ≠ 0) :
    (∃! n : ℤ, IsIndex v a n) ∧
    (∀ n : ℤ, IsIndex v a n → ∀ᶠ r : ℝ in 𝓝[>] 0,
      (n : ℝ) = 1 + rot (fun t : ℝ => v (a + r * exp (t * I)) * exp (-(t * I))) 0 (2 * π)) ∧
    (∀ A : ℂ →L[ℝ] ℂ, v a = 0 → HasFDerivAt v A a → A.det ≠ 0 →
      IsIndex v a (SignType.sign A.det : ℤ)) ∧
    (∀ (U' : Set ℂ) (φ w : ℂ → ℂ) (φ' : ℂ → ℂ →L[ℝ] ℂ), IsOpen U' → BijOn φ U U' →
      (∀ x ∈ U, HasFDerivAt φ (φ' x) x) → ContinuousOn φ' U → (∀ x ∈ U, (φ' x).det ≠ 0) →
      (∀ x ∈ U \ {a}, w (φ x) = φ' x (v x)) →
      ∀ n : ℤ, IsIndex w (φ a) n ↔ IsIndex v a n) := by
  have unique {v : ℂ → ℂ} {a : ℂ} {n m : ℤ} (hn : IsIndex v a n) (hm : IsIndex v a m) : n = m := by
    obtain ⟨r, h, k⟩ := (hn.and hm).exists
    exact_mod_cast h.symm.trans k
  have oU : IsOpen (U \ {a}) := hU.sdiff isClosed_singleton
  have cat : ∀ᶠ x in 𝓝[≠] a, ContinuousAt v x := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds ha), self_mem_nhdsWithin] with x h k
    exact cv.continuousAt (oU.mem_nhds ⟨h, k⟩)
  obtain ⟨R, hR, H⟩ := punctured (cat.and nz)
  obtain ⟨n, hn⟩ := circ_int hR (fun x h k => (H x h k).1) (fun x h k => (H x h k).2)
  have hv : IsIndex v a n := by
    filter_upwards [Ioo_mem_nhdsGT hR] with r hr using hn r hr.1 hr.2
  refine ⟨⟨n, hv, fun m hm => unique hm hv⟩, fun m hm => ?_, fun A h0 hA det => ?_, ?_⟩
  · filter_upwards [hm, Ioo_mem_nhdsGT hR] with r hr hrR
    have on (t : ℝ) := H _ (circle_ne (a := a) hrR.1 t) (by rw [circle_dist hrR.1]; exact hrR.2)
    rw [← hr]
    exact circ_radial (fun t _ => (ContinuousAt.comp (f := fun t : ℝ => a + r * exp (t * I)) (on t).1
      (Continuous.continuousAt (by fun_prop))).continuousWithinAt) (fun t _ => (on t).2)
  · filter_upwards [circ_deriv hA det cat] with r hr
    simpa [h0, sgn] using hr.2
  · intro U' φ w φ' _ _ hφ cφ det hw m
    have key := coordinates hU ha cv nz hφ cφ det hw hv
    exact ⟨fun h => unique key h ▸ hv, fun h => unique hv h ▸ key⟩

end Arche.Lessons.VectorFields.ZeroIndex
