import Mathlib
import Arche.Lessons.Asymptotics.AiryLine
import Arche.Lessons.Asymptotics.SquarePhase
import Arche.Lessons.MeasureTheory.Dominated

open MeasureTheory Complex Filter Topology Set Asymptotics
open scoped Real ComplexConjugate

namespace Arche.Lessons.Asymptotics.Airy
open ComplexAnalysis.Primitive AiryLine
noncomputable section

/-! ### Step 2: one pass on the real axis -/

/-- The integrand after `y = x^{-1/4}u`, with `s = x^{-3/4}`. -/
def scaled (s u : ℝ) : ℂ := exp (-(u:ℂ)^2 - I*s*u^3/3)

/-- ana.asymptotics.airy.proof, step 2, for `x = a⁴` with `c = a²`. -/
lemma positive {a : ℝ} (ha : 0 < a) : Ai ((a^4 : ℝ):ℂ) =
    Real.exp (-(2/3*a^6)) / (2*π*a) * ∫ u : ℝ, scaled ((a^3)⁻¹) u := by
  have an : (a:ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have e (u : ℝ) : E ((a^4 : ℝ):ℂ) ((a^2 : ℝ)+(a⁻¹*u : ℝ)*I) =
      Real.exp (-(2/3*a^6)) * scaled ((a^3)⁻¹) u := by
    rw [E, scaled, ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    linear_combination (3*(a:ℂ)^3*u^2 + u^3*I) * I_sq
  have sub := Measure.integral_comp_mul_left
    (fun y : ℝ => E ((a^4 : ℝ):ℂ) ((a^2 : ℝ)+y*I)) a⁻¹
  rw [inv_inv, abs_of_pos ha, Complex.real_smul] at sub
  simp_rw [e] at sub
  rw [integral_const_mul] at sub
  rw [← independent (by positivity : 0 < a^2), line]
  have : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  generalize (∫ u : ℝ, scaled (a^3)⁻¹ u) = S at sub ⊢
  generalize (∫ y : ℝ, E ((a^4 : ℝ):ℂ) ((a^2 : ℝ)+y*I)) = T at sub ⊢
  generalize (Real.exp (-(2/3*a^6)) : ℂ) = P at sub ⊢
  field_simp
  linear_combination -sub

/-- The limit of the scaled integral, by the certificate of ana.measure.dominated. -/
lemma scaledLimit {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n => ∫ u : ℝ, scaled (s n) u) atTop (𝓝 (√π : ℂ)) := by
  have cont (r : ℝ) : Continuous (scaled r) := by unfold scaled; fun_prop
  have lim (u : ℝ) : Tendsto (fun n => scaled (s n) u) atTop (𝓝 (scaled 0 u)) := by
    have c : Continuous fun r : ℝ => scaled r u :=
      Complex.continuous_exp.comp (continuous_const.sub (((continuous_const.mul
        continuous_ofReal).mul continuous_const).div_const _))
    exact (c.tendsto 0).comp hs
  have dom (r u : ℝ) : ‖scaled r u‖ ≤ Real.exp (-1*u^2) := by
    rw [scaled, norm_exp]
    apply le_of_eq
    congr 1
    simp [pow_succ, div_eq_mul_inv]
  have mass : (∫ u : ℝ, scaled 0 u) = (√π : ℂ) := by
    rw [← SquarePhase.bell, ← integral_complex_ofReal]
    congr 1; funext u; simp [scaled]
  rw [← mass]
  exact (MeasureTheory.Dominated.byFatou (fun n => (cont (s n)).measurable) (cont 0).measurable
    (Eventually.of_forall lim) (integrable_exp_neg_mul_sq one_pos)
    (fun n => Eventually.of_forall (dom (s n)))).2.2

lemma fourth {x : ℝ} (hx : 0 < x) : ∃ a : ℝ, 0 < a ∧ x = a^4 ∧ a = x^(1/4 : ℝ) ∧
    x^(3/2 : ℝ) = a^6 ∧ x^(-(3/4) : ℝ) = (a^3)⁻¹ := by
  refine ⟨x^(1/4 : ℝ), by positivity, ?_, rfl, ?_, ?_⟩
  · rw [← Real.rpow_mul_natCast hx.le]; norm_num
  · rw [← Real.rpow_mul_natCast hx.le]; norm_num
  · rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_neg hx.le]; norm_num

/-- Part (b). -/
theorem decays : Tendsto (fun x : ℝ =>
    Ai x * (2*√π*x^(1/4 : ℝ)*Real.exp (2/3*x^(3/2 : ℝ)) : ℝ)) atTop (𝓝 1) := by
  apply tendsto_of_seq_tendsto
  intro x hx
  have s : Tendsto (fun n => x n^(-(3/4) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp hx
  have rp : (√π:ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h := (scaledLimit s).div_const (√π:ℂ)
  rw [div_self rp] at h
  refine h.congr' ?_
  filter_upwards [hx.eventually_gt_atTop 0] with n hn
  obtain ⟨a, ha, e1, e2, e3, e4⟩ := fourth hn
  change _ = Ai (x n) * ((2*√π*(x n)^(1/4 : ℝ)*Real.exp (2/3*(x n)^(3/2 : ℝ)) : ℝ) : ℂ)
  rw [e3, e4, ← e2, e1, positive ha, Real.exp_neg]
  have an : (a:ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have ex : (Real.exp (2/3*a^6) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have sq : (π:ℂ) = √π*√π := by rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  push_cast at ex ⊢
  rw [sq]
  field_simp

/-! ### Step 3: a path over two passes -/

/-- The integrand after `z = √x w`. -/
def Φ (l : ℝ) (w : ℂ) : ℂ := exp (l*(w^3/3 + w))

lemma entireΦ (l : ℝ) : Differentiable ℂ (Φ l) := by unfold Φ; fun_prop

/-- The direction `e^{iπ/4}`. -/
def dir : ℂ := exp (π/4*I)

lemma dir_eq : dir = ((√2)⁻¹ : ℝ) + ((√2)⁻¹ : ℝ)*I := by
  have h : (√2/2 : ℝ) = (√2)⁻¹ := by
    have := Real.mul_self_sqrt (zero_le_two (α := ℝ)); field_simp; linarith
  rw [dir, show (π/4*I : ℂ) = ((π/4 : ℝ):ℂ)*I by push_cast; ring, exp_mul_I, ← ofReal_cos,
    ← ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four, h]

lemma root2 : (√2)⁻¹*√2 = 1 := inv_mul_cancel₀ (by positivity)

lemma dir2 : dir^2 = I := by
  have : ((√2)⁻¹ : ℝ)^2 = 1/2 := by rw [inv_pow, Real.sq_sqrt zero_le_two]; norm_num
  have c : (((√2)⁻¹ : ℝ) : ℂ)^2 = 1/2 := by rw [← ofReal_pow, this]; norm_num
  rw [dir_eq]
  linear_combination (1+2*Complex.I+Complex.I^2)*c + 1/2*I_sq

/-- The upper half line starts at `-1`. -/
lemma junction : I + ((-√2 : ℝ):ℂ)*dir = -1 := by
  have h : (((√2)⁻¹ : ℝ):ℂ)*(√2 : ℝ) = 1 := by rw [← ofReal_mul, root2, ofReal_one]
  rw [dir_eq]; push_cast at h ⊢; linear_combination (-1-I)*h

/-- The exponent on the upper half line. -/
lemma upper (l r : ℝ) : Φ l (I + r*dir) =
    exp ((2/3*l : ℝ)*I) * (exp ((-(l*r^2) : ℝ)) * exp ((l*r^3/3 : ℝ)*dir^3)) := by
  rw [Φ, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  linear_combination (l*I*r^2)*dir2 + (l*(I/3+r*dir)+l*r^2)*I_sq

lemma dir3 : dir^3 = (-(√2)⁻¹ : ℝ) + ((√2)⁻¹ : ℝ)*I := by
  rw [pow_succ, dir2, dir_eq]; push_cast; linear_combination ((√2:ℂ)⁻¹)*I_sq

/-- The real part of the exponent on the half line. -/
lemma realPart {l r : ℝ} (hl : 0 ≤ l) (hr : -√2 ≤ r) :
    -(l*r^2) + (((l*r^3/3 : ℝ):ℂ)*dir^3).re ≤ -(2/3*l)*r^2 := by
  have e : (((l*r^3/3 : ℝ):ℂ)*dir^3).re = -(l*r^2/3*((√2)⁻¹*r)) := by
    rw [re_ofReal_mul, dir3]
    simp only [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
    ring
  rw [e]
  have h : -1 ≤ (√2)⁻¹*r := by
    have := mul_le_mul_of_nonneg_left hr (show 0 ≤ (√2)⁻¹ by positivity)
    rwa [mul_neg, root2] at this
  have := mul_le_mul_of_nonneg_left h (show 0 ≤ l*r^2/3 by positivity)
  linarith

/-- The Gaussian bound on the half line. -/
lemma rayBound {l r : ℝ} (hl : 0 ≤ l) (hr : -√2 ≤ r) :
    ‖Φ l (I + r*dir)‖ ≤ Real.exp (-(2/3*l)*r^2) := by
  rw [upper, norm_mul, norm_exp_ofReal_mul_I, one_mul, ← Complex.exp_add, norm_exp, add_re,
    ofReal_re]
  exact Real.exp_le_exp.mpr (realPart hl hr)

lemma rayInt {l : ℝ} (hl : 0 < l) : IntegrableOn (fun r : ℝ => Φ l (I + r*dir)) (Ioi (-√2)) := by
  refine Integrable.mono' (integrable_exp_neg_mul_sq (by positivity : 0 < 2/3*l)).integrableOn
    (Continuous.aestronglyMeasurable (by unfold Φ; fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact rayBound hl.le (le_of_lt hr)

/-- The integral over the upper half line. -/
def U (l : ℝ) : ℂ := (∫ r in Ioi (-√2), Φ l (I + r*dir)) * dir

/-- The value on the lower half line is the complex conjugate. -/
lemma mirror (l : ℝ) (q : ℂ) : seg (Φ l) (-1) (conj q) = conj (seg (Φ l) (-1) q) := by
  have e (t : ℝ) : Φ l (AffineMap.lineMap (-1) (conj q) t) =
      conj (Φ l (AffineMap.lineMap (-1) q t)) := by
    simp only [Φ, AffineMap.lineMap_apply_module, Complex.real_smul]
    rw [← exp_conj]
    simp [map_ofNat]
  unfold seg
  simp_rw [e]
  rw [map_mul, map_sub, map_neg, map_one, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, integral_conj]

/-- The end of the upper half line at the height `R`. -/
def tip (R : ℝ) : ℂ := I + ((√2*(R-1) : ℝ):ℂ)*dir

lemma tip_eq (R : ℝ) : tip R = ((R-1 : ℝ):ℂ) + R*I := by
  have h : (((√2)⁻¹ : ℝ):ℂ)*(√2 : ℝ) = 1 := by rw [← ofReal_mul, root2, ofReal_one]
  rw [tip, dir_eq]; push_cast at h ⊢; linear_combination ((R-1)*(1+I))*h

lemma upperLimit {l : ℝ} (hl : 0 < l) :
    Tendsto (fun R => seg (Φ l) (-1) (tip R)) atTop (𝓝 (U l)) := by
  have e (R : ℝ) : seg (Φ l) (-1) (tip R) =
      (∫ r in (-√2)..(√2*(R-1)), Φ l (I + r*dir)) * dir := by
    rw [← onLine, junction]; rfl
  simp_rw [e]
  refine (intervalIntegral_tendsto_integral_Ioi _ (rayInt hl) ?_).mul_const _
  exact (tendsto_atTop_add_const_right _ (-1) tendsto_id).const_mul_atTop (by positivity)

/-- ana.asymptotics.airy.proof, step 3. The segment at the height `R`. -/
lemma connector {l R : ℝ} (hl : 0 ≤ l) (hR : 2 ≤ R) :
    ‖seg (Φ l) (1+R*I) (tip R)‖ ≤ Real.exp l * (R * Real.exp (-(2/3*l)*R)) := by
  have len : ‖tip R - (1+R*I)‖ = R-2 := by
    rw [tip_eq, show ((R-1 : ℝ):ℂ)+R*I - (1+R*I) = ((R-2 : ℝ):ℂ) by push_cast; ring, norm_real,
      Real.norm_of_nonneg (by linarith)]
  have b := segBound (f := Φ l) (x := 1+R*I) (y := tip R) (m := Real.exp l * Real.exp (-(2/3*l)*R))
    (fun t ht => ?_)
  · rw [len] at b
    refine b.trans ?_
    have : (0:ℝ) ≤ Real.exp l * Real.exp (-(2/3*l)*R) := by positivity
    nlinarith
  · let u := 1+t*(R-2)
    have hu : 1 ≤ u := by have := mul_nonneg ht.1 (sub_nonneg.mpr hR); linarith
    have hu' : u ≤ R := by nlinarith [ht.2]
    have e : (AffineMap.lineMap (1+R*I : ℂ) (tip R) t : ℂ) = (u:ℂ)+R*I := by
      rw [tip_eq]
      simp only [AffineMap.lineMap_apply_module, Complex.real_smul, u]; push_cast; ring
    have re : ((u+R*I : ℂ)^3/3 + (u+R*I)).re = u^3/3-u*R^2+u := by
      simp [pow_succ, div_eq_mul_inv]; ring
    rw [e, Φ, norm_exp, re_ofReal_mul, re, ← Real.exp_add, Real.exp_le_exp]
    have h1 : u^3/3-u*R^2+u ≤ u-2/3*u*R^2 := by
      have := pow_le_pow_left₀ (by linarith) hu' 2
      nlinarith [mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ u)]
    have h2 : u-2/3*u*R^2 ≤ 1-2/3*R := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left (h1.trans h2) hl]

lemma connectorLimit {l : ℝ} (hl : 0 < l) :
    Tendsto (fun R : ℝ => seg (Φ l) (1+R*I) (tip R)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (2/3*l) (by positivity)).const_mul
    (Real.exp l)
  simp_rw [Real.rpow_one, mul_zero] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_ge_atTop 2] with R hR using connector hl.le hR

/-- ana.asymptotics.airy.proof, step 3, for `x = a⁴`, `λ = a⁶`. The vertical line is replaced
by the two half lines, which give conjugate values. -/
theorem twoPasses {a : ℝ} (ha : 0 < a) :
    Ai (-((a^4 : ℝ):ℂ)) = a^2/(2*π*I) * (U (a^6) - conj (U (a^6))) := by
  have l0 : 0 < a^6 := by positivity
  have an : (a:ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  -- the substitution
  have e (y : ℝ) : E (-((a^4 : ℝ):ℂ)) ((a^2 : ℝ)+(a^2*y : ℝ)*I) = Φ (a^6) (1+y*I) := by
    rw [E, Φ]; congr 1; push_cast; ring
  have a2 : 0 < a^2 := by positivity
  have int : Integrable fun y : ℝ => Φ (a^6) (1+y*I) := by
    have h := (converges a2 (-((a^4 : ℝ):ℂ))).comp_mul_left' a2.ne'
    simp_rw [e] at h; exact h
  have sub := Measure.integral_comp_mul_left (fun y : ℝ => E (-((a^4 : ℝ):ℂ)) ((a^2 : ℝ)+y*I)) (a^2)
  rw [abs_of_pos (by positivity), Complex.real_smul] at sub
  simp_rw [e] at sub
  -- the vertical line as a limit
  have v : Tendsto (fun R : ℝ => seg (Φ (a^6)) (1+(-R:ℝ)*I) (1+R*I)) atTop
      (𝓝 ((∫ y : ℝ, Φ (a^6) (1+y*I)) * I)) := by
    simp_rw [onLine]
    exact (intervalIntegral_tendsto_integral int tendsto_neg_atTop_atBot tendsto_id).mul_const I
  -- the polygon
  have poly (R : ℝ) : seg (Φ (a^6)) (1+(-R:ℝ)*I) (1+R*I) =
      (seg (Φ (a^6)) (-1) (tip R) - conj (seg (Φ (a^6)) (-1) (tip R))) +
      (conj (seg (Φ (a^6)) (1+R*I) (tip R)) - seg (Φ (a^6)) (1+R*I) (tip R)) := by
    have d := entireΦ (a^6)
    have c0 : (1+(-R:ℝ)*I : ℂ) = conj (1+R*I) := by simp
    have m1 := mirror (a^6) (tip R)
    have m2 := mirror (a^6) (1+R*I)
    have s1 := detour d (-1) (1+R*I) (tip R)
    have s2 := detour d (-1) (1+(-R:ℝ)*I) (1+R*I)
    have s3 := congrArg conj s1
    rw [map_add] at s3
    rw [← c0] at m2
    linear_combination s2 - m2 + s1 - s3
  have cc (z : ℂ) : Tendsto conj (𝓝 z) (𝓝 (conj z)) := Complex.continuous_conj.tendsto z
  have u := upperLimit l0
  have k := connectorLimit l0
  have lim := (u.sub ((cc _).comp u)).add (((cc _).comp k).sub k)
  rw [map_zero, sub_zero, add_zero] at lim
  have val := tendsto_nhds_unique (v.congr poly) lim
  rw [← independent a2, line, ← val]
  have : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [sub]
  push_cast
  field_simp

/-! ### Step 4: the two contributions -/

/-- `|e^s-1| ≤ |s| max(1,e^{Re s})`. -/
lemma expBound (s : ℂ) : ‖exp s - 1‖ ≤ ‖s‖ * max 1 (Real.exp s.re) := by
  have der (t : ℝ) : HasDerivAt (fun t : ℝ => exp (t*s)) (exp (t*s)*s) t := by
    simpa using ((hasDerivAt_id t).ofReal_comp.mul_const s).cexp
  have h := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := max 1 (Real.exp s.re) * ‖s‖) (fun t _ => (der t).hasDerivWithinAt) (fun t ht => ?_)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  · simpa [mul_comm] using h
  · rw [norm_mul, norm_exp, re_ofReal_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rcases le_total 0 s.re with p|p
    · exact le_max_of_le_right (Real.exp_le_exp.mpr (by nlinarith [ht.2]))
    · exact le_max_of_le_left (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht.1 p))

/-- The constant of the error. -/
def C : ℝ := ∫ v : ℝ, |v|^3 * Real.exp (-(2/3)*v^2)

lemma cubicInt {b : ℝ} (hb : 0 < b) : Integrable fun v : ℝ => |v|^3 * Real.exp (-b*v^2) := by
  have h : Integrable fun v : ℝ => v^3 * Real.exp (-b*v^2) := by
    simpa using integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1:ℝ) < 3)
  refine h.norm.congr (Eventually.of_forall fun v => ?_)
  change ‖v^3 * _‖ = _
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]

lemma cubic {m : ℝ} (hm : 0 < m) : (∫ r : ℝ, |r|^3 * Real.exp (-(2/3*m^2)*r^2)) = C/m^4 := by
  have h := Measure.integral_comp_mul_left (fun v : ℝ => |v|^3 * Real.exp (-(2/3)*v^2)) m
  have e : (fun r : ℝ => |m*r|^3 * Real.exp (-(2/3)*(m*r)^2)) =
      fun r => m^3 * (|r|^3 * Real.exp (-(2/3*m^2)*r^2)) := by
    funext r
    rw [abs_mul, abs_of_pos hm, mul_pow, mul_assoc,
      show -(2/3)*(m*r)^2 = -(2/3*m^2)*r^2 by ring]
  rw [e, integral_const_mul, abs_of_pos (inv_pos.mpr hm), smul_eq_mul] at h
  change _ = _ * C at h
  field_simp at h ⊢
  linarith

lemma C_nonneg : 0 ≤ C := integral_nonneg fun v => by positivity

/-- ana.asymptotics.airy.proof, step 4. The contribution of the upper half line, `λ = m²`. -/
theorem contribution {m : ℝ} (hm : 1 ≤ m) :
    ‖U (m^2) - (exp ((2/3*m^2 : ℝ)*I) * (√π/m : ℝ)) * dir‖ ≤ 2*C/m^2 := by
  have m0 : 0 < m := one_pos.trans_le hm
  have l0 : 0 < m^2 := by positivity
  let P := exp ((2/3*m^2 : ℝ)*I)
  let g := fun r : ℝ => (Real.exp (-(m^2)*r^2) : ℂ)
  have gi : Integrable g := (integrable_exp_neg_mul_sq l0).ofReal
  have maj := cubicInt (by positivity : 0 < 2/3*m^2)
  have nd : ‖dir‖ = 1 := by
    rw [dir, show (π/4*I : ℂ) = ((π/4 : ℝ):ℂ)*I by push_cast; ring, norm_exp_ofReal_mul_I]
  -- the whole bell curve
  have full : (∫ r, g r) = ((√π/m : ℝ):ℂ) := by
    have h := Measure.integral_comp_mul_left (fun t : ℝ => Real.exp (-(t^2))) m
    rw [SquarePhase.bell, abs_of_pos (inv_pos.mpr m0), smul_eq_mul] at h
    rw [div_eq_inv_mul, ← h, ← integral_complex_ofReal]
    congr 1; funext r; simp only [g]; congr 2; ring
  -- the part to the left of `-√2`
  have left : ‖∫ r in Iic (-√2), g r‖ ≤ C/m^4 := by
    rw [← cubic m0]
    refine (norm_integral_le_of_norm_le maj.integrableOn ?_).trans
      (setIntegral_le_integral maj (Eventually.of_forall fun r => by positivity))
    filter_upwards [ae_restrict_mem measurableSet_Iic] with r hr
    have s2 : 1 ≤ √2 := Real.one_le_sqrt.mpr one_le_two
    have : 1 ≤ |r| := by rw [abs_of_nonpos (by linarith [mem_Iic.mp hr])]; linarith [mem_Iic.mp hr]
    simp only [g]
    rw [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← one_mul (Real.exp (-(m^2)*r^2))]
    exact mul_le_mul (one_le_pow₀ this)
      (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg l0.le (sq_nonneg r)])) (Real.exp_pos _).le
      (by positivity)
  -- the cubic term
  have near : ‖(∫ r in Ioi (-√2), Φ (m^2) (I + r*dir)) - P * ∫ r in Ioi (-√2), g r‖ ≤
      m^2/3*(C/m^4) := by
    rw [← integral_const_mul, ← integral_sub (rayInt l0) (gi.integrableOn.const_mul P), ← cubic m0,
      ← integral_const_mul]
    refine (norm_integral_le_of_norm_le (maj.const_mul _).integrableOn ?_).trans
      (setIntegral_le_integral (maj.const_mul _) (Eventually.of_forall fun r => by
        change 0 ≤ m^2/3*(|r|^3 * _); positivity))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' : -√2 ≤ r := le_of_lt hr
    let s := ((m^2*r^3/3 : ℝ):ℂ)*dir^3
    have eq : Φ (m^2) (I + r*dir) - P * g r = P * (g r * (exp s - 1)) := by
      rw [upper]
      have : exp ((-(m^2*r^2) : ℝ)) = g r := by
        simp only [g]; rw [ofReal_exp]; congr 2; ring
      rw [this]; simp only [P, s]; ring
    have ns : ‖s‖ = m^2/3*|r|^3 := by
      simp only [s]
      rw [norm_mul, norm_pow, nd, one_pow, mul_one, norm_real, Real.norm_eq_abs, abs_div, abs_mul,
        abs_pow r, abs_of_pos l0, abs_of_pos (by norm_num : (0:ℝ) < 3)]
      ring
    have mx : Real.exp (-(m^2)*r^2) * max 1 (Real.exp s.re) ≤ Real.exp (-(2/3*m^2)*r^2) := by
      rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le, mul_one, ← Real.exp_add]
      refine max_le (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg l0.le (sq_nonneg r)]))
        (Real.exp_le_exp.mpr ?_)
      rw [neg_mul]; exact realPart l0.le hr'
    rw [eq, norm_mul, norm_mul, norm_exp_ofReal_mul_I, one_mul]
    simp only [g]
    rw [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc _ ≤ Real.exp (-(m^2)*r^2) * (‖s‖ * max 1 (Real.exp s.re)) :=
          mul_le_mul_of_nonneg_left (expBound s) (Real.exp_pos _).le
      _ = ‖s‖ * (Real.exp (-(m^2)*r^2) * max 1 (Real.exp s.re)) := by ring
      _ ≤ ‖s‖ * Real.exp (-(2/3*m^2)*r^2) := mul_le_mul_of_nonneg_left mx (norm_nonneg _)
      _ = _ := by rw [ns]; ring
  have split := integral_add_compl (measurableSet_Iic (a := -√2)) gi
  rw [compl_Iic, full] at split
  have eq : U (m^2) - (P * (√π/m : ℝ)) * dir =
      (((∫ r in Ioi (-√2), Φ (m^2) (I + r*dir)) - P * ∫ r in Ioi (-√2), g r) -
        P * ∫ r in Iic (-√2), g r) * dir := by
    rw [U, ← split]; ring
  rw [eq, norm_mul, nd, mul_one]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]
  refine (add_le_add near left).trans ?_
  have h1 : m^2/3*(C/m^4) = C/m^2/3 := by field_simp
  have h2 : C/m^4 ≤ C/m^2 :=
    div_le_div_of_nonneg_left C_nonneg l0 (pow_le_pow_right₀ hm (by norm_num))
  have h3 : 0 ≤ C/m^2 := div_nonneg C_nonneg l0.le
  rw [h1, mul_div_assoc]
  linarith

/-- The error term in part (c). -/
def error (x : ℝ) : ℝ := (Ai (-x)).re * (√π*x^(1/4 : ℝ)) - Real.cos (2/3*x^(3/2 : ℝ) - π/4)

/-- Part (c), exactly for `x = a⁴`. -/
lemma oscillation {a : ℝ} (ha : 1 ≤ a) : (Ai (-((a^4 : ℝ):ℂ))).im = 0 ∧
    |(Ai (-((a^4 : ℝ):ℂ))).re * (√π*a) - Real.cos (2/3*a^6 - π/4)| ≤ 2*C/√π * (a^3)⁻¹ := by
  have a0 : 0 < a := one_pos.trans_le ha
  have sp : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  have pp : √π*√π = π := Real.mul_self_sqrt Real.pi_pos.le
  have val : Ai (-((a^4 : ℝ):ℂ)) = ((a^2/π*(U (a^6)).im : ℝ):ℂ) := by
    rw [twoPasses a0, sub_conj]
    have : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp
  rw [val, ofReal_im, ofReal_re]
  refine ⟨rfl, ?_⟩
  have h := contribution (one_le_pow₀ (n := 3) ha)
  rw [← pow_mul, show 3*2 = 6 by norm_num] at h
  let d := U (a^6) - (exp ((2/3*a^6 : ℝ)*I) * (√π/a^3 : ℝ)) * dir
  have im : (U (a^6)).im = √π/a^3 * Real.cos (2/3*a^6 - π/4) + d.im := by
    have m : ((exp ((2/3*a^6 : ℝ)*I) * (√π/a^3 : ℝ)) * dir).im =
        √π/a^3 * Real.cos (2/3*a^6 - π/4) := by
      rw [dir, mul_right_comm, ← Complex.exp_add,
        show ((2/3*a^6 : ℝ):ℂ)*I + π/4*I = ((2/3*a^6 + π/4 : ℝ):ℂ)*I by push_cast; ring,
        mul_comm, im_ofReal_mul, exp_ofReal_mul_I_im]
      congr 1
      rw [← Real.cos_pi_div_two_sub, ← Real.cos_neg]
      congr 1; ring
    simp only [d]
    rw [sub_im, m]; ring
  have eq : a^2/π*(U (a^6)).im * (√π*a) - Real.cos (2/3*a^6 - π/4) = a^3/√π * d.im := by
    have q : a^2/π = a^2/(√π*√π) := by rw [pp]
    rw [im, q]
    generalize Real.cos (2/3*a^6 - π/4) = k
    generalize √π = w at sp
    field_simp; ring
  rw [eq, abs_mul, abs_of_pos (by positivity)]
  calc _ ≤ a^3/√π * (2*C/a^6) :=
        mul_le_mul_of_nonneg_left ((abs_im_le_norm d).trans h) (by positivity)
    _ = _ := by field_simp

/-- ana.asymptotics.airy.proof. The whole statement: absolute convergence, independence of the
line and the equation, the decay for `x → ∞`, and the oscillation with its error for
`x → -∞`. -/
theorem airy :
    (∀ c : ℝ, 0 < c → ∀ x : ℂ, Integrable (fun y : ℝ => exp ((c+y*I)^3/3 - x*(c+y*I))) ∧
      1/(2*π*I) * ((∫ y : ℝ, exp ((c+y*I)^3/3 - x*(c+y*I))) * I) = Ai x) ∧
    (∀ x : ℂ, DifferentiableAt ℂ Ai x ∧ DifferentiableAt ℂ (deriv Ai) x ∧
      deriv (deriv Ai) x = x * Ai x) ∧
    Tendsto (fun x : ℝ => Ai x * (2*√π*x^(1/4 : ℝ)*Real.exp (2/3*x^(3/2 : ℝ)) : ℝ)) atTop (𝓝 1) ∧
    ∃ r : ℝ → ℝ, r =O[atTop] (fun x : ℝ => x^(-(3/4) : ℝ)) ∧
      ∀ᶠ x : ℝ in atTop, Ai (-x) =
        ((1/(√π*x^(1/4 : ℝ)) * (Real.cos (2/3*x^(3/2 : ℝ) - π/4) + r x) : ℝ) : ℂ) := by
  refine ⟨fun c hc x => ⟨converges hc x, independent hc x⟩, fun x =>
    ⟨(equation x).1, (equation x).2.differentiableAt, (equation x).2.deriv⟩, decays, error, ?_, ?_⟩
  · refine IsBigO.of_bound (2*C/√π) ?_
    filter_upwards [eventually_ge_atTop 1] with x hx
    have x0 : 0 < x := one_pos.trans_le hx
    obtain ⟨a, ha, e1, e2, e3, e4⟩ := fourth x0
    have a1 : 1 ≤ a := e2 ▸ Real.one_le_rpow hx (by norm_num)
    rw [error, e3, e4, ← e2, e1, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    exact (oscillation a1).2
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have x0 : 0 < x := one_pos.trans_le hx
    obtain ⟨a, ha, e1, e2, e3, e4⟩ := fourth x0
    have a1 : 1 ≤ a := e2 ▸ Real.one_le_rpow hx (by norm_num)
    have im : (Ai (-(x:ℂ))).im = 0 := by rw [e1]; exact (oscillation a1).1
    have sp : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
    apply Complex.ext
    · rw [ofReal_re, error, ← e2]; field_simp; ring
    · rw [im, ofReal_im]

end
end Arche.Lessons.Asymptotics.Airy
