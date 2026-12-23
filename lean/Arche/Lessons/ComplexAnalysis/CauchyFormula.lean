import Mathlib
import Arche.Lessons.ComplexAnalysis.Goursat
namespace Arche.Lessons.ComplexAnalysis.CauchyFormula
open Primitive Goursat Filter Metric Set Complex
open scoped Topology
noncomputable section

variable {a z : ℂ} {r : ℝ} {f : ℂ → ℂ}

lemma vanish {R : ℝ} (hr : 0 < r) (hR : r < R) (hz : z ∈ ball a R)
    (hc : ContinuousOn f (ball a R))
    (hd : ∀ w ∈ ball a R, w ≠ z → DifferentiableAt ℂ f w) :
    circleIntegral f a r = 0 := by
  have tri : ∀ x ∈ ball a R, ∀ y ∈ ball a R, ∀ w ∈ ball a R,
      seg f x y + seg f y w + seg f w x = 0 := by
    intro x hx y hy w hw
    apply goursat _ isOpen_ball z hz f hc
      (fun v hv ne => (hd v hv ne).differentiableWithinAt) ⟨x,y,w⟩
    exact convexHull_min (by simp only [insert_subset_iff,singleton_subset_iff]; exact ⟨hx,hy,hw⟩) (convex_ball a R)
  have H := (primitive f a R hc tri).1
  apply circleIntegral.integral_eq_zero_of_hasDerivWithinAt (f := seg f a) hr.le
  exact fun w hw => (H w (mem_ball.mpr ((mem_sphere.mp hw).trans_lt hR))).hasDerivWithinAt

lemma away (hr : 0 < r) {w : ℂ} (hw : w ∈ sphere a r) : w-a ≠ 0 := by
  rintro h
  rw [sub_eq_zero.mp h, mem_sphere, dist_self] at hw
  exact hr.ne hw

lemma geometric (hf : ContinuousOn f (sphere a r)) (hz : ‖z-a‖ < r) :
    HasSum (fun k : ℕ => (z-a)^k * circleIntegral (fun w => f w / (w-a)^(k+1)) a r)
      (circleIntegral (fun w => f w / (w-z)) a r) := by
  have hr := (norm_nonneg _).trans_lt hz
  let G := fun (k : ℕ) (w : ℂ) => (z-a)^k * (f w / (w-a)^(k+1))
  have C (k) : ContinuousOn (G k) (sphere a r) :=
    continuousOn_const.mul (hf.div ((continuousOn_id.sub continuousOn_const).pow _)
      (fun _ hw => pow_ne_zero _ (away hr hw)))
  obtain ⟨M,hM⟩ := (isCompact_sphere a r).exists_bound_of_continuousOn hf
  have S := (summable_geometric_of_lt_one (by positivity : 0 ≤ ‖z-a‖/r)
    ((div_lt_one hr).mpr hz)).mul_right (M/r)
  have U := tendstoUniformlyOn_tsum (f := G) (s := sphere a r) S (by
    intro k w hw
    have e : ‖w-a‖ = r := by rw [← dist_eq_norm]; exact mem_sphere.mp hw
    simp only [G,norm_mul,norm_div,norm_pow,e,div_pow,pow_succ]
    calc
      _ = ‖z-a‖^k/r^k * (‖f w‖/r) := by ring
      _ ≤ _ := by gcongr; exact hM w hw)
  have H := U.tendsto_circleIntegral_of_continuousOn hr.le
    (Eventually.of_forall fun s => continuousOn_finsetSum s fun i _ => C i)
  have E : circleIntegral (fun w => ∑' k, G k w) a r =
      circleIntegral (fun w => f w/(w-z)) a r := by
    apply circleIntegral.integral_congr hr.le
    intro w hw
    have n := away hr hw
    have d : w-z ≠ 0 := by
      intro q
      rw [← sub_eq_zero.mp q, ← dist_eq_norm, mem_sphere.mp hw] at hz
      exact lt_irrefl _ hz
    have b : ‖(z-a)/(w-a)‖ < 1 := by
      rw [norm_div, ← dist_eq_norm w a, mem_sphere.mp hw, div_lt_one hr]
      exact hz
    have eq (k : ℕ) : G k w = ((z-a)/(w-a))^k * (f w/(w-a)) := by
      simp only [G, pow_succ, div_eq_mul_inv, mul_inv_rev, mul_pow]; ring
    simp_rw [eq]
    rw [tsum_mul_right, tsum_geometric_of_norm_lt_one b,
      show 1 - (z-a)/(w-a) = (w-z)/(w-a) by field_simp; ring]
    field_simp
  rw [E] at H
  refine H.congr' (Eventually.of_forall fun s => ?_)
  rw [circleIntegral.integral_fun_sum (fun i _ => (C i).circleIntegrable hr.le)]
  simp only [G,circleIntegral.integral_const_mul]

lemma mode (hr : 0 < r) (k : ℕ) :
    circleIntegral (fun w => 1 / (w-a)^(k+1)) a r =
      if k = 0 then 2*Real.pi*I else 0 := by
  have e (t : ℝ) : deriv (circleMap a r) t • (1 / (circleMap a r t-a)^(k+1)) =
      (I/(r:ℂ)^k) * exp ((-(k:ℂ)*I)*t) := by
    rw [deriv_circleMap, circleMap_sub_center, circleMap_zero, smul_eq_mul,
      show -(k:ℂ)*I*t = -(k*(t*I)) by ring, exp_neg, exp_natCast_mul, pow_succ, mul_pow]
    have hn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have he := exp_ne_zero ((t:ℂ)*I)
    field_simp
  unfold circleIntegral
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul]
  split_ifs with hk
  · simp [hk, Complex.real_smul]; ring
  · have ne : -(k:ℂ)*I ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hk)) I_ne_zero
    rw [integral_exp_mul_complex ne]
    have eq : exp (-(k:ℂ)*I*((↑(2*Real.pi : ℝ)):ℂ)) = 1 := by
      convert exp_int_mul_two_pi_mul_I (-(k:ℤ)) using 2
      push_cast; ring
    rw [eq]; simp

lemma kernel (hz : ‖z-a‖ < r) :
    circleIntegral (fun w => 1/(w-z)) a r = 2*Real.pi*I := by
  have H := geometric (f := fun _ => 1) continuousOn_const hz
  simp_rw [mode ((norm_nonneg _).trans_lt hz)] at H
  rw [← H.tsum_eq, tsum_eq_single 0 (fun k h => by simp [h])]
  simp

/-- ana.complex.cauchy-formula.proof. Vanishing, the integral formula at
every interior point, and the parametrized mean value at the centre. -/
theorem cauchyFormula {U : Set ℂ} (ho : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hr : 0 < r) (sub : closedBall a r ⊆ U) :
    circleIntegral f a r = 0 ∧
    (∀ z : ℂ, ‖z-a‖ < r → f z = (2*Real.pi*I)⁻¹ *
      circleIntegral (fun w => f w/(w-z)) a r) ∧
    f a = (2*(Real.pi:ℂ))⁻¹ * ∫ t : ℝ in 0..2*Real.pi, f (circleMap a r t) := by
  obtain ⟨δ,hδ,h⟩ := (isCompact_closedBall a r).exists_thickening_subset_open ho sub
  rw [thickening_closedBall hδ hr.le] at h
  have lt : r < δ+r := by linarith
  have d (w) (hw : w ∈ ball a (δ+r)) := hf.differentiableAt (ho.mem_nhds (h hw))
  have C := hf.continuousOn.mono h
  have zero := vanish hr lt (mem_ball_self (hr.trans lt) : a ∈ ball a (δ+r))
    C (fun w hw _ => d w hw)
  have formula (z : ℂ) (hz : ‖z-a‖ < r) :
      f z = (2*Real.pi*I)⁻¹ * circleIntegral (fun w => f w/(w-z)) a r := by
    have hz' : z ∈ ball a (δ+r) := by rw [mem_ball,dist_eq_norm]; exact hz.trans lt
    have ne (w) (hw : w ∈ sphere a r) : w ≠ z := by
      rintro rfl
      rw [← dist_eq_norm,mem_sphere.mp hw] at hz
      exact lt_irrefl _ hz
    have cg := (continuousOn_dslope (isOpen_ball.mem_nhds hz')).mpr ⟨C,d z hz'⟩
    have zg := vanish hr lt hz' cg
      (fun w hw hwz => (differentiableAt_dslope_of_ne hwz).mpr (d w hw))
    have cs := hf.continuousOn.mono (sphere_subset_closedBall.trans sub)
    have den : ContinuousOn (fun w => w-z) (sphere a r) :=
      continuousOn_id.sub continuousOn_const
    have dn (w) (hw : w ∈ sphere a r) := sub_ne_zero.mpr (ne w hw)
    have E : circleIntegral (dslope f z) a r =
        circleIntegral (fun w => f w/(w-z)) a r -
          f z * circleIntegral (fun w => 1/(w-z)) a r := by
      rw [← circleIntegral.integral_const_mul, ← circleIntegral.integral_sub
        (f := fun w => f w/(w-z)) (g := fun w => f z*(1/(w-z)))
        ((cs.div den dn).circleIntegrable hr.le)
        ((continuousOn_const.mul (continuousOn_const.div den dn)).circleIntegrable hr.le)]
      apply circleIntegral.integral_congr hr.le
      intro w hw
      simp only [dslope_of_ne _ (ne w hw),slope_def_field,sub_div,mul_one_div]
    rw [E,kernel hz] at zg
    rw [sub_eq_zero.mp zg]
    have hn : (2*Real.pi*I : ℂ) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
    field_simp
  refine ⟨zero,formula,?_⟩
  have eq (t : ℝ) : deriv (circleMap a r) t •
      (f (circleMap a r t)/(circleMap a r t-a)) = I * f (circleMap a r t) := by
    rw [deriv_circleMap,circleMap_sub_center,smul_eq_mul]
    have hn : circleMap 0 r t ≠ 0 := circleMap_ne_center hr.ne'
    field_simp
  have m := formula a (by simpa using hr)
  unfold circleIntegral at m
  simp_rw [eq] at m
  rw [intervalIntegral.integral_const_mul] at m
  refine m.trans ?_
  rw [mul_inv_rev]
  have hi := I_ne_zero
  field_simp
end
end Arche.Lessons.ComplexAnalysis.CauchyFormula
