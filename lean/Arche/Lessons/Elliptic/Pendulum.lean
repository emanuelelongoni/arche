import Mathlib
import Arche.Lessons.Elliptic.Agm
open Filter Real Set MeasureTheory
open scoped Topology
noncomputable section
namespace Arche.Lessons.Elliptic.Pendulum
open Agm

lemma constant {f : ℝ → ℝ} (d : ∀ t, HasDerivAt f 0 t) (t : ℝ) : f t = f 0 :=
  is_const_of_deriv_eq_zero (fun x => (d x).differentiableAt) (fun x => (d x).deriv) t 0

lemma primitive {f : ℝ → ℝ} (h : Continuous f) (a t : ℝ) :
    HasDerivAt (fun x => ∫ y in a..x, f y) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

variable {p v : ℝ → ℝ} {w a : ℝ}

lemma energy (dp : ∀ t, HasDerivAt p (v t) t)
    (dv : ∀ t, HasDerivAt v (-w^2*sin (p t)) t) (pa : p 0 = a) (rest : v 0 = 0) (t : ℝ) :
    v t ^ 2 = 4*w^2*(sin (a/2)^2-sin (p t/2)^2) := by
  have d : ∀ x, HasDerivAt (fun y => v y^2/2-w^2*cos (p y)) 0 x := by
    intro x
    convert (((dv x).pow 2).div_const 2).sub ((dp x).cos.const_mul (w^2)) using 1
    ring
  have h := constant d t
  rw [pa,rest,show a = 2*(a/2) by ring,show p t = 2*(p t/2) by ring,
    cos_two_mul',cos_two_mul', show cos (a/2)^2 = 1-sin (a/2)^2 by linarith [sin_sq_add_cos_sq (a/2)], show cos (p t/2)^2 = 1-sin (p t/2)^2 by linarith [sin_sq_add_cos_sq (p t/2)]] at h
  nlinarith

-- The two components rotate together, even at a turning point.
lemma phase (dp : ∀ t, HasDerivAt p (v t) t)
    (dv : ∀ t, HasDerivAt v (-w^2*sin (p t)) t) (pa : p 0 = a) (rest : v 0 = 0) :
    ∃ θ : ℝ → ℝ, θ 0 = π/2 ∧ (∀ t, HasDerivAt θ (w*cos (p t/2)) t) ∧
      ∀ t, sin (p t/2) = sin (a/2)*sin (θ t) := by
  let θ := fun t => π/2 + ∫ x in (0 : ℝ)..t, w*cos (p x/2)
  have cp : Continuous p := continuous_iff_continuousAt.mpr fun t => (dp t).continuousAt
  have dt (t) : HasDerivAt θ (w*cos (p t/2)) t :=
    (primitive (f := fun x => w*cos (p x/2)) (by fun_prop) 0 t).const_add _
  have init : θ 0 = π/2 := by simp [θ]
  refine ⟨θ,init,dt,fun t => ?_⟩
  let X := fun x => 2*w*(sin (p x/2)-sin (a/2)*sin (θ x))
  let Y := fun x => v x-2*w*sin (a/2)*cos (θ x)
  by_cases hw : w = 0
  · have z (x) : v x = 0 := by have h := energy dp dv pa rest x; rw [hw] at h; nlinarith
    have e := constant (f := p) (fun x => by simpa [z] using dp x) t
    have r := constant (f := θ) (fun x => by simpa [hw] using dt x) t
    simp [e,pa,r,init]
  have dx (x) : HasDerivAt X (w*cos (p x/2)*Y x) x := by
    convert ((((dp x).div_const 2).sin.sub ((dt x).sin.const_mul (sin (a/2)))).const_mul (2*w)) using 1
    unfold Y; ring
  have dy (x) : HasDerivAt Y (-w*cos (p x/2)*X x) x := by
    convert (dv x).sub ((dt x).cos.const_mul (2*w*sin (a/2))) using 1
    unfold X
    rw [show sin (p x) = 2*sin (p x/2)*cos (p x/2) by rw [← sin_two_mul]; ring_nf]
    ring
  have d (x) : HasDerivAt (fun y => X y^2+Y y^2) 0 x := by
    convert ((dx x).pow 2).add ((dy x).pow 2) using 1
    ring
  have h := constant d t
  rw [show X 0 = 0 by simp [X,pa,init],show Y 0 = 0 by simp [Y,rest,init]] at h
  have e : X t = 0 := by nlinarith [sq_nonneg (Y t)]
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by exact mul_ne_zero two_ne_zero hw))

lemma quadrature (ha : 0 < a) (hu : a < π) :
    ∃ H : ℝ → ℝ, StrictMono H ∧ (∀ t, HasDerivAt H (F 1 (cos (a/2)) t) t) ∧
      ∀ t, H (t+2*π) = H t + 4*I 1 (cos (a/2)) := by
  let f := F 1 (cos (a/2))
  have b := cos_pos_of_mem_Ioo (x := a/2) ⟨by linarith, by linarith⟩
  have r (t : ℝ) : 0 < 1^2*cos t^2+cos (a/2)^2*sin t^2 := by
    by_cases h : cos t = 0
    · have e := sin_sq_add_cos_sq t
      rw [h] at e
      rw [show sin t^2 = 1 by linarith]
      positivity
    · positivity
  have c : Continuous f := by
    unfold f F
    apply Continuous.div continuous_const (by fun_prop)
    exact fun t => (sqrt_pos.mpr (r t)).ne'
  let H := fun t => ∫ y in (0 : ℝ)..t, f y
  have d (t) : HasDerivAt H (f t) t := primitive c 0 t
  have increasing : StrictMono H := by
    apply strictMono_of_deriv_pos
    intro t
    rw [(d t).deriv]
    exact one_div_pos.mpr (sqrt_pos.mpr (r t))
  refine ⟨H,increasing,d,?_⟩
  have sym (x) : f (π-x) = f x := by simp [f,F,sin_pi_sub,cos_pi_sub]
  have refl (x) : HasDerivAt (fun t => H (π-t)+H t) 0 x := by
    convert ((d (π-x)).comp x ((hasDerivAt_id' x).const_sub π)).add (d x) using 1
    · rfl
    rw [sym]; ring
  have h := constant refl (π/2)
  have zero : H 0 = 0 := by simp [H]
  have half : H (π/2) = I 1 (cos (a/2)) := by
    unfold H
    rw [intervalIntegral.integral_of_le pi_div_two_pos.le,integral_Ioc_eq_integral_Ioo]; rfl
  rw [show π-π/2 = π/2 by ring,half,sub_zero,zero] at h
  have shift (x) : HasDerivAt (fun t => H (t+π)-H t) 0 x := by
    convert ((d (x+π)).comp x ((hasDerivAt_id' x).add_const π)).sub (d x) using 1
    · rfl
    simp [f,F,sin_add_pi,cos_add_pi]
  intro t
  have s (x) := constant shift x
  simp only [zero_add,zero] at s
  rw [show t+2*π = t+π+π by ring]
  linarith [s t,s (t+π)]

lemma strip (ha : 0 < a) (hu : a < π) (hw : 0 < w)
    (dp : ∀ t, HasDerivAt p (v t) t)
    (dv : ∀ t, HasDerivAt v (-w^2*sin (p t)) t) (pa : p 0 = a) (rest : v 0 = 0)
    (t : ℝ) : p t/2 ∈ Ioo (-(π/2)) (π/2) := by
  have b := cos_pos_of_mem_Ioo (x := a/2) ⟨by linarith, by linarith⟩
  have c : Continuous p := continuous_iff_continuousAt.mpr fun x => (dp x).continuousAt
  have avoid (x) : sin (p x/2)^2 ≠ 1 := by
    intro h
    have e := energy dp dv pa rest x
    rw [h,show sin (a/2)^2-1 = -cos (a/2)^2 by linarith [sin_sq_add_cos_sq (a/2)]] at e
    have : 0 < 4*w^2*cos (a/2)^2 := by positivity
    nlinarith
  constructor
  · by_contra! h
    obtain ⟨x,hx⟩ := intermediate_value_univ t 0 c (show -π ∈ Icc (p t) (p 0) from
      ⟨by linarith, by linarith⟩)
    exact avoid x (by rw [hx,neg_div,sin_neg,sin_pi_div_two]; norm_num)
  · by_contra! h
    obtain ⟨x,hx⟩ := intermediate_value_univ 0 t c (show π ∈ Icc (p 0) (p t) from
      ⟨by linarith, by linarith⟩)
    exact avoid x (by rw [hx,sin_pi_div_two]; norm_num)


-- The open interval avoids the singular velocity at the upper endpoint.
set_option maxHeartbeats 750000 in
lemma quarter (ha : 0 < a) (hu : a < π) (hw : 0 < w) :
    (∫ x in Ioo 0 a, 1/(2*w*√(sin (a/2)^2-sin (x/2)^2))) = (1/w)*I 1 (cos (a/2)) := by
  let k := sin (a/2)
  have hk : 0 < k := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have ku : k < 1 := by
    simpa [k] using sin_lt_sin_of_lt_of_le_pi_div_two (show -(π/2) ≤ a/2 by linarith)
      le_rfl (show a/2 < π/2 by linarith)
  let f := fun t => 2*arcsin (k*sin t)
  have rng (t) : k*sin t ∈ Ioo (-1) 1 :=
    ⟨by nlinarith [neg_one_le_sin t],by nlinarith [sin_le_one t]⟩
  have mono : StrictMonoOn f (Icc 0 (π/2)) := by
    intro x hx y hy h
    apply mul_lt_mul_of_pos_left _ two_pos
    apply strictMonoOn_arcsin (Ioo_subset_Icc_self (rng x)) (Ioo_subset_Icc_self (rng y))
    exact mul_lt_mul_of_pos_left (sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [hx.1,pi_pos]) hy.2 h) hk
  have image : f '' Ioo 0 (π/2) = Ioo 0 a := by
    rw [ContinuousOn.image_Ioo_of_strictMonoOn pi_div_two_pos.le
      (show ContinuousOn f _ by unfold f; fun_prop) mono]
    simp [f,k,arcsin_sin (show -(π/2) ≤ a/2 by linarith) (show a/2 ≤ π/2 by linarith)]
    ring_nf
  have d : ∀ t ∈ Ioo 0 (π/2), HasDerivWithinAt f
      (2*(1/√(1-(k*sin t)^2)*(k*cos t))) (Ioo 0 (π/2)) t :=
    fun t _ => (((hasDerivAt_arcsin (rng t).1.ne' (rng t).2.ne).comp (h := fun y => k*sin y) t
      ((Real.hasDerivAt_sin t).const_mul k)).const_mul 2).hasDerivWithinAt
  rw [← image,integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo d
    (mono.monotoneOn.mono Ioo_subset_Icc_self),I,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have c := cos_pos_of_mem_Ioo (x := t) ⟨by linarith [ht.1,pi_pos],ht.2⟩
  have e : sin (f t/2) = k*sin t := by
    rw [show f t/2 = arcsin (k*sin t) by unfold f; ring]
    exact sin_arcsin (rng t).1.le (rng t).2.le
  have r : 1^2*cos t^2+cos (a/2)^2*sin t^2 = 1-(k*sin t)^2 := by
    unfold k
    nlinarith [sin_sq_add_cos_sq t,congrArg (· * sin t^2) (sin_sq_add_cos_sq (a/2))]
  have v : sin (a/2)^2-sin (f t/2)^2 = (k*cos t)^2 := by
    rw [e]; unfold k
    nlinarith [congrArg (sin (a/2)^2 * ·) (sin_sq_add_cos_sq t)]
  simp only [smul_eq_mul,F,r,v,sqrt_sq (mul_pos hk c).le]
  field_simp

/-- x.ana.elliptic.pendulum.solution. The least positive period of a motion
released from rest, expressed using the common limit of the two means. -/
theorem period (ha : 0 < a) (hu : a < π) (hw : 0 < w)
    (dp : ∀ t, HasDerivAt p (v t) t)
    (dv : ∀ t, HasDerivAt v (-w^2*sin (p t)) t) (pa : p 0 = a) (rest : v 0 = 0) :
    ∃ m : ℝ, 0 < m ∧ Tendsto (fun n => (means 1 (cos (a/2)) n).1) atTop (𝓝 m) ∧
      Tendsto (fun n => (means 1 (cos (a/2)) n).2) atTop (𝓝 m) ∧
      2*π/(w*m) = 4*(∫ x in Ioo 0 a, 1/(2*w*√(sin (a/2)^2-sin (x/2)^2))) ∧
      IsLeast {T : ℝ | 0 < T ∧ Function.Periodic p T} (2*π/(w*m)) := by
  have inside := strip ha hu hw dp dv pa rest
  obtain ⟨θ,init,dθ,s⟩ := phase dp dv pa rest
  obtain ⟨H,mono,dH,shift⟩ := quadrature ha hu
  have rad (t) : F 1 (cos (a/2)) (θ t) = 1/cos (p t/2) := by
    have e : 1^2*cos (θ t)^2+cos (a/2)^2*sin (θ t)^2 = cos (p t/2)^2 := by
      have u := sin_sq_add_cos_sq (p t/2)
      rw [s,mul_pow] at u
      nlinarith [sin_sq_add_cos_sq (θ t),congrArg (· * sin (θ t)^2) (sin_sq_add_cos_sq (a/2))]
    rw [F,e,sqrt_sq (cos_pos_of_mem_Ioo (inside t)).le]
  have time (t) : H (θ t)-w*t = H (π/2) := by
    have d (x) : HasDerivAt (fun y => H (θ y)-w*y) 0 x := by
      convert ((dH (θ x)).comp x (dθ x)).sub ((hasDerivAt_id' x).const_mul w) using 1
      · rfl
      rw [rad]
      field_simp [(cos_pos_of_mem_Ioo (inside x)).ne']
      ring
    simpa [init] using constant d t
  have b := cos_pos_of_mem_Ioo (x := a/2) ⟨by linarith, by linarith⟩
  obtain ⟨m,hm,l,u,g,_⟩ := gauss zero_lt_one b
  let T := 2*π/(w*m)
  have length : w*T = 4*I 1 (cos (a/2)) := by rw [g]; unfold T; field_simp; ring
  have turn (t) : θ (t+T) = θ t+2*π := by
    apply mono.injective
    rw [shift]
    linarith [time (t+T),time t]
  have q : T = 4*(∫ x in Ioo 0 a, 1/(2*w*√(sin (a/2)^2-sin (x/2)^2))) := by
    rw [quarter ha hu hw,g]; unfold T; field_simp; ring
  refine ⟨m,hm,l,u,q,⟨by positivity,fun t => ?_⟩,?_⟩
  · have eq := strictMonoOn_sin.injOn (Ioo_subset_Icc_self (inside (t+T)))
      (Ioo_subset_Icc_self (inside t)) (by rw [s,s t,turn,sin_add_two_pi])
    linarith
  · rintro r ⟨hr,per⟩
    have k := sin_pos_of_pos_of_lt_pi (show 0 < a/2 by linarith) (by linarith)
    have e := s r
    rw [show p r = a by simpa [pa] using (per 0).trans pa] at e
    have one : sin (θ r) = 1 := mul_left_cancel₀ k.ne' (by rw [← e,mul_one])
    obtain ⟨n,hn⟩ := sin_eq_one_iff.mp one
    have lt : π/2 < θ r := mono.lt_iff_lt.mp (by linarith [time r,mul_pos hw hr])
    have hn' : 0 < n := by
      by_contra! h
      have h' : (n : ℝ) ≤ 0 := by exact_mod_cast h
      nlinarith [mul_nonpos_of_nonpos_of_nonneg h' pi_pos.le]
    have hn'' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have le := mono.monotone (show π/2+2*π ≤ θ r by nlinarith [mul_le_mul_of_nonneg_right hn'' pi_pos.le])
    rw [shift] at le
    change T ≤ r
    exact le_of_mul_le_mul_left (by linarith [time r]) hw

/-- x.ana.elliptic.pendulum.solution. Two iterations enclose the common
limit and certify the period multiplier rounded to three decimal places. -/
theorem numerical :
    ∃ m : ℝ, Tendsto (fun n => (means 1 (cos ((π/2)/2)) n).1) atTop (𝓝 m) ∧
      0.84715 < m ∧ m < 0.84725 ∧ 1.1795 < 1/m ∧ 1/m < 1.1805 := by
  rw [show π/2/2 = π/4 by ring,cos_pi_div_four]
  let b := √2/2
  have hb : 0.70710678 ≤ b ∧ b ≤ 0.70710679 := by
    have l : 1.41421356 ≤ √2 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have u : √2 ≤ 1.41421358 := sqrt_le_iff.mpr (by norm_num)
    unfold b; constructor <;> linarith
  obtain ⟨m,hm,l,_,_,e⟩ := gauss zero_lt_one (show 0 < b by linarith [hb.1])
  have a₁ : 0.85355339 ≤ (means 1 b 1).1 ∧ (means 1 b 1).1 ≤ 0.853553395 := by
    change 0.85355339 ≤ (1+b)/2 ∧ (1+b)/2 ≤ 0.853553395
    constructor <;> linarith [hb.1,hb.2]
  have b₁ : 0.84089640 ≤ (means 1 b 1).2 ∧ (means 1 b 1).2 ≤ 0.84089643 := by
    change 0.84089640 ≤ √(1*b) ∧ √(1*b) ≤ 0.84089643
    rw [one_mul, le_sqrt (by norm_num) (by linarith [hb.1]),sqrt_le_iff]
    refine ⟨?_,by norm_num,?_⟩ <;> linarith [hb.1,hb.2]
  let A := (means 1 b 1).1
  let B := (means 1 b 1).2
  have a₂ : 0.847215 < (A+B)/2 ∧ (A+B)/2 < 0.847225 := by
    unfold A B
    constructor <;> linarith [a₁.1,a₁.2,b₁.1,b₁.2]
  have b₂ : 0.847195 ≤ √(A*B) ∧ √(A*B) ≤ 0.847205 := by
    have lo := mul_le_mul a₁.1 b₁.1 (by norm_num) (by linarith [a₁.1])
    have hi := mul_le_mul a₁.2 b₁.2 (by linarith [b₁.1]) (by norm_num)
    unfold A B
    rw [le_sqrt (by norm_num) (by linarith),sqrt_le_iff]
    refine ⟨?_,by norm_num,?_⟩ <;> linarith
  have bound : √(A*B) ≤ m ∧ m ≤ (A+B)/2 := e 1
  refine ⟨m,l,?_,?_,(lt_div_iff₀ hm).mpr ?_,(div_lt_iff₀ hm).mpr ?_⟩ <;>
    linarith [bound.1,bound.2,b₂.1,a₂.2]
end Arche.Lessons.Elliptic.Pendulum
