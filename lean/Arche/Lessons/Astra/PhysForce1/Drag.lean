import Mathlib
open Real Set Filter
open scoped Topology
noncomputable section
namespace Arche.Lessons.Astra.PhysForce1.Drag

structure Fall where
  m : ℝ
  g : ℝ
  k : ℝ
  hm : 0 < m
  hg : 0 < g
  hk : 0 < k

namespace Fall
variable (p : Fall)

def W := √(p.m*p.g/p.k)
def τ := p.W/p.g
def v (t : ℝ) := p.W * tanh (t / p.τ)
def s (t : ℝ) := p.m/p.k * log (cosh (t/p.τ))
def f (y : ℝ) := p.g - p.k/p.m * (|y| * y)
def Solution (y : ℝ → ℝ) := y 0 = 0 ∧ ∀ t ≥ 0, HasDerivWithinAt y (p.f (y t)) (Ici 0) t

lemma wp : 0 < p.W := sqrt_pos.mpr (div_pos (mul_pos p.hm p.hg) p.hk)
lemma tp : 0 < p.τ := div_pos p.wp p.hg
lemma w2 : p.W^2 = p.m*p.g/p.k := sq_sqrt (div_pos (mul_pos p.hm p.hg) p.hk).le
lemma wt : p.W * p.τ = p.m/p.k := by
  rw [τ, ← mul_div_assoc, ← sq, w2]
  field_simp [p.hg.ne',p.hk.ne']

lemma dtanh (x : ℝ) : HasDerivAt tanh (1 - tanh x ^ 2) x := by
  have a := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (cosh_pos x).ne'
  rw [show (sinh / cosh) = tanh from funext fun y => (tanh_eq_sinh_div_cosh y).symm] at a
  refine a.congr_deriv ?_
  rw [tanh_eq_sinh_div_cosh]
  field_simp [(cosh_pos x).ne']

lemma dv (t : ℝ) : HasDerivAt p.v (p.g - p.k/p.m * (p.v t)^2) t := by
  refine (((dtanh _).comp t ((hasDerivAt_id' t).div_const p.τ)).const_mul p.W).congr_deriv ?_
  have h : p.k/p.m * p.W^2 = p.g := by rw [w2]; field_simp [p.hk.ne',p.hm.ne']
  change p.W * ((1 - tanh (t / p.τ) ^ 2) * (1 / p.τ)) = _
  rw [v,mul_pow,← mul_assoc (p.k/p.m),h]
  have hw : p.W / p.τ = p.g := by rw [τ]; field_simp [p.wp.ne',p.hg.ne']
  linear_combination (1 - tanh (t / p.τ)^2) * hw

lemma vp {t : ℝ} (ht : 0 < t) : 0 < p.v t := by
  rw [v,tanh_eq_sinh_div_cosh]
  exact mul_pos p.wp (div_pos (sinh_pos_iff.mpr (div_pos ht p.tp)) (cosh_pos _))

lemma sol : p.Solution p.v := by
  have vz : p.v 0 = 0 := by simp [v]
  refine ⟨vz,fun t ht => (p.dv t).hasDerivWithinAt.congr_deriv ?_⟩
  have h : 0 ≤ p.v t := ht.eq_or_lt.elim (fun e => by rw [← e,vz]) fun l => (p.vp l).le
  rw [f,abs_of_nonneg h,sq]

lemma smooth : ContDiff ℝ 1 p.f := by
  have d (x : ℝ) : HasDerivAt (fun y : ℝ => |y| * y) (2*|x|) x := by
    rcases lt_trichotomy x 0 with l|e|g
    · rw [abs_of_neg l]
      refine (((hasDerivAt_id' x).neg.mul (hasDerivAt_id' x)).congr_deriv (by simp; ring)).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds l] with y hy
      simp [abs_of_neg hy]
    · subst x
      simp only [abs_zero,mul_zero,hasDerivAt_iff_tendsto_slope_zero,zero_add,sub_zero,smul_eq_mul]
      have h := (continuous_abs.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      rw [abs_zero] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      change y ≠ 0 at hy
      field_simp
    · rw [abs_of_pos g]
      refine (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).congr_deriv (by ring)).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds g] with y hy
      simp [abs_of_pos hy]
  have c : ContDiff ℝ 1 (fun y : ℝ => |y| * y) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x => (d x).differentiableAt,?_⟩
    rw [show deriv (fun y : ℝ => |y| * y) = (fun x => 2 * |x|) from funext fun x => (d x).deriv]
    fun_prop
  exact contDiff_const.sub (contDiff_const.mul c)

lemma unique {y : ℝ → ℝ} (h : p.Solution y) : EqOn y p.v (Ici 0) := by
  intro t ht
  have cy : ContinuousOn y (Icc 0 t) := fun r hr =>
    (h.2 r hr.1).continuousWithinAt.mono Icc_subset_Ici_self
  have cv : ContinuousOn p.v (Icc 0 t) := fun r _ => (p.dv r).continuousAt.continuousWithinAt
  have hc := (isCompact_Icc.image_of_continuousOn cy).union (isCompact_Icc.image_of_continuousOn cv)
  obtain ⟨K,hK⟩ := p.smooth.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => p.f) (s := fun _ => _)
    (fun _ _ => hK) cy (fun r hr => (h.2 r hr.1).mono (Ici_subset_Ici.mpr hr.1))
    (fun r hr => Or.inl (mem_image_of_mem y (Ico_subset_Icc_self hr)))
    cv (fun r hr => (p.sol.2 r hr.1).mono (Ici_subset_Ici.mpr hr.1))
    (fun r hr => Or.inr (mem_image_of_mem p.v (Ico_subset_Icc_self hr)))
    (h.1.trans p.sol.1.symm) (right_mem_Icc.mpr ht)

lemma ds (t : ℝ) : HasDerivAt p.s (p.v t) t := by
  refine ((((hasDerivAt_id' t).div_const p.τ).cosh.log (cosh_pos _).ne').const_mul (p.m/p.k)).congr_deriv ?_
  simp only [v,tanh_eq_sinh_div_cosh,← wt]
  field_simp [p.tp.ne',(cosh_pos _).ne']

lemma integral (t : ℝ) : (∫ u in (0:ℝ)..t, p.v u) = p.s t := by
  have cv : Continuous p.v := continuous_iff_continuousAt.mpr fun r => (p.dv r).continuousAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => p.ds r) (cv.intervalIntegrable _ _)]
  simp [s]

lemma compare {y z : ℝ → ℝ} (dy : ∀ t, HasDerivAt y (z t) t)
    (hy : y 0 = 0) (hz : ∀ t > 0, 0 < z t) (t : ℝ) (ht : 0 < t) : 0 < y t := by
  have a : StrictMonoOn y (Ici 0) := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici _)
    (fun r _ => (dy r).continuousAt.continuousWithinAt)
    (fun r _ => (dy r).hasDerivWithinAt) (fun r hr => hz r (by rwa [interior_Ici] at hr))
  exact hy ▸ a self_mem_Ici (mem_Ici.mpr ht.le) ht

lemma early (t : ℝ) (ht : 0 < t) : p.s t < p.g/2*t^2 := by
  have a (r : ℝ) (hr : 0 < r) : 0 < p.g*r - p.v r := by
    refine compare (fun u => ((hasDerivAt_id' u).const_mul p.g).sub (p.dv u))
      (by simp [v]) (fun u hu => ?_) r hr
    simpa using mul_pos (div_pos p.hk p.hm) (sq_pos_of_pos (p.vp hu))
  apply sub_pos.mp
  refine compare (fun u => (((hasDerivAt_id' u).pow 2).const_mul (p.g/2)).sub (p.ds u))
    (by simp [s]) (fun u hu => ?_) t ht
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  linarith [a u hu]

lemma ratio (u : ℝ) : tanh u = (1 - exp (-2*u))/(1 + exp (-2*u)) ∧
    log (cosh u) - (u - log 2) = log (1 + exp (-2*u)) := by
  have a : exp u * exp (-2*u) = exp (-u) := by rw [← exp_add]; ring_nf
  constructor
  · rw [tanh_eq,← a]
    field_simp [exp_pos]
  · have e : cosh u = exp u / 2 * (1 + exp (-2*u)) := by rw [cosh_eq,← a]; ring
    rw [e,Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),log_exp]
    ring

lemma tail : Tendsto (fun t => exp (-2*(t/p.τ))) atTop (𝓝 0) := by
  apply tendsto_exp_atBot.comp
  exact (tendsto_const_mul_atBot_of_neg (show (-2:ℝ) < 0 by norm_num)).mpr
    (tendsto_id.atTop_div_const p.tp)

lemma terminal : Tendsto p.v atTop (𝓝 p.W) := by
  have h := (((p.tail.const_sub 1).div (p.tail.const_add 1) (by norm_num)).const_mul p.W)
  rw [sub_zero,add_zero,div_one,mul_one] at h
  exact h.congr fun t => by simp only [Pi.div_apply,v,(ratio _).1]

lemma late : Tendsto (fun t => p.s t - (p.W*t - p.m/p.k * log 2)) atTop (𝓝 0) := by
  have h := ((p.tail.const_add 1).log (by norm_num)).const_mul (p.m/p.k)
  rw [add_zero,log_one,mul_zero] at h
  refine h.congr fun t => ?_
  rw [← (ratio _).2,s,← wt]
  field_simp [p.tp.ne']

lemma eliminate (t : ℝ) (ht : 0 ≤ t) :
    p.v t = p.W * √(1-exp (-2*p.k*p.s t/p.m)) := by
  let u := t/p.τ
  have a : -2*p.k*p.s t/p.m = -(log (cosh u) + log (cosh u)) := by
    unfold s u
    field_simp [p.hm.ne',p.hk.ne']
    ring
  have e : exp (-2*p.k*p.s t/p.m) = 1 - tanh u^2 := by
    rw [a,exp_neg,exp_add,exp_log (cosh_pos _),tanh_eq_sinh_div_cosh]
    field_simp [(cosh_pos u).ne']
    nlinarith [cosh_sq_sub_sinh_sq u]
  have h : 0 ≤ tanh u := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_nonneg (sinh_nonneg_iff.mpr (div_nonneg ht p.tp.le)) (cosh_pos _).le
  rw [e,sub_sub_cancel,sqrt_sq h]
  rfl

lemma equation (y d : ℝ) : d = p.f y ↔ p.m*d = p.m*p.g - p.k*|y| * y := by
  have he : p.m * p.f y = p.m*p.g - p.k*|y| * y := by
    unfold f
    field_simp [p.hm.ne']
  rw [← he,mul_right_inj' p.hm.ne']

theorem drag :
    p.Solution p.v ∧ (∀ y, p.Solution y → EqOn y p.v (Ici 0)) ∧
    (∀ t ≥ 0, (∫ u in (0:ℝ)..t, p.v u) = p.s t) ∧
    (∀ t ≥ 0, p.v t < p.W) ∧ Tendsto p.v atTop (𝓝 p.W) ∧
    (∀ t > 0, p.s t < p.g/2*t^2) ∧
    Tendsto (fun t => p.s t - (p.W*t - p.m/p.k * log 2)) atTop (𝓝 0) ∧
    (∀ t ≥ 0, p.v t = p.W * √(1-exp (-2*p.k*p.s t/p.m))) := by
  exact ⟨p.sol,fun _ => p.unique,fun t _ => p.integral t,
    fun t _ => mul_lt_of_lt_one_right p.wp (tanh_lt_one _),p.terminal,p.early,p.late,p.eliminate⟩

end Fall
end Arche.Lessons.Astra.PhysForce1.Drag
