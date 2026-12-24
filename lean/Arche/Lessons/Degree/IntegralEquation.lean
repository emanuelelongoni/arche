import Arche.Lessons.Degree.CompactMaps
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! x.top.degree.integral-equation.solution. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory unitInterval
namespace Arche.Lessons.Degree.IntegralEquation

variable (k : C(I × I, ℝ)) (g : C(I,ℝ))

omit k g in
/-- Integrals depend continuously on a parameter. -/
lemma param {f : I × I → ℝ} (h : Continuous f) : Continuous fun t : I => ∫ s : I, f (t,s) := by
  have := continuous_parametric_integral_of_continuous (μ := (volume : Measure I))
    (f := fun t s => f (t,s)) h isCompact_univ
  simpa using this

/-- The right side of the equation. -/
def T (x : C(I,ℝ)) : C(I,ℝ) where
  toFun t := g t + ∫ s : I, k (t,s) * √(1 + |x s|)
  continuous_toFun := by
    refine g.continuous.add (param (f := fun z => k z * √(1 + |x z.2|)) ?_)
    fun_prop

lemma apply (x : C(I,ℝ)) (t : I) : T k g x t = g t + ∫ s : I, k (t,s) * √(1 + |x s|) := rfl

lemma int {f : I → ℝ} (h : Continuous f) : Integrable f :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

lemma mean_le {f : I → ℝ} {c : ℝ} (hc : ∀ s, |f s| ≤ c) : |∫ s, f s| ≤ c := by
  have := norm_integral_le_of_norm_le_const (μ := (volume : Measure I)) (f := f) (C := c)
    (Eventually.of_forall hc)
  simpa using this

lemma root_le {x : C(I,ℝ)} {R : ℝ} (hx : ‖x‖ ≤ R) (s : I) : √(1 + |x s|) ≤ √(1+R) :=
  Real.sqrt_le_sqrt (by linarith [x.norm_coe_le_norm s, Real.norm_eq_abs (x s)])

/-- The root of `1 + |a|` changes by at most `|a - b|`. -/
lemma root_lip (a b : ℝ) : |√(1 + |a|) - √(1 + |b|)| ≤ |a - b| := by
  have ha : 1 ≤ √(1 + |a|) := Real.one_le_sqrt.mpr (by linarith [abs_nonneg a])
  have hb : 1 ≤ √(1 + |b|) := Real.one_le_sqrt.mpr (by linarith [abs_nonneg b])
  have e : (√(1 + |a|) - √(1 + |b|)) * (√(1 + |a|) + √(1 + |b|)) = |a| - |b| := by
    ring_nf
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
  calc _ ≤ |√(1 + |a|) - √(1 + |b|)| * (√(1 + |a|) + √(1 + |b|)) :=
        le_mul_of_one_le_right (abs_nonneg _) (by linarith)
    _ = |(|a| - |b|)| := by
      rw [← e, abs_mul, abs_of_pos (by linarith : 0 < √(1 + |a|) + √(1 + |b|))]
    _ ≤ _ := abs_abs_sub_abs_le a b

/-- x.top.degree.integral-equation.solution, step 1. The map is continuous. -/
theorem T_continuous : Continuous (T k g) := by
  apply LipschitzWith.continuous (K := ‖k‖₊)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ContinuousMap.norm_le _ (by positivity)]
  intro t
  have e : (T k g x - T k g y) t = ∫ s : I, k (t,s) * (√(1 + |x s|) - √(1 + |y s|)) := by
    simp only [sub_apply, apply, mul_sub]
    rw [integral_sub (int (by fun_prop)) (int (by fun_prop))]
    ring
  rw [e, Real.norm_eq_abs]
  apply mean_le
  intro s
  rw [abs_mul]
  exact mul_le_mul (k.norm_coe_le_norm _) ((root_lip _ _).trans ((x - y).norm_coe_le_norm s))
    (abs_nonneg _) (norm_nonneg _)

lemma T_le {x : C(I,ℝ)} {R : ℝ} (hx : ‖x‖ ≤ R) (t : I) : |T k g x t| ≤ ‖g‖ + ‖k‖ * √(1+R) := by
  rw [apply]
  refine (abs_add_le _ _).trans (add_le_add (g.norm_coe_le_norm t) (mean_le ?_))
  intro s
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul (k.norm_coe_le_norm _) (root_le hx s) (Real.sqrt_nonneg _) (norm_nonneg _)

/-- x.top.degree.integral-equation.solution, step 1. The values on a ball lie in a compact set,
by the theorem of Arzelà and Ascoli. -/
theorem T_compact (R : ℝ) : ∃ K, IsCompact K ∧ MapsTo (T k g) (closedBall 0 R) K := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact I ℝ
  let A := (fun x => e (T k g x)) '' closedBall 0 R
  have eq : Equicontinuous ((↑) : A → I → ℝ) := by
    intro t₀
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    let J := fun t : I => |g t₀ - g t| + √(1+R) * ∫ s : I, |k (t₀,s) - k (t,s)|
    have cJ : Continuous J := by
      refine (continuous_const.sub g.continuous).abs.add (continuous_const.mul
        (param (f := fun z => |k (t₀,z.2) - k z|) (by fun_prop)))
    have J0 : J t₀ = 0 := by simp [J]
    filter_upwards [cJ.continuousAt.eventually (gt_mem_nhds (J0.trans_lt hε))] with t ht
    rintro ⟨_,x,hx,rfl⟩
    have hx : ‖x‖ ≤ R := by simpa using hx
    refine lt_of_le_of_lt ?_ ht
    change |T k g x t₀ - T k g x t| ≤ _
    have e : T k g x t₀ - T k g x t =
        (g t₀ - g t) + ∫ s : I, (k (t₀,s) - k (t,s)) * √(1 + |x s|) := by
      simp only [apply, sub_mul]
      rw [integral_sub (int (by fun_prop)) (int (by fun_prop))]
      ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono (int (by fun_prop))
      (int (by fun_prop)) fun s => ?_)
    change |(k (t₀,s) - k (t,s)) * √(1 + |x s|)| ≤ √(1+R) * |k (t₀,s) - k (t,s)|
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right (root_le hx s) (abs_nonneg _)
  have cA : IsCompact (closure A) := by
    apply BoundedContinuousFunction.arzela_ascoli
      (Icc (-(‖g‖ + ‖k‖ * √(1+R))) (‖g‖ + ‖k‖ * √(1+R))) isCompact_Icc A _ eq
    rintro _ t ⟨x,hx,rfl⟩
    exact abs_le.mp (T_le k g (by simpa using hx) t)
  refine ⟨e.symm '' closure A, cA.image e.symm.continuous, fun x hx => ?_⟩
  exact ⟨e (T k g x), subset_closure ⟨x,hx,rfl⟩, e.symm_apply_apply _⟩

/-- x.top.degree.integral-equation.solution, step 2. No solution of a shrunken equation is large. -/
theorem bound : ∃ R > 0, ∀ x : C(I,ℝ), ∀ l ∈ Ioo (0:ℝ) 1, x = l • T k g x → ‖x‖ < R := by
  -- beyond `R` the right side is smaller than the norm
  refine ⟨2*‖g‖ + ‖k‖^2 + 2, by positivity, fun x l hl e => ?_⟩
  by_contra! n
  have a : ‖x‖ ≤ ‖g‖ + ‖k‖ * √(1+‖x‖) := by
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro t
    have := congrArg (fun y : C(I,ℝ) => y t) e
    simp only [smul_apply, smul_eq_mul] at this
    rw [this, norm_mul, Real.norm_of_nonneg hl.1.le]
    calc _ ≤ 1 * ‖T k g x t‖ := mul_le_mul_of_nonneg_right hl.2.le (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact T_le k g le_rfl t
  have s := Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖x‖)
  nlinarith [sq_nonneg (√(1+‖x‖) - ‖k‖)]

/-- x.top.degree.integral-equation.solution. The equation has a continuous solution. -/
theorem solution : ∃ x : C(I,ℝ), ∀ t, x t = g t + ∫ s : I, k (t,s) * √(1 + |x s|) := by
  obtain ⟨R,hR,h⟩ := bound k g
  have cl : closure (ball (0 : C(I,ℝ)) R) = closedBall 0 R := closure_ball _ hR.ne'
  obtain ⟨K,cK,mK⟩ := T_compact k g R
  rcases CompactMaps.alternative isBounded_ball isOpen_ball (mem_ball_self hR) cK
    (T_continuous k g).continuousOn (by rwa [cl]) with ⟨x,_,e⟩ | ⟨x,hx,l,hl,e⟩
  · exact ⟨x,fun t => (congrArg (fun y : C(I,ℝ) => y t) e).symm⟩
  · rw [frontier_ball _ hR.ne'] at hx
    exact ((h x l hl e).ne (by simpa using hx)).elim

end Arche.Lessons.Degree.IntegralEquation
