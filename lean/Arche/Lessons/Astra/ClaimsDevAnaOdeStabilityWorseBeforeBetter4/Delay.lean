import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter4.Delay
open MeasureTheory Set Real Filter Topology
noncomputable section

def solves (l : ℝ) (x y : ℝ → ℝ) :=
  ∀ t, HasDerivAt x (l*y t) t ∧ HasDerivAt y (l*x t) t

lemma scalar (a : ℝ) (u : ℝ → ℝ) (h : ∀ t, HasDerivAt u (a*u t) t) (t : ℝ) :
    u t = exp (a*t) * u 0 := by
  have d (s : ℝ) : HasDerivAt (fun z => u z * exp (-(a*z))) 0 s := by
    convert (h s).mul (((hasDerivAt_id' s).const_mul a).neg.exp) using 1
    ring
  have e : u t * exp (-(a*t)) = u 0 := by
    simpa using is_const_of_deriv_eq_zero (fun z => (d z).differentiableAt)
      (fun z => (d z).deriv) t 0
  rw [exp_neg, ← div_eq_mul_inv, div_eq_iff (exp_pos _).ne'] at e
  exact e.trans (mul_comm _ _)

lemma plus (l : ℝ) (x y : ℝ → ℝ) (h : solves l x y) (t : ℝ) :
    x t + y t = exp (l*t)*(x 0+y 0) := by
  apply scalar l (fun s => x s + y s)
  intro s
  convert (h s).1.add (h s).2 using 1
  ring

theorem certificate (l : ℝ) (hl : 0 < l) (x y : ℝ → ℝ) (h : solves l x y) :
    (∀ t, x t + y t = exp (l*t)*(x 0+y 0) ∧
      x t - y t = exp (-(l*t))*(x 0-y 0)) ∧
    ((Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0)) ↔ x 0+y 0=0) ∧
    (x 0+y 0 ≠ 0 → ∀ c : ℝ, 0 < c → ∃ T : ℝ,
      (∀ t, |x t + y t| = c ↔ t = T) ∧
      solves l (fun t => x t/10) (fun t => y t/10) ∧
      ∀ X Y, solves l X Y → X 0 = x 0/10 → Y 0 = y 0/10 →
        ∀ t, |X t + Y t| = c ↔ t = T + log 10/l) := by
  have hp := plus l x y h
  have hm (t : ℝ) : x t - y t = exp (-(l*t))*(x 0-y 0) := by
    rw [← neg_mul]
    apply scalar (-l) (fun s => x s - y s)
    intro s
    convert (h s).1.sub (h s).2 using 1
    ring
  have he : Tendsto (fun t : ℝ => exp (-(l*t))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hl)
  refine ⟨fun t => ⟨hp t,hm t⟩, ⟨?_,?_⟩,?_⟩
  · rintro ⟨hx,hy⟩
    have q : Tendsto (fun _ : ℝ => x 0 + y 0) atTop (𝓝 (0:ℝ)) := by
      have eq : (fun t => exp (-(l*t)) * (x t + y t)) = (fun _ : ℝ => x 0+y 0) := by
        funext t
        rw [hp, exp_neg, ← mul_assoc, inv_mul_cancel₀ (exp_pos _).ne', one_mul]
      rw [← eq]
      simpa using he.mul (hx.add hy)
    exact tendsto_nhds_unique tendsto_const_nhds q
  · intro hz
    have e : Tendsto (fun t => x t - y t) atTop (𝓝 0) := by
      rw [show (fun t => x t - y t) = (fun t => exp (-(l*t)) * (x 0-y 0)) from funext hm]
      simpa using he.mul_const (x 0-y 0)
    have a (t : ℝ) : x t + y t = 0 := by rw [hp,hz,mul_zero]
    constructor
    · convert e.div_const 2 using 1
      · ext t; linarith [a t]
      · simp
    · convert e.div_const (-2) using 1
      · ext t; linarith [a t]
      · simp
  · intro hn c hc
    let T := log (c / |x 0 + y 0|) / l
    have hit (t : ℝ) : |x t + y t| = c ↔ t = T := by
      rw [hp, abs_mul, abs_of_pos (exp_pos _), ← eq_div_iff (abs_pos.mpr hn).ne']
      have pos := div_pos hc (abs_pos.mpr hn)
      unfold T
      rw [eq_div_iff hl.ne', mul_comm t l, ← Real.exp_eq_exp (x := l*t) (y := log (c / |x 0 + y 0|)), Real.exp_log pos]
    refine ⟨T,hit,?_,?_⟩
    · intro t
      constructor
      · convert (h t).1.div_const 10 using 1; ring
      · convert (h t).2.div_const 10 using 1; ring
    · intro X Y hXY hX hY t
      have eq : X t + Y t = x (t-log 10/l) + y (t-log 10/l) := by
        rw [plus l X Y hXY,hX,hY,hp,mul_sub,mul_div_cancel₀ _ hl.ne',
          Real.exp_sub,Real.exp_log (by norm_num : (0:ℝ)<10)]
        ring
      rw [eq,hit,sub_eq_iff_eq_add]

end
end Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter4.Delay
