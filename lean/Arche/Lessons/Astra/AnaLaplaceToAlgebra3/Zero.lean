import Arche.Lessons.Astra.AnaLaplaceToAlgebra3.Rules
import Arche.Lessons.Astra.AnaLaplaceToAlgebra3.Unique

namespace Arche.Lessons.Astra.AnaLaplaceToAlgebra3.Zero
open Shared Set Filter Topology MeasureTheory
noncomputable section

variable {a b : ℝ} {f g : Signal}

lemma increase (hf : Moderate a f) (h : a ≤ b) : Moderate b f := by
  obtain ⟨ha,hc,hi,M,hM,e⟩ := hf
  refine ⟨ha.trans h,hc,hi,M,hM,fun t ht => (e t ht).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right h (zero_le_one.trans ht))) hM

lemma recover (hf : Moderate a f) (hz : ∀ p : ℂ, a < p.re → lap f p = 0) :
    ∀ t > 0, f t = 0 := by
  refine Unique.vanishing hf (lt_add_one a) zero_lt_one (fun n => hz _ ?_)
  rw [Complex.ofReal_re]
  exact (lt_add_one a).trans (lt_add_of_pos_right _ (by positivity))

theorem halfLine (hf : Moderate a f) (hg : Moderate b g) (h : ∀ t > 0, conv f g t = 0) :
    (∀ t > 0, f t = 0) ∨ (∀ t > 0, g t = 0) := by
  let c := max a b
  have mf : Moderate c f := increase hf (le_max_left a b)
  have mg : Moderate c g := increase hg (le_max_right a b)
  have prod (p : ℂ) (hp : c < p.re) : lap f p * lap g p = 0 := by
    rw [← (Rules.product mf mg hp).2]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [h t ht,mul_zero,Pi.zero_apply]
  by_cases hz : ∀ p : ℂ, c < p.re → lap f p = 0
  · exact Or.inl (recover mf hz)
  push Not at hz
  obtain ⟨p,hp,hn⟩ := hz
  right
  apply recover mg
  have hd : DifferentiableOn ℂ (lap g) {q : ℂ | c < q.re} :=
    fun q hq => (Rules.holo mg (p := q) hq).differentiableWithinAt
  have he : lap g =ᶠ[𝓝 p] (fun _ => 0) := by
    filter_upwards [(Rules.holo mf hp).continuousAt.eventually_ne hn,
      Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hp)] with q hne hq
    exact (mul_eq_zero.mp (prod q hq)).resolve_left hne
  exact fun _ hq =>
    (hd.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const (convex_halfSpace_re_gt c).isPreconnected hp he hq

def first (t : ℝ) := Complex.exp (Complex.I * t)
def second (t : ℝ) := Complex.exp (2 * Complex.I * t)

lemma cycle : Function.Periodic first (2*Real.pi) := by
  intro t
  unfold first
  push_cast
  rw [mul_add,Complex.exp_add,mul_comm Complex.I (2*Real.pi),Complex.exp_two_pi_mul_I,mul_one]

lemma circle (t : ℝ) : (∫ s in (0:ℝ)..(2*Real.pi), first (t-s) * second s) = 0 := by
  have e (s : ℝ) : first (t-s) * second s = first t * Complex.exp (Complex.I*s) := by
    unfold first second
    rw [← Complex.exp_add, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul,integral_exp_mul_complex Complex.I_ne_zero]
  push_cast
  rw [mul_comm Complex.I (2*Real.pi),Complex.exp_two_pi_mul_I,mul_zero,Complex.exp_zero,
    sub_self,zero_div,mul_zero]

theorem certificate :
    (∀ (a b : ℝ) (f g : Signal), Moderate a f → Moderate b g → (∀ t > 0, conv f g t = 0) →
      (∀ t > 0, f t = 0) ∨ (∀ t > 0, g t = 0)) ∧
    ∃ f g : Signal, Continuous f ∧ Continuous g ∧
      Function.Periodic f (2*Real.pi) ∧ Function.Periodic g (2*Real.pi) ∧ f ≠ 0 ∧ g ≠ 0 ∧
      ∀ t : ℝ, (∫ s in (0:ℝ)..(2*Real.pi), f (t-s) * g s) = 0 := by
  refine ⟨fun _ _ _ _ => halfLine,first,second,by unfold first; fun_prop,
    by unfold second; fun_prop,cycle,?_,?_,?_,circle⟩
  · have eq (s : ℝ) : second s = first s * first s := by
      unfold second first
      rw [← Complex.exp_add]
      congr 1
      ring
    intro t
    rw [eq,cycle t,eq]
  · exact fun h => Complex.exp_ne_zero _ (congrFun h 0)
  · exact fun h => Complex.exp_ne_zero _ (congrFun h 0)

end
end Arche.Lessons.Astra.AnaLaplaceToAlgebra3.Zero
