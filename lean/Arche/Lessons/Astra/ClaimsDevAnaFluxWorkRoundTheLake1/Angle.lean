import Arche.Lessons.Forms.Winding
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFluxWorkRoundTheLake1.Angle
open Set Complex Arche.Lessons.Forms.Winding
open scoped Real Topology RealInnerProductSpace ComplexConjugate

def field (z : ℂ) := z * I / (‖z‖:ℂ)^2

lemma angularRate (z v : ℂ) : ⟪field z,v⟫ = (z⁻¹ * v).im := by
  rw [field,← Complex.ofReal_pow, div_eq_mul_inv,mul_comm,
    ← Complex.ofReal_inv,← Complex.real_smul,real_inner_smul_left,
    real_inner_eq_re_inner ℂ,Complex.sq_norm]
  change _ * (v * conj (z * I)).re = _
  rw [mul_comm z⁻¹,← div_eq_mul_inv,div_im]
  simp
  ring

inductive Travel (γ : ℝ → ℂ) : ℝ → ℝ → ℝ → Prop
| arc {a b : ℝ} (hab : a ≤ b) (v : ℝ → ℂ)
    (d : ∀ t ∈ Icc a b, HasDerivWithinAt γ (v t) (Icc a b) t)
    (c : ContinuousOn v (Icc a b)) :
    Travel γ a b (∫ t in a..b, ⟪field (γ t), v t⟫)
| join {a b c u v : ℝ} : Travel γ a b u → Travel γ b c v → Travel γ a c (u+v)

variable {γ : ℝ → ℂ} {a b u : ℝ}

lemma increment (w : ℝ → ℂ) (hw : Continuous w) (p : Travel γ a b u) :
    a ≤ b ∧ (EqOn (cexp ∘ w) γ (Icc a b) → u = (w b).im - (w a).im) := by
  induction p with
  | @arc a b hab v d c =>
    refine ⟨hab,fun e => ?_⟩
    simp_rw [angularRate]
    have cg : ContinuousOn γ (Icc a b) := fun t ht => (d t ht).continuousWithinAt
    have cn : ContinuousOn (fun t => ((γ t)⁻¹ * v t).im) (Icc a b) :=
      Complex.continuous_im.comp_continuousOn ((cg.inv₀ (fun t ht => by
        rw [← e ht]; exact exp_ne_zero _)).mul c)
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (continuous_im.comp hw).continuousOn _ (cn.intervalIntegrable_of_Icc hab)
    intro t ht
    have D := (d t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have h := liftDeriv w γ hw t D.differentiableAt
      (Filter.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2) fun _ hx => e hx)
    change HasDerivAt (fun x => (2*π)⁻¹ * (w x).im)
      ((2*π)⁻¹ * ((γ t)⁻¹ * deriv γ t).im) t at h
    simpa only [D.deriv,← mul_assoc,mul_inv_cancel₀ (by positivity : 2*π ≠ 0),one_mul]
      using h.const_mul (2*π)
  | join _ _ ih ij =>
    refine ⟨ih.1.trans ij.1,fun h => ?_⟩
    rw [ih.2 (h.mono (Icc_subset_Icc_right ij.1)),ij.2 (h.mono (Icc_subset_Icc_left ih.1))]
    ring
