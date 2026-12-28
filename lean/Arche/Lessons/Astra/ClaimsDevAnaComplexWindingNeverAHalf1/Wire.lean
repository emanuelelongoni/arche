import Arche.Lessons.EntirePaths.ResiduePaths
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaComplexWindingNeverAHalf1.Wire

open Set Complex MeasureTheory Arche.Lessons.EntirePaths.ResiduePaths
open scoped Real
noncomputable section
abbrev J := Icc (0:ℝ) 1
abbrev P : ℂ := 2 * π * I
def Lift (γ : ℝ → ℂ) (θ : ℝ → ℝ) : Prop :=
  ContinuousOn θ J ∧ ∀ t ∈ J, γ t = ‖γ t‖ * exp (θ t * P)

def logLift (γ : ℝ → ℂ) (θ : ℝ → ℝ) (t : ℝ) :=
  (Real.log ‖γ t‖ : ℂ) + θ t * P

lemma props {γ θ} (c : ContinuousOn γ J) (h : ∀ t ∈ J, γ t ≠ 0) (e : Lift γ θ) :
    ContinuousOn (logLift γ θ) J ∧ ∀ t ∈ J, exp (logLift γ θ t) = γ t := by
  refine ⟨(continuous_ofReal.comp_continuousOn (c.norm.log (fun x hx => norm_ne_zero_iff.mpr
    (h x hx)))).add ((continuous_ofReal.comp_continuousOn e.1).mul continuousOn_const), ?_⟩
  intro t ht
  rw [logLift, exp_add, ← ofReal_exp, Real.exp_log (norm_pos_iff.mpr (h t ht))]
  exact (e.2 t ht).symm

lemma diff {t : ℝ} {w γ : ℝ → ℂ} (hw : ContinuousAt w t) (hp : HasDerivAt γ (deriv γ t) t)
    (eq : exp ∘ w =ᶠ[𝓝 t] γ) : HasDerivAt w (deriv γ t / γ t) t := by
  have hn : γ t ≠ 0 := eq.eq_of_nhds ▸ exp_ne_zero (w t)
  have he : (fun u => w u - w t) =ᶠ[𝓝 t] (fun u => Complex.log (γ u / γ t)) := by
    have d := Complex.continuous_im.continuousAt.comp (hw.sub_const (w t))
    have h : ∀ᶠ u in 𝓝 t, (w u - w t).im ∈ Ioo (-π) π :=
      d.eventually (Ioo_mem_nhds (by simp; positivity) (by simp; positivity))
    filter_upwards [h,eq] with u hu eu
    rw [← eu,← eq.eq_of_nhds,Function.comp_apply,Function.comp_apply,← exp_sub,log_exp hu.1 hu.2.le]
  have q := (hp.div_const (γ t)).clog_real (by rw [div_self hn]; exact one_mem_slitPlane)
  simp only [div_self hn,div_one] at q
  simpa only [sub_add_cancel] using (q.congr_of_eventuallyEq he).add_const (w t)

theorem certificate (γ : ℝ → ℂ) (p : Closed γ 0 1) (h : ∀ t ∈ J, γ t ≠ 0) :
    ∃ n : ℤ, (∫ t in (0:ℝ)..1, deriv γ t / γ t) = P * n ∧
      ∀ θ, Lift γ θ → θ 1 - θ 0 = n := by
  obtain ⟨n,hn⟩ := integer p (a := 0) (by rintro ⟨t,ht,e⟩; exact h t ht e)
  have val : (∫ t in (0:ℝ)..1, deriv γ t / γ t) = P * n := by
    rw [wind] at hn
    have he := congrArg (fun v => P * v) hn
    dsimp only [P] at he
    rw [mul_inv_cancel_left₀ two_pi_I_ne_zero] at he
    simpa only [along, sub_zero, div_eq_mul_inv, mul_comm, P] using he
  refine ⟨n,val,fun θ e => ?_⟩
  obtain ⟨c,eq⟩ := props p.cont h e
  obtain ⟨le,_,S,V,cS,_,sub,dV,_⟩ := regular p
  have hi : IntervalIntegrable (fun t => deriv γ t / γ t) volume 0 1 := by
    simpa only [div_eq_mul_inv,Pi.inv_apply,mul_comm] using integrable p (p.cont.inv₀ h)
  have r := integral_eq_of_hasDerivAt_off_countable_of_le (logLift γ θ)
    (fun t => deriv γ t / γ t) le cS c (fun t ht => by
      have m : J ∈ 𝓝 t := Icc_mem_nhds ht.1.1 ht.1.2
      exact diff (c.continuousAt m) (dV t (sub ht)) (eventuallyEq_of_mem m fun u hu => eq u hu)) hi
  rw [val, logLift, logLift, p.ends, add_sub_add_left_eq_sub, ← sub_mul, mul_comm P] at r
  exact ofReal_injective (by push_cast; exact (mul_right_cancel₀ two_pi_I_ne_zero r).symm)
end

end Arche.Lessons.Astra.ClaimsDevAnaComplexWindingNeverAHalf1.Wire
