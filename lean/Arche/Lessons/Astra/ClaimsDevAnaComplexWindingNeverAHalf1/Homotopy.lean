import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaComplexWindingNeverAHalf1.Homotopy

open Set Complex
open scoped Real
noncomputable section
abbrev J := Icc (0:ℝ) 1
abbrev P : ℂ := 2 * π * I
def Turns (γ : ℝ → ℂ) (n : ℤ) : Prop :=
  ContinuousOn γ J ∧ γ 1 = γ 0 ∧ (∀ t ∈ J, γ t ≠ 0) ∧
  ∃ θ : ℝ → ℝ, ContinuousOn θ J ∧ (∀ t ∈ J, γ t = ‖γ t‖ * exp (θ t * P)) ∧ θ 1 - θ 0 = n

lemma logs {γ n} (h : Turns γ n) :
    ∃ w : ℝ → ℂ, ContinuousOn w J ∧ (∀ t ∈ J, exp (w t) = γ t) ∧ w 1 - w 0 = n * P := by
  obtain ⟨c,e,a,θ,b,d,g⟩ := h
  refine ⟨fun t => (Real.log ‖γ t‖ : ℂ) + θ t * P, ?_, ?_, ?_⟩
  · exact (continuous_ofReal.comp_continuousOn (c.norm.log (fun x hx => norm_ne_zero_iff.mpr
      (a x hx)))).add ((continuous_ofReal.comp_continuousOn b).mul continuousOn_const)
  · intro t ht
    rw [exp_add, ← ofReal_exp, Real.exp_log (norm_pos_iff.mpr (a t ht))]
    exact (d t ht).symm
  · dsimp only; rw [e, add_sub_add_left_eq_sub, ← sub_mul, ← ofReal_sub, g, ofReal_intCast]

theorem certificate (γ δ : ℝ → ℂ) (n : ℤ) (a : Turns γ n) (b : Turns δ n) :
    ∃ H : ℝ × ℝ → ℂ, ContinuousOn H (J ×ˢ J) ∧
      (∀ t ∈ J, H (0,t) = γ t ∧ H (1,t) = δ t) ∧
      (∀ s ∈ J, H (s,1) = H (s,0)) ∧ ∀ s ∈ J, ∀ t ∈ J, H (s,t) ≠ 0 := by
  obtain ⟨u,cu,eu,du⟩ := logs a
  obtain ⟨v,cv,ev,dv⟩ := logs b
  refine ⟨fun p => exp ((1-(p.1:ℂ)) * u p.2 + p.1 * v p.2), ?_, ?_, ?_, fun _ _ _ _ => exp_ne_zero _⟩
  · have s : ContinuousOn (fun p : ℝ × ℝ => (p.1:ℂ)) (J ×ˢ J) := by fun_prop
    exact (((continuousOn_const.sub s).mul (cu.comp continuous_snd.continuousOn fun _ hx => hx.2)).add
      (s.mul (cv.comp continuous_snd.continuousOn fun _ hx => hx.2))).cexp
  · intro t ht
    simp [eu t ht,ev t ht]
  · intro s _
    apply exp_eq_exp_iff_exists_int.mpr
    refine ⟨n, ?_⟩
    unfold P at *
    linear_combination (1-(s:ℂ))*du + (s:ℂ)*dv
end

end Arche.Lessons.Astra.ClaimsDevAnaComplexWindingNeverAHalf1.Homotopy
