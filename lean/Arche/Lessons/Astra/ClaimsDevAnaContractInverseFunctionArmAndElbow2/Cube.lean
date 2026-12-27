import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaContractInverseFunctionArmAndElbow2.Cube
abbrev E := ℝ × ℝ
def f (z : E) : E := (z.1^3,z.2)

lemma bij : Function.Bijective f := by
  constructor
  · intro a b e
    exact Prod.ext ((show Odd 3 by decide).pow_injective (congrArg Prod.fst e)) (Prod.ext_iff.mp e).2
  · rintro ⟨u,v⟩
    let s := |u|+1
    have h : |u| ≤ s^3 := by
      unfold s
      nlinarith [pow_nonneg (abs_nonneg u) 3,sq_nonneg |u|,abs_nonneg u]
    obtain ⟨x,_,hx⟩ := intermediate_value_Icc (show -s ≤ s by unfold s; linarith [abs_nonneg u])
      (show ContinuousOn (fun t : ℝ => t^3) _ by fun_prop)
      (show u ∈ Set.Icc ((-s)^3) (s^3) by
        constructor <;> linarith [le_abs_self u,neg_le_abs u])
    exact ⟨(x,v),Prod.ext hx rfl⟩

theorem certificate :
    ContDiff ℝ 1 f ∧ Function.Bijective f ∧
    fderiv ℝ f 0 (1,0) = 0 ∧ ¬ (fderiv ℝ f 0).IsInvertible ∧
    ∃ g : E → E, Function.LeftInverse g f ∧ Function.RightInverse g f ∧
      (∀ s t : ℝ, (g (s,t)).1^3 = s ∧ (g (s,t)).2 = t) ∧ ¬ DifferentiableAt ℝ g 0 := by
  have a := hasFDerivAt_fst (𝕜 := ℝ) (p := (0:E))
  have b := hasFDerivAt_snd (𝕜 := ℝ) (p := (0:E))
  have d : DifferentiableAt ℝ f 0 := ((a.pow 3).prodMk b).differentiableAt
  have zero : fderiv ℝ f 0 (1,0) = 0 := by
    unfold f
    rw [((a.pow 3).prodMk b).fderiv]
    simp
  let e := Equiv.ofBijective f bij
  refine ⟨by unfold f; fun_prop,bij,zero,?_,e.symm,e.symm_apply_apply,e.apply_symm_apply,?_,?_⟩
  · intro h
    have := h.bijective.1 (zero.trans (map_zero _).symm)
    simp at this
  · intro s t
    exact Prod.ext_iff.mp (e.apply_symm_apply (s,t))
  · intro h
    have z : f 0 = 0 := by simp [f]
    have k := (show DifferentiableAt ℝ e.symm (f 0) by rw [z]; exact h).hasFDerivAt.comp 0 d.hasFDerivAt
    have r : e.symm ∘ f = id := funext e.symm_apply_apply
    rw [r] at k
    have bad := congrArg (fun L : E →L[ℝ] E => L (1,0)) (k.unique (hasFDerivAt_id (𝕜 := ℝ) (0:E)))
    simp [zero,Prod.ext_iff] at bad
end Arche.Lessons.Astra.ClaimsDevAnaContractInverseFunctionArmAndElbow2.Cube
