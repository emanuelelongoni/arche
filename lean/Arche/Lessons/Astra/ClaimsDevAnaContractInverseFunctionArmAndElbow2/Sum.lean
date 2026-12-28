import Mathlib

open Filter Topology

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaContractInverseFunctionArmAndElbow2.Sum

abbrev E := ℝ × ℝ
def f (p : E) : E := (p.1 + p.2, p.1 * p.2)

def D : E ≃L[ℝ] E :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (p.1 + p.2, 3 * p.1 + p.2)
      invFun := fun q => ((-q.1 + q.2)/2, (3*q.1 - q.2)/2)
      map_add' := by intros; ext <;> simp <;> ring
      map_smul' := by intros; ext <;> simp <;> ring
      left_inv := by intro p; ext <;> dsimp <;> ring
      right_inv := by intro p; ext <;> dsimp <;> ring }

def mat (L : E →L[ℝ] E) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(L (1,0)).1, (L (0,1)).1; (L (1,0)).2, (L (0,1)).2]

theorem certificate :
    f (1,3) = (4,3) ∧
    mat (fderiv ℝ f (1,3)) = !![1,1;3,1] ∧
    (mat (fderiv ℝ f (1,3))).det = -2 ∧
    ∃ g : E → E, g (4,3) = (1,3) ∧
      (∀ᶠ p in 𝓝 ((1,3) : E), g (f p) = p) ∧
      (∀ᶠ q in 𝓝 ((4,3) : E), f (g q) = q ∧ DifferentiableAt ℝ g q) ∧
      mat (fderiv ℝ g (4,3)) = !![-1/2,1/2;3/2,-1/2] ∧
      ∀ p : ℝ → ℝ, p 0 = 3 → HasDerivAt p 1 0 →
        HasDerivAt (fun t => g (4,p t)) (1/2,-1/2) 0 := by
  have h : f (1,3) = (4,3) := by norm_num [f]
  have d : HasFDerivAt f (D : E →L[ℝ] E) (1,3) := by
    have a := hasFDerivAt_fst (𝕜 := ℝ) (p := ((1,3) : E))
    have b := hasFDerivAt_snd (𝕜 := ℝ) (p := ((1,3) : E))
    convert (a.add b).prodMk (a.mul b) using 1
    · rfl
    ext <;> simp [D]
  have m : mat (fderiv ℝ f (1,3)) = !![1,1;3,1] := by
    rw [d.fderiv]
    norm_num [mat,D]
  have cd : ContDiffAt ℝ 1 f (1,3) := by unfold f; fun_prop
  have s := cd.hasStrictFDerivAt d (by simp)
  let g := s.localInverse f D (1,3)
  have gi : g (4,3) = (1,3) := h ▸ s.localInverse_apply_image
  have dg : HasFDerivAt g (D.symm : E →L[ℝ] E) (4,3) := h ▸ s.to_localInverse.hasFDerivAt
  refine ⟨h, m, by rw [m]; norm_num [Matrix.det_fin_two], g, gi, s.eventually_left_inverse, ?_, ?_, ?_⟩
  · rw [← h]
    filter_upwards [s.eventually_right_inverse,
      (cd.to_localInverse d (by simp)).eventually (by simp)] with q hq diff
    exact ⟨hq, diff.differentiableAt (by simp)⟩
  · rw [dg.fderiv]
    norm_num [mat,D]
  · intro p hp dp
    have path : HasDerivAt (fun t => ((4,p t) : E)) (0,1) 0 :=
      (hasDerivAt_const (0 : ℝ) (4 : ℝ)).prodMk dp
    convert dg.comp_hasDerivAt_of_eq 0 path (by simp [hp]) using 1
    · rfl
    norm_num [D]

end Arche.Lessons.Astra.ClaimsDevAnaContractInverseFunctionArmAndElbow2.Sum
