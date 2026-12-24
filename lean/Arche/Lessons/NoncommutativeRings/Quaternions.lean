import Mathlib
import Arche.Lessons.NoncommutativeRings.CentralTensor
namespace Arche.Lessons.NoncommutativeRings.Quaternions

open TensorProduct
noncomputable section

local notation "H" => Quaternion ℝ
def bar : H →ₐ[ℝ] Hᵐᵒᵖ where
  __ := (starRingEquiv : H ≃+* Hᵐᵒᵖ).toRingHom
  commutes' r := by
    change MulOpposite.op (star (algebraMap ℝ H r)) = MulOpposite.op (algebraMap ℝ H r)
    simp

def action : H ⊗[ℝ] H →ₐ[ℝ] Module.End ℝ H :=
  (AlgHom.mulLeftRight ℝ H).comp (Algebra.TensorProduct.map (AlgHom.id ℝ H) bar)

lemma formula (a b x : H) : action (a ⊗ₜ[ℝ] b) x = a*x*star b := by
  simp only [action,AlgHom.comp_apply,Algebra.TensorProduct.map_tmul,AlgHom.mulLeftRight_apply]
  rfl

lemma realCenter : Algebra.IsCentral ℝ H where
  out := by
    intro q h
    rw [Subalgebra.mem_center_iff] at h
    have hi := h ⟨0,1,0,0⟩
    have hj := h ⟨0,0,1,0⟩
    have h1 := congrArg (fun z : H => z.imJ) hi
    have h2 := congrArg (fun z : H => z.imK) hi
    have h3 := congrArg (fun z : H => z.imK) hj
    simp at h1 h2 h3
    refine Algebra.mem_bot.mpr ⟨q.re,?_⟩
    change (↑q.re : H) = q
    ext <;> simp <;> linarith

/-- x.ring.noncomm.quaternions.solution -/
theorem matrices : ∃ e : H ⊗[ℝ] H ≃ₐ[ℝ] Module.End ℝ H,
    (∀ a b x : H, e (a ⊗ₜ[ℝ] b) x = a*x*star b) ∧
    Nonempty (H ⊗[ℝ] H ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ) := by
  let := realCenter
  let : IsSimpleRing (H ⊗[ℝ] H) := CentralTensor.simple
  have hi := action.toRingHom.injective
  have hd : Module.finrank ℝ (H ⊗[ℝ] H) = Module.finrank ℝ (Module.End ℝ H) := by
    rw [Module.finrank_tensorProduct]
    exact (Module.finrank_linearMap ℝ ℝ H H).symm
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := action.toLinearMap)).mp hi
  let e := AlgEquiv.ofBijective action ⟨hi,hs⟩
  let v : Module.Basis (Fin 4) ℝ H := QuaternionAlgebra.basisOneIJK (-1) 0 (-1)
  exact ⟨e,formula,⟨e.trans (LinearMap.toMatrixAlgEquiv v)⟩⟩
end
end Arche.Lessons.NoncommutativeRings.Quaternions
