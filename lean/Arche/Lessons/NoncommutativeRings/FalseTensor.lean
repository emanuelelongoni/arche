import Mathlib
namespace Arche.Lessons.NoncommutativeRings.FalseTensor
open TensorProduct Complex
noncomputable section
local notation "T" => ℂ ⊗[ℝ] ℂ

def pairMap : T →ₐ[ℝ] ℂ × ℂ :=
  let f := AlgHom.id ℝ ℂ
  (Algebra.TensorProduct.lift f f (fun _ _ => Commute.all _ _)).prod
    (Algebra.TensorProduct.lift f conjAe.toAlgHom (fun _ _ => Commute.all _ _))

lemma pairMap_pure (a b : ℂ) : pairMap (a ⊗ₜ[ℝ] b) = (a*b,a*star b) := by
  rfl

lemma split : Nonempty (T ≃ₐ[ℝ] ℂ × ℂ) := by
  have hs : Function.Surjective pairMap := by
    rintro ⟨x,y⟩
    refine ⟨(((x+y)/2) ⊗ₜ[ℝ] (1:ℂ)) + (((y-x)*I/2) ⊗ₜ[ℝ] I), ?_⟩
    rw [map_add, pairMap_pure, pairMap_pure]
    apply Prod.ext <;> simp [show star I = -I from conj_I]
    · linear_combination (y-x)/2 * I_sq
    · linear_combination (x-y)/2 * I_sq
  have hd : Module.finrank ℝ T = Module.finrank ℝ (ℂ × ℂ) := by
    rw [Module.finrank_tensorProduct, Module.finrank_prod, finrank_real_complex]
  exact ⟨AlgEquiv.ofBijective pairMap
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
      (f := pairMap.toLinearMap)).mpr hs, hs⟩⟩

/-- ring.noncomm.false-tensor.witness -/
theorem witness : IsSimpleRing ℂ ∧ ¬ IsSimpleRing T ∧ Nonempty (T ≃ₐ[ℝ] ℂ × ℂ) ∧
    Subalgebra.center ℝ ℂ = ⊤ ∧ ¬ Algebra.IsCentral ℝ ℂ := by
  let a : T := I ⊗ₜ[ℝ] (1:ℂ)
  let b : T := (1:ℂ) ⊗ₜ[ℝ] I
  have hz : (a-b)*(a+b) = 0 := by
    rw [mul_comm, ← sq_sub_sq, sq, sq]
    simp [a,b,Algebra.TensorProduct.tmul_mul_tmul, neg_tmul, tmul_neg]
  let e := basisOneI.tensorProduct basisOneI
  have ha : a = e (1,0) := by simp [e, a, Module.Basis.tensorProduct_apply, coe_basisOneI]
  have hb : b = e (0,1) := by simp [e, b, Module.Basis.tensorProduct_apply, coe_basisOneI]
  have hm : a-b ≠ 0 := by
    rw [ha,hb,sub_ne_zero]
    exact e.injective.ne (by decide)
  have hp : a+b ≠ 0 := by
    rw [ha,hb]
    intro h
    have := congrArg (fun z => e.repr z (1,0)) h
    simp at this
  have hc : Subalgebra.center ℝ ℂ = ⊤ :=
    top_unique fun z _ => Subalgebra.mem_center_iff.mpr fun w => mul_comm w z
  have hn : ¬ Algebra.IsCentral ℝ ℂ := by
    intro h
    obtain ⟨r,hr⟩ := Algebra.mem_bot.mp (h.out (show I ∈ Subalgebra.center ℝ ℂ by
      rw [hc]; trivial))
    change (r : ℂ) = I at hr
    have := congrArg Complex.im hr
    simp at this
  refine ⟨inferInstance, fun h => ?_, split,hc,hn⟩
  obtain ⟨c,hc⟩ := ((isSimpleRing_iff_isField T).mp h).mul_inv_cancel hp
  apply hm
  rw [← mul_one (a-b), ← hc, ← mul_assoc, hz, zero_mul]
end
end Arche.Lessons.NoncommutativeRings.FalseTensor
