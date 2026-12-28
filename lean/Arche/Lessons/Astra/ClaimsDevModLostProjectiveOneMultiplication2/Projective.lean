import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevModLostProjectiveOneMultiplication2.Projective
open MeasureTheory Set Real Filter Topology
noncomputable section

open Module

def reduce (n : ℕ) : ℤ →ₗ[ℤ] ZMod n := (Int.castRingHom (ZMod n)).toAddMonoidHom.toIntLinearMap

lemma obstruct {P : Type} [AddCommGroup P] (n : ℕ) [NeZero n]
    (u : P →ₗ[ℤ] ZMod n) (x : P) (hx : (n:ℤ) • x = 0) (hu : u x ≠ 0) :
    ¬ Projective ℤ P := by
  intro h
  obtain ⟨v,hv⟩ := projective_lifting_property (reduce n) u ZMod.intCast_surjective
  have e := congrArg v hx
  rw [map_smul,map_zero,zsmul_eq_mul,mul_eq_zero] at e
  have hn : (n:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hz := e.resolve_left hn
  apply hu
  rw [← hv,LinearMap.comp_apply,hz,map_zero]

theorem certificate :
    Projective ℤ (ℤ × ℤ) ∧ ¬ Projective ℤ (ZMod 6) ∧
    Projective ℤ (Submodule.span ℤ ({2} : Set ℤ)) ∧ ¬ Projective ℤ (ℤ × ZMod 2) := by
  refine ⟨inferInstance,obstruct 6 LinearMap.id 1 (by decide) (by decide),?_,?_⟩
  · infer_instance
  · exact obstruct 2 (LinearMap.snd ℤ ℤ (ZMod 2)) (0,1) (by decide) (by decide)

end
end Arche.Lessons.Astra.ClaimsDevModLostProjectiveOneMultiplication2.Projective
