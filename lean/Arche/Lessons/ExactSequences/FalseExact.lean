import Mathlib

namespace Arche.Lessons.ExactSequences.FalseExact

open Function
open scoped TensorProduct

abbrev F := ZMod 2

def twice : ℤ →ₗ[ℤ] ℤ := (2 : ℤ) • LinearMap.id
def reduce : ℤ →ₗ[ℤ] F := (Int.castAddHom F).toIntLinearMap

/-- mod.exact.false-exact.witness. Tensor loses the injection and Hom loses the projection. -/
theorem failures :
    Injective twice ∧ Exact twice reduce ∧ Surjective reduce ∧
    ¬ Injective (twice.rTensor F) ∧
    ¬ Surjective (fun u : F →ₗ[ℤ] ℤ => reduce.comp u) := by
  have i : Injective twice := by
    intro x y h
    change (2 : ℤ) • x = (2 : ℤ) • y at h
    change 2*x = 2*y at h
    omega
  have e : Exact twice reduce := by
    intro x
    change (x : F) = 0 ↔ ∃ k : ℤ, (2 : ℤ) • k = x
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    change (2:ℤ) ∣ x ↔ ∃ k : ℤ, 2*k = x
    simp only [dvd_def, eq_comm]
  refine ⟨i,e,ZMod.intCast_surjective,?_,?_⟩
  · let l := TensorProduct.lid ℤ F
    have zeroMap (t : ℤ ⊗[ℤ] F) : twice.rTensor F t = 0 := by
      apply l.injective
      induction t using TensorProduct.inductionOn with
      | tmul a m => simp [l, twice, zsmul_eq_mul, mul_smul, show (2:F) = 0 by decide]
      | add x y hx hy => simp only [map_add, hx, hy, map_zero, add_zero]
    intro inj
    have h := inj ((zeroMap (l.symm 1)).trans (zeroMap 0).symm)
    have h' := congrArg l h
    simp at h'
  · have trivialHom (u : F →ₗ[ℤ] ℤ) : u = 0 := by
      apply LinearMap.ext
      intro x
      have h : x + x = 0 := by rw [← two_mul, show (2:F) = 0 by decide, zero_mul]
      have hh := congrArg u h
      rw [map_add,map_zero] at hh
      change u x = 0
      omega
    intro sur
    obtain ⟨u,hu⟩ := sur LinearMap.id
    rw [trivialHom u] at hu
    have h := DFunLike.congr_fun hu (1 : F)
    simp at h
end Arche.Lessons.ExactSequences.FalseExact
