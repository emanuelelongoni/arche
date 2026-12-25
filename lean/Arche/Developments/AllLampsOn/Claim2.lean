import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Dual.Lemmas

set_option autoImplicit false

namespace Arche.Developments.AllLampsOn.Claim2

/-!
Certificate for the claim `m2` of `dev.lin.dual.transpose.all-lamps-on`, stated in the section
"What the dual map loses".
-/

open Matrix

/-- `A x = b` has a solution exactly when `y b = 0` for every row `y` with `y A = 0`. -/
theorem solvable_iff {K m n : Type*} [Field K] [Fintype m] [Fintype n]
    (A : Matrix m n K) (b : m → K) :
    (∃ x, A *ᵥ x = b) ↔ ∀ y : m → K, y ᵥ* A = 0 → y ⬝ᵥ b = 0 := by
  classical
  constructor
  · rintro ⟨x, rfl⟩ y hy
    rw [dotProduct_mulVec, hy, zero_dotProduct]
  · intro h
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff
      (LinearMap.range A.mulVecLin) b).1 fun φ hφ => ?_
    obtain ⟨y, rfl⟩ := (dotProductEquiv K m).surjective φ
    refine h y (dotProduct_eq_zero_iff.1 fun x => ?_)
    rw [← dotProduct_mulVec]
    exact (Submodule.mem_dualAnnihilator _).1 hφ _ ⟨x, rfl⟩

/-- The claim `m2`: first for linear maps between spaces of any dimension, then for matrices. -/
theorem certificate {K : Type*} [Field K] :
    (∀ {V Y : Type*} [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]
      (T : V →ₗ[K] Y) (y : Y),
      (∃ v, T v = y) ↔ ∀ g : Module.Dual K Y, g ∘ₗ T = 0 → g y = 0) ∧
    (∀ {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n K) (b : m → K),
      (∃ x, A *ᵥ x = b) ↔ ∀ y : m → K, y ᵥ* A = 0 → y ⬝ᵥ b = 0) := by
  refine ⟨fun T y => ⟨?_, fun h => ?_⟩, fun A b => solvable_iff A b⟩
  · rintro ⟨v, rfl⟩ g hg
    exact LinearMap.congr_fun hg v
  · refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff
      (LinearMap.range T) y).1 fun g hg => h g (LinearMap.ext fun v => ?_)
    exact (Submodule.mem_dualAnnihilator _).1 hg _ ⟨v, rfl⟩

end Arche.Developments.AllLampsOn.Claim2
