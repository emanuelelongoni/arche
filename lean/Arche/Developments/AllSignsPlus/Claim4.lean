import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two

set_option autoImplicit false

namespace Arche.Developments.AllSignsPlus.Claim4

/-!
Certificate for the claim `m4` of `dev.lin.det.permanent.all-signs-plus`, stated in the proof from
memory "With signs and without", part (c).
-/

/-- The ways to give out the tasks: the person `σ j` does the task `j`, and can do it. -/
def ways {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ => ∀ j, A (σ j) j = 1

/-- The claim `m4`. The proof is the second one of the text: the two persons who do the tasks
`k` and `l` exchange them, so the ways come in pairs. -/
theorem certificate :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), (∀ i j, A i j = 0 ∨ A i j = 1) →
      ∀ k l : Fin n, k ≠ l → (∀ i, A i k = A i l) → Even (ways A).card := by
  intro n A _ k l hkl h
  have hA : ∀ i j, A i (Equiv.swap k l j) = A i j := by
    intro i j
    by_cases h1 : j = k
    · rw [h1, Equiv.swap_apply_left, h]
    by_cases h2 : j = l
    · rw [h2, Equiv.swap_apply_right, h]
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have h0 : ∑ _σ ∈ ways A, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun σ _ => σ * Equiv.swap k l) (fun _ _ => by decide)
      (fun σ _ _ he => ?_) (fun σ hσ => ?_) (fun σ _ => ?_)
    · exact hkl (Equiv.swap_eq_one_iff.1 (mul_eq_left.1 he))
    · simp only [ways, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      intro j
      rw [Equiv.Perm.mul_apply, ← hA]
      exact hσ _
    · rw [mul_assoc, Equiv.swap_mul_self, mul_one]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h0
  exact (ZMod.natCast_eq_zero_iff_even).1 h0

end Arche.Developments.AllSignsPlus.Claim4
