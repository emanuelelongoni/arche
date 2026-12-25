import Mathlib.Algebra.Module.Basic

set_option autoImplicit false

namespace Arche.Developments.CubeAndTetrahedron.Claim4

/-!
Certificate for the claim `m4` of `dev.lin.tensors.rings.cube-and-tetrahedron`,
stated in the section
"From the right of one to the left of the other", the first question.
-/



/-- The claim `m4`. The ring `R` need not be commutative, and both modules are left modules. The
sum rule in the first argument is part of the claim, but the proof does not need it. -/
theorem certificate {R M N G : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup G] (f : M → N → G)
    (_add_left : ∀ m m' n, f (m + m') n = f m n + f m' n)
    (add_right : ∀ m n n', f m (n + n') = f m n + f m n')
    (cross : ∀ (r : R) m n, f (r • m) n = f m (r • n)) :
    ∀ (r s : R) (m : M) (n : N), f m ((r * s - s * r) • n) = 0 := by
  intro r s m n
  have h : f m ((r * s) • n) = f m ((s * r) • n) := by
    rw [← cross, mul_smul, cross, cross, ← mul_smul]
  have h1 := add_right m ((r * s - s * r) • n) ((s * r) • n)
  rw [← add_smul, sub_add_cancel, h] at h1
  exact right_eq_add.1 h1

end Arche.Developments.CubeAndTetrahedron.Claim4
