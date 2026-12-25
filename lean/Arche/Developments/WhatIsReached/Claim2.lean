import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Pi

set_option autoImplicit false

namespace Arche.Developments.WhatIsReached.Claim2

/-!
Certificate for the claim `m2` of `dev.lin.spaces.span.what-is-reached`: a linear map as a witness
that a vector is out of reach.
-/

/-- The sum of the three entries, a linear map with values in the field with two elements. -/
def total : (Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  ∑ i, LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 3 => ZMod 2) i

/-- The value of `total` at `(x, y, z)` is `x + y + z`. -/
theorem total_apply (x y z : ZMod 2) : total ![x, y, z] = x + y + z := by
  simp [total, Fin.sum_univ_three]

/-- The claim `m2`. -/
theorem certificate :
    -- a linear map that is zero on `S` and not on `v` shows that `v` is not in the span
    (∀ (K V W : Type*) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
      (S : Set V) (v : V) (T : V →ₗ[K] W),
      (∀ s ∈ S, T s = 0) → T v ≠ 0 → v ∉ Submodule.span K S) ∧
    -- and every vector outside the span has such a witness, with values in the field
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (S : Set V) (v : V),
      v ∉ Submodule.span K S → ∃ T : V →ₗ[K] K, (∀ s ∈ S, T s = 0) ∧ T v ≠ 0) ∧
    -- the witness for the three lamps
    (∀ x y z : ZMod 2, total ![x, y, z] = x + y + z) ∧
    total ![1, 1, 0] = 0 ∧ total ![0, 1, 1] = 0 ∧ total ![1, 0, 1] = 0 ∧
    total ![1, 0, 0] = 1 := by
  refine ⟨?_, ?_, total_apply, ?_, ?_, ?_, ?_⟩
  · intro K V W _ _ _ _ _ S v T hS hv h
    have hle : Submodule.span K S ≤ LinearMap.ker T :=
      Submodule.span_le.2 fun s hs => LinearMap.mem_ker.2 (hS s hs)
    exact hv (LinearMap.mem_ker.1 (hle h))
  · intro K V _ _ _ S v hv
    obtain ⟨T, hT, hle⟩ := Submodule.exists_le_ker_of_notMem hv
    exact ⟨T, fun s hs => LinearMap.mem_ker.1 (hle (Submodule.subset_span hs)), hT⟩
  all_goals
    rw [total_apply]
    decide

end Arche.Developments.WhatIsReached.Claim2
