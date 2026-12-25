import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

set_option autoImplicit false

namespace Arche.Developments.SixteenMatrices.Claim2

/-!
Certificate for the claim `m2` of `dev.lin.rank.normal.sixteen-matrices`: the pause in the section
"Choose both bases". The basis is numbered from 0, so `b i` with `i < r` are the first `r` vectors
and `b i` with `r ≤ i` are the others.
-/

/-- The claim `m2`: if the basis vectors from the place `r` on are a basis of the kernel (they are
independent and span it), the images of the first `r` are independent and span the image. -/
theorem certificate {K V Y : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup Y] [Module K Y] (T : V →ₗ[K] Y) {n r : ℕ} (b : Module.Basis (Fin n) K V)
    (c : Module.Basis {i : Fin n // r ≤ i.val} K (LinearMap.ker T)) (hc : ∀ i, (c i : V) = b i) :
    LinearIndependent K (fun i : {i : Fin n // i.val < r} => T (b i)) ∧
      Submodule.span K (Set.range fun i : {i : Fin n // i.val < r} => T (b i)) =
        LinearMap.range T := by
  have hker : LinearMap.ker T = Submodule.span K (b '' {i | r ≤ i.val}) := by
    have h := congrArg (Submodule.map (LinearMap.ker T).subtype) c.span_eq
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at h
    rw [← h]
    congr 1
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, i.2, (hc i).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, hc ⟨i, hi⟩⟩
  constructor
  · have hli : LinearIndependent K (fun i : {i : Fin n // i.val < r} => b i) :=
      b.linearIndependent.comp _ Subtype.val_injective
    refine hli.map (f := T) ?_
    rw [hker]
    have hr : (Set.range fun i : {i : Fin n // i.val < r} => b i) = b '' {i | i.val < r} := by
      rw [Set.image_eq_range]; rfl
    rw [hr]
    refine b.linearIndependent.disjoint_span_image ?_
    rw [Set.disjoint_left]
    intro i (hi : i.val < r) (hi' : r ≤ i.val)
    omega
  · refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨_, rfl⟩
    · rw [LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      by_cases hi : i.val < r
      · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
      · have h0 : T (b i) = 0 := by
          have := (c ⟨i, not_lt.1 hi⟩).2
          rwa [hc, LinearMap.mem_ker] at this
        rw [h0]
        exact Submodule.zero_mem _

end Arche.Developments.SixteenMatrices.Claim2
