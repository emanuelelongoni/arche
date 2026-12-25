import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.TwoTurns.Claim3

open Matrix Module
open scoped RealInnerProductSpace

/-!
Certificate for the claim `m3` of `dev.lin.spectral.orthogonal.two-turns`: turns and orthogonal maps
are made of reflections. `K.reflection` is Mathlib's reflection in the subspace `K`: it keeps the
vectors of `K` and sends each vector perpendicular to `K` to its negative.
-/

/-- The unit vector of the plane at the angle `a` with the first axis. -/
noncomputable def dir (a : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos a, Real.sin a]

/-- The matrix of the turn of the plane by the angle `t`. -/
noncomputable def turn (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos t, -Real.sin t; Real.sin t, Real.cos t]

/-- The vector `dir a` has the length 1. -/
theorem norm_dir (a : ℝ) : ‖dir a‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [dir, Fin.sum_univ_two]

/-- The reflection in the line at the angle `a`, in coordinates. -/
theorem reflection_dir (a : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    (ℝ ∙ dir a).reflection v =
      !₂[Real.cos (2 * a) * v 0 + Real.sin (2 * a) * v 1,
        Real.sin (2 * a) * v 0 - Real.cos (2 * a) * v 1] := by
  have h := Real.sin_sq_add_cos_sq a
  rw [Submodule.reflection_singleton_apply, norm_dir, Real.cos_two_mul, Real.sin_two_mul]
  ext i
  fin_cases i
  · simp [dir, PiLp.inner_apply, Fin.sum_univ_two]
    ring
  · simp [dir, PiLp.inner_apply, Fin.sum_univ_two]
    linear_combination (2 * v 1) * h

/-- The claim `m3`. -/
theorem certificate :
    -- the reflection in the line at the angle `a`, and then the one in the line at the angle `b`
    (∀ (a b : ℝ) (v : EuclideanSpace ℝ (Fin 2)),
      (ℝ ∙ dir b).reflection ((ℝ ∙ dir a).reflection v) =
        WithLp.toLp 2 (turn (2 * (b - a)) *ᵥ v.ofLp)) ∧
    -- an orthogonal operator is a product of at most `n` reflections in subspaces of dimension
    -- `n - 1`
    (∀ (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      (T : V →ₗ[ℝ] V), (∀ v w : V, ⟪T v, T w⟫ = ⟪v, w⟫) →
      ∃ l : List (Submodule ℝ V), l.length ≤ finrank ℝ V ∧
        (∀ K ∈ l, finrank ℝ K + 1 = finrank ℝ V) ∧
        ∀ v, T v = (l.map fun K => K.reflection).prod v) := by
  refine ⟨?_, ?_⟩
  · intro a b v
    rw [reflection_dir, reflection_dir, mul_sub]
    ext i
    fin_cases i
    · simp [turn, mulVec, dotProduct, Fin.sum_univ_two, Real.cos_sub, Real.sin_sub]
      ring
    · simp [turn, mulVec, dotProduct, Fin.sum_univ_two, Real.cos_sub, Real.sin_sub]
      ring
  · classical
    intro V _ _ _ T hT
    let φ : V ≃ₗᵢ[ℝ] V := LinearIsometry.toLinearIsometryEquiv (T.isometryOfInner hT) rfl
    have hφ : ∀ v, φ v = T v := fun v => rfl
    obtain ⟨l, hl, hprod⟩ := φ.reflections_generate_dim
    -- a vector 0 in the list only contributes the identity, so it can be left out
    have key : ∀ l : List V, ((l.filter fun v => decide (v ≠ 0)).map
        fun v => (ℝ ∙ v)ᗮ.reflection).prod = (l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod := by
      intro l
      induction l with
      | nil => rfl
      | cons v l ih =>
        by_cases hv : v = 0
        · subst hv
          have h1 : (ℝ ∙ (0 : V))ᗮ.reflection = 1 := by
            ext x
            exact Submodule.reflection_mem_subspace_eq_self (by simp)
          rw [List.filter_cons_of_neg (by simp), ih, List.map_cons, List.prod_cons, h1, one_mul]
        · rw [List.filter_cons_of_pos (by simpa using hv), List.map_cons, List.prod_cons, ih,
            List.map_cons, List.prod_cons]
    refine ⟨(l.filter fun v => decide (v ≠ 0)).map fun v => (ℝ ∙ v)ᗮ, ?_, ?_, ?_⟩
    · rw [List.length_map]
      exact (List.length_filter_le _ _).trans hl
    · intro K hK
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hK
      have hv0 : v ≠ 0 := by simpa using (List.mem_filter.1 hv).2
      rw [← (ℝ ∙ v).finrank_add_finrank_orthogonal, finrank_span_singleton hv0, add_comm]
    · intro v
      rw [List.map_map, ← hφ v]
      have := (key l).trans hprod.symm
      exact (congrArg (fun ψ : V ≃ₗᵢ[ℝ] V => ψ v) this).symm

end Arche.Developments.TwoTurns.Claim3
