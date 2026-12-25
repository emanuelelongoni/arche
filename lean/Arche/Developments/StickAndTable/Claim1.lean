import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

namespace Arche.Developments.StickAndTable.Claim1

/-!
Certificate for the claim `m1` of `dev.lin.nearest.shadow.stick-and-table`, stated in the opening.
-/

section Nearest

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- `p` is a point of the subspace `U` with the least distance from `v`. -/
def IsNearest (U : Submodule 𝕜 V) (v p : V) : Prop :=
  p ∈ U ∧ ∀ u ∈ U, ‖v - p‖ ≤ ‖v - u‖

/-- If `v - p` is perpendicular to `U` and `p` lies in `U`, then `p` is the only point of `U`
nearest to `v`. -/
theorem isNearest_iff {U : Submodule 𝕜 V} {v p : V} (hp : p ∈ U)
    (h : ∀ u ∈ U, inner 𝕜 (v - p) u = 0) (q : V) : IsNearest U v q ↔ q = p := by
  have key : ∀ u ∈ U, ‖v - u‖ ^ 2 = ‖v - p‖ ^ 2 + ‖p - u‖ ^ 2 := by
    intro u hu
    have h1 := norm_add_sq (𝕜 := 𝕜) (v - p) (p - u)
    rw [h _ (U.sub_mem hp hu), sub_add_sub_cancel] at h1
    simpa using h1
  constructor
  · rintro ⟨hq, hmin⟩
    have h1 := key q hq
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hmin p hp) 2
    have h3 : ‖p - q‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact (sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3))).symm
  · rintro rfl
    refine ⟨hp, fun u hu => ?_⟩
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [key u hu]
    exact le_add_of_nonneg_right (sq_nonneg _)

end Nearest

/-- The table: the subspace of real space spanned by `(1, 2, 2)` and `(2, 1, -2)`. -/
noncomputable def table : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
  Submodule.span ℝ {!₂[1, 2, 2], !₂[2, 1, -2]}

/-- The claim `m1`. -/
theorem certificate :
    -- the two vectors span a plane
    Module.finrank ℝ table = 2 ∧
    -- a point of the plane is nearest to (5, 1, 1) exactly if it is (3, 3, 0)
    ∀ q, IsNearest table !₂[5, 1, 1] q ↔ q = !₂[3, 3, 0] := by
  constructor
  · have hli : LinearIndependent ℝ
        ![(!₂[1, 2, 2] : EuclideanSpace ℝ (Fin 3)), !₂[2, 1, -2]] := by
      rw [LinearIndependent.pair_iff]
      intro s t h
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
      have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
      simp at h0 h1
      constructor <;> linarith
    have h := finrank_span_eq_card hli
    rwa [Matrix.range_cons_cons_empty, Fintype.card_fin] at h
  · refine isNearest_iff ?_ ?_
    · refine Submodule.mem_span_pair.2 ⟨1, 1, ?_⟩
      ext i
      fin_cases i <;> norm_num
    · intro u hu
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hu
      simp [PiLp.inner_apply, Fin.sum_univ_three]
      ring

end Arche.Developments.StickAndTable.Claim1
