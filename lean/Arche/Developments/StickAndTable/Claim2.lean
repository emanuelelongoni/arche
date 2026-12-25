import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

namespace Arche.Developments.StickAndTable.Claim2

/-!
Certificate for the claim `m2` of `dev.lin.nearest.shadow.stick-and-table`, stated in the section
"Which operators are shadows?".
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

/-- The claim `m2`. -/
theorem certificate {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] :
    -- the two equations make `P v` the only nearest point of the image
    (∀ P : V →ₗ[𝕜] V, (∀ v, P (P v) = P v) → (∀ v w, inner 𝕜 (P v) w = inner 𝕜 v (P w)) →
      ∀ v q, IsNearest (LinearMap.range P) v q ↔ q = P v) ∧
    -- the slanted projection has the first equation, but does not give the nearest point
    (∃ P : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      (∀ x y : ℝ, P !₂[x, y] = !₂[x + y, 0]) ∧ (∀ v, P (P v) = P v) ∧
      ¬ IsNearest (LinearMap.range P) !₂[0, 1] (P !₂[0, 1])) := by
  constructor
  · intro P hP hs v
    refine isNearest_iff ⟨v, rfl⟩ ?_
    rintro _ ⟨w, rfl⟩
    rw [← hs, map_sub, hP, sub_self, inner_zero_left]
  · let P : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun v => !₂[v 0 + v 1, 0]
        map_add' := fun v w => by
          ext i
          fin_cases i
          · simp
            ring
          · simp
        map_smul' := fun c v => by
          ext i
          fin_cases i
          · simp
            ring
          · simp }
    have hP : ∀ x y : ℝ, P !₂[x, y] = !₂[x + y, 0] := fun x y => by simp [P]
    refine ⟨P, hP, fun v => by simp [P], fun h => ?_⟩
    have h1 := h.2 0 (Submodule.zero_mem _)
    rw [hP, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at h1
    have h2 := (Real.sqrt_le_sqrt_iff (Finset.sum_nonneg fun _ _ => sq_nonneg _)).1 h1
    norm_num [Fin.sum_univ_two] at h2

end Arche.Developments.StickAndTable.Claim2
