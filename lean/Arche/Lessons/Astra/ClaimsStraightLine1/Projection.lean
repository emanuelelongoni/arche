import Mathlib

namespace Arche.Lessons.Astra.ClaimsStraightLine1.Projection
open scoped RealInnerProductSpace
noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n r : ℕ}

def residual (x : E n) (y : Fin r → E n) : E n :=
  x - (Submodule.span ℝ (Set.range y)).starProjection x

def admissible (x : E n) (y : Fin r → E n) (a : E n) : Prop :=
  ⟪a,x⟫ = 1 ∧ ∀ j, ⟪a,y j⟫ = 0

theorem certificate (x : E n) (y : Fin r → E n) :
    ((∃ a, admissible x y a) ↔ residual x y ≠ 0) ∧
    (residual x y ≠ 0 → IsLeast {d : ℝ | ∃ a, admissible x y a ∧ ‖a‖ = d}
      (1 / ‖residual x y‖)) := by
  let K := Submodule.span ℝ (Set.range y)
  let p := residual x y
  have hp : p ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have proj (a : E n) (ha : a ∈ Kᗮ) : ⟪a,p⟫ = ⟪a,x⟫ := by
    change ⟪a,x - K.starProjection x⟫ = _
    rw [inner_sub_right, (K.mem_orthogonal' a).mp ha _ (K.starProjection_apply_mem x), sub_zero]
  have dot (a : E n) (ha : admissible x y a) : ⟪a,p⟫ = 1 := by
    have sub : K ≤ LinearMap.ker (innerSL ℝ a).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact ha.2 j
    have mem : a ∈ Kᗮ := (K.mem_orthogonal' a).mpr fun _ h => sub h
    exact (proj a mem).trans ha.1
  have best (hne : p ≠ 0) : IsLeast {d : ℝ | ∃ a, admissible x y a ∧ ‖a‖ = d}
      (1 / ‖p‖) := by
    have hpos : 0 < ‖p‖ := norm_pos_iff.mpr hne
    refine ⟨⟨(1 / ‖p‖^2) • p, ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [real_inner_smul_left, ← proj p hp, real_inner_self_eq_norm_sq]
      field_simp
    · intro j
      have hy : y j ∈ K := Submodule.subset_span (Set.mem_range_self j)
      rw [real_inner_smul_left, (K.mem_orthogonal' p).mp hp _ hy, mul_zero]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      field_simp
    · rintro _ ⟨a,ha,rfl⟩
      exact (div_le_iff₀ hpos).mpr ((dot a ha).symm.le.trans (real_inner_le_norm a p))
  refine ⟨⟨?_, ?_⟩, best⟩
  · rintro ⟨a,ha⟩ (hz : p = 0)
    have h := dot a ha
    rw [hz, inner_zero_right] at h
    exact zero_ne_one h
  · intro hn
    obtain ⟨a,ha,_⟩ := (best hn).1
    exact ⟨a,ha⟩

end
end Arche.Lessons.Astra.ClaimsStraightLine1.Projection
