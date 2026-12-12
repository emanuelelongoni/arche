import Mathlib

namespace Arche.Lessons.Cosets.Statements.IntersectionOfCosets

open scoped Pointwise

variable {G : Type*} [Group G]

/-- Source: grp.cosets.intersection-of-cosets. All three claims on common
representatives, simultaneous coset equality and intersections of distinct translates. -/
theorem intersectionOfCosets (H K : Subgroup G) (a b : G) :
    a • (↑(H ⊓ K) : Set G) = (a • (H : Set G)) ∩ (a • (K : Set G)) ∧
    (∀ x y : G, ((x : G ⧸ (H ⊓ K)) = (y : G ⧸ (H ⊓ K))) ↔
      (x : G ⧸ H) = (y : G ⧸ H) ∧ (x : G ⧸ K) = (y : G ⧸ K)) ∧
    (let common := (a • (H : Set G)) ∩ (b • (K : Set G))
     (common = ∅ ∨ ∃ c : G, common = c • (↑(H ⊓ K) : Set G)) ∧
       (common.Nonempty ↔ a⁻¹ * b ∈ (H : Set G) * (K : Set G))) := by
  have translate (c : G) :
      c • (↑(H ⊓ K) : Set G) = (c • (H : Set G)) ∩ (c • (K : Set G)) :=
    Set.smul_set_inter
  refine ⟨translate a, fun x y => ?_, ?_, ?_⟩
  · simp only [QuotientGroup.eq, Subgroup.mem_inf]
  · classical
    by_cases h : ((a • (H : Set G)) ∩ (b • (K : Set G))).Nonempty
    · obtain ⟨c, hc⟩ := h
      have ha := (leftCoset_eq_iff H).mpr ((mem_leftCoset_iff a).mp hc.1)
      have hb := (leftCoset_eq_iff K).mpr ((mem_leftCoset_iff b).mp hc.2)
      exact Or.inr ⟨c, by rw [ha, hb, translate]⟩
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp h)
  · constructor
    · rintro ⟨x, hx⟩
      have hh := (mem_leftCoset_iff a).mp hx.1
      have hk := (mem_leftCoset_iff b).mp hx.2
      exact Set.mem_mul.mpr ⟨a⁻¹ * x, hh, (b⁻¹ * x)⁻¹, K.inv_mem hk, by group⟩
    · intro hx
      obtain ⟨h, hh, k, hk, eq⟩ := Set.mem_mul.mp hx
      have e : a * h = b * k⁻¹ := by
        calc
          a * h = (a * (h * k)) * k⁻¹ := by simp [mul_assoc]
          _ = b * k⁻¹ := by rw [eq, mul_inv_cancel_left]
      exact ⟨a * h, mem_leftCoset a hh, e.symm ▸ mem_leftCoset b (K.inv_mem hk)⟩

end Arche.Lessons.Cosets.Statements.IntersectionOfCosets
