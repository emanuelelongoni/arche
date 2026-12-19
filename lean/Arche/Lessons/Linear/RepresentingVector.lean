import Mathlib

/-! lin.rail.represent.proof uses a first-slot linear bracket. Mathlib is linear in
the second slot, so the atom's ⟨x, y⟩ is `inner K y x`. -/

set_option autoImplicit false

namespace Arche.Lessons.Linear.RepresentingVector

variable {K E : Type*} [RCLike K] [NormedAddCommGroup E] [InnerProductSpace K E]

/-- lin.rail.represent — each vector defines a linear functional, and any
representing vector for a given functional is unique. -/
theorem representing_vector_unique :
    (∀ w : E, IsLinearMap K (fun v : E => inner K w v)) ∧
    ∀ (f : E →ₗ[K] K) (w w' : E),
      (∀ v, f v = inner K w v) → (∀ v, f v = inner K w' v) → w = w' := by
  -- slot: “For fixed w the map v ↦ ⟨v, w⟩ is linear, while a scalar in the second
  -- slot comes out conjugated.”
  have slot (w : E) : IsLinearMap K (fun v : E => inner K w v) ∧
      ∀ (a : K) (x : E), inner K (a • x) w = starRingEnd K a * inner K x w := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact fun x y => inner_add_right w x y
    · exact fun a x => inner_smul_right w x a
    · exact fun a x => inner_smul_left x w a
  refine ⟨fun w => (slot w).1, ?_⟩
  intro f w w' hw hw'
  -- subtract: “If w and w′ represent the same functional, then ⟨v, w − w′⟩ = 0 for every v.”
  have subtract (v : E) : inner K (w - w') v = 0 := by
    calc
      inner K (w - w') v = starRingEnd K (inner K v (w - w')) :=
        (inner_conj_symm _ _).symm
      _ = starRingEnd K (inner K v w) - starRingEnd K (inner K v w') := by
        rw [inner_sub_right, map_sub]
      _ = inner K w v - inner K w' v := by rw [inner_conj_symm, inner_conj_symm]
      _ = f v - f v := by rw [← hw v, ← hw' v]
      _ = 0 := sub_self _
  -- test: “Taking v = w − w′ gives ⟨w − w′, w − w′⟩ = 0.”
  have test : inner K (w - w') (w - w') = 0 := subtract (w - w')
  -- conclude: “Positive definiteness gives w − w′ = 0, so w = w′.”
  have conclude : w - w' = 0 := inner_self_eq_zero.mp test
  exact sub_eq_zero.mp conclude

end Arche.Lessons.Linear.RepresentingVector
