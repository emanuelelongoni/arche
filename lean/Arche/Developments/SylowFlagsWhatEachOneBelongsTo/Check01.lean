import Arche.Developments.SylowFlagsWhatEachOneBelongsTo.Claim02

namespace Arche.Developments.SylowFlagsWhatEachOneBelongsTo.Check01

open Matrix Module Claim02

/-- The line of a vector. -/
abbrev line (v : V 3) : Submodule (ZMod 3) (V 3) := Submodule.span (ZMod 3) {v}

/-- A slide along the line of `v` fixes `v`. -/
lemma not_slide (g : GL (Fin 2) (ZMod 3)) (v : V 3) (h : g.1 *ᵥ v ≠ v) : g ∉ slides (line v) :=
  fun hg => h (hg.1 v (Submodule.mem_span_singleton_self v))

/-- The matrix `g = (2 1; 2 0)` over the field with three elements is invertible of order `3`. It
slides along the line of `(1, 2)`: it fixes the points of this line and moves every point in its
direction. It does not slide along the line of `(1, 0)`, of `(0, 1)` or of `(1, 1)`. -/
theorem certificate :
    ∃ g : GL (Fin 2) (ZMod 3), g.1 = !![2, 1; 2, 0] ∧ orderOf g = 3 ∧
      g ∉ slides (line ![1, 0]) ∧ g ∉ slides (line ![0, 1]) ∧ g ∉ slides (line ![1, 1]) ∧
      g ∈ slides (line ![1, 2]) := by
  let g : GL (Fin 2) (ZMod 3) := ⟨!![2, 1; 2, 0], !![0, 2; 1, 2], by decide, by decide⟩
  refine ⟨g, rfl, orderOf_eq_prime (Units.ext (by decide)) (fun h => ?_), not_slide g _ (by decide),
    not_slide g _ (by decide), not_slide g _ (by decide), fun v hv => ?_, fun w => ?_⟩
  · exact absurd (congrArg Units.val h) (by decide)
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
    clear hv; revert a; decide
  · rw [Submodule.mem_span_singleton]
    revert w; decide

end Arche.Developments.SylowFlagsWhatEachOneBelongsTo.Check01
