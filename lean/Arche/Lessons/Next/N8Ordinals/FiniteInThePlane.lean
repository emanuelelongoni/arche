import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic

/-! Nearly white columns and nearly black rows (`x.logic.ordinals.finite-in-the-plane`). -/

namespace Arche.Lessons.Next.N8Ordinals.FiniteInThePlane

open Set

universe u

/-- The points of the plane over `X` can be coloured black (`B x y`) and white (`¬ B x y`) such that
each column has finitely many black points and each row finitely many white points. -/
def Possible (X : Type u) : Prop :=
  ∃ B : X → X → Prop, (∀ x, {y | B x y}.Finite) ∧ ∀ y, {x | ¬ B x y}.Finite

/-- Step 1: number the elements, and colour `(xᵢ, xⱼ)` black if `j ≤ i`. -/
theorem possible_of_countable (X : Type u) [Countable X] : Possible X := by
  obtain ⟨number, inj⟩ := exists_injective_nat X
  refine ⟨fun x y => number y ≤ number x, fun x => ?_, fun y => ?_⟩
  · exact (finite_Iic (number x)).preimage inj.injOn
  · exact ((finite_Iio (number y)).preimage inj.injOn).subset fun x hx => not_le.mp hx

/-- Step 2: over an uncountable set there is a row with infinitely many white points. -/
theorem not_possible (X : Type u) [Uncountable X] : ¬ Possible X := by
  rintro ⟨B, column, row⟩
  -- different elements `u₀, u₁, …`
  let u : ℕ ↪ X := Infinite.natEmbedding X
  -- the rows that some of these columns touch in a black point
  have touched : (⋃ n, {y | B (u n) y}).Countable := countable_iUnion fun n => (column (u n)).countable
  obtain ⟨y, hy⟩ : ∃ y, y ∉ ⋃ n, {y | B (u n) y} := by
    by_contra! h
    exact not_countable_univ (touched.mono fun y _ => h y)
  have white : range u ⊆ {x | ¬ B x y} := by
    rintro _ ⟨n, rfl⟩ black
    exact hy (mem_iUnion.mpr ⟨n, black⟩)
  exact infinite_range_of_injective u.injective ((row y).subset white)

/-- **x.logic.ordinals.finite-in-the-plane.solution**. (a) The colouring is possible for `ℕ` and `ℚ`,
(b) it is impossible for `ℝ`, (c) it is possible exactly for the finite and the countable sets. -/
theorem finite_in_the_plane :
    (Possible ℕ ∧ Possible ℚ) ∧ ¬ Possible ℝ ∧
    ∀ X : Type u, Nonempty X → (Possible X ↔ Countable X) := by
  refine ⟨⟨possible_of_countable ℕ, possible_of_countable ℚ⟩, not_possible ℝ, fun X _ => ⟨fun h => ?_,
    fun _ => possible_of_countable X⟩⟩
  by_contra c
  have := not_countable_iff.mp c
  exact not_possible X h

end Arche.Lessons.Next.N8Ordinals.FiniteInThePlane
