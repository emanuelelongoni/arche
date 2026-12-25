import Arche.Developments.RubberBand.Claim2
import Mathlib.Topology.Sequences
import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false

namespace Arche.Developments.RubberBand.Claim3
open Filter Topology

/-- The set of all limits of convergent sequences in `A`. -/
def limits (A : Set ℝ) : Set ℝ := {x | ∃ u : ℕ → ℝ, (∀ n, u n ∈ A) ∧ Tendsto u atTop (𝓝 x)}

/-- The limits of sequences in `A` are the points of the topological closure of `A`. -/
theorem limits_eq (A : Set ℝ) : limits A = closure A := by
  ext x
  exact mem_closure_iff_seq_limit.symm

/-- If infinitely many members of a sequence with the limit `x` lie in `A`, then `x` is a limit of a
sequence in `A`. -/
theorem of_frequently {A : Set ℝ} {u : ℕ → ℝ} {x : ℝ} (hu : Tendsto u atTop (𝓝 x))
    (h : ∃ᶠ n in atTop, u n ∈ A) : x ∈ limits A := by
  obtain ⟨φ, hφ, hA⟩ := extraction_of_frequently_atTop h
  exact ⟨u ∘ φ, hA, hu.comp hφ.tendsto_atTop⟩

/-- Claim m3. For subsets `A` of the real numbers let `c(A)` be the set of all limits of convergent
sequences in `A`. This is a closure operator, and `c(A ∪ B) = c(A) ∪ c(B)`. The last part is the reason on
the page: of a sequence in `A ∪ B` infinitely many members lie in `A`, or infinitely many in `B`. -/
theorem certificate :
    IsClosure limits ∧
    (∀ A B : Set ℝ, limits (A ∪ B) = limits A ∪ limits B) ∧
    (∀ (A B : Set ℝ) (u : ℕ → ℝ), (∀ n, u n ∈ A ∪ B) →
      {n | u n ∈ A}.Infinite ∨ {n | u n ∈ B}.Infinite) := by
  have inf : ∀ (A B : Set ℝ) (u : ℕ → ℝ), (∀ n, u n ∈ A ∪ B) →
      {n | u n ∈ A}.Infinite ∨ {n | u n ∈ B}.Infinite := by
    intro A B u h
    rw [← Set.infinite_union]
    exact (Set.eq_univ_of_forall h : {n | u n ∈ A} ∪ {n | u n ∈ B} = Set.univ) ▸ Set.infinite_univ
  have mono : ∀ A B : Set ℝ, A ⊆ B → limits A ⊆ limits B :=
    fun A B h x ⟨u, hu, hx⟩ => ⟨u, fun n => h (hu n), hx⟩
  refine ⟨⟨fun A x hx => ⟨fun _ => x, fun _ => hx, tendsto_const_nhds⟩, mono, fun A => ?_⟩, ?_, inf⟩
  · simp only [limits_eq, closure_closure]
  · intro A B
    refine Set.Subset.antisymm ?_ (Set.union_subset (mono _ _ Set.subset_union_left)
      (mono _ _ Set.subset_union_right))
    rintro x ⟨u, hu, hx⟩
    rcases inf A B u hu with h | h
    · exact .inl (of_frequently hx (Nat.frequently_atTop_iff_infinite.2 h))
    · exact .inr (of_frequently hx (Nat.frequently_atTop_iff_infinite.2 h))

end Arche.Developments.RubberBand.Claim3
