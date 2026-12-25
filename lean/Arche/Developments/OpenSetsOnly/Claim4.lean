import Mathlib.Data.Set.Finite.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace Arche.Developments.OpenSetsOnly.Claim4

/-!
Certificate for the claim `m4` of `dev.top.limits.continuity.open-sets-only`, stated in
the section "What is gained".

The set `S = {0, 1}` is `Fin 2`.
-/

/-- The axioms of a distance: `d x y ≥ 0`, it is 0 exactly when `x = y`, it is symmetric, and the
triangle inequality holds. -/
structure IsMetric {X : Type*} (d : X → X → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ d x y
  eq_zero : ∀ x y, d x y = 0 ↔ x = y
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x y ≤ d x z + d z y

/-- The ball `B(p, r)`: all points `x` with `d x p < r`. -/
def ball {X : Type*} (d : X → X → ℝ) (p : X) (r : ℝ) : Set X := {x | d x p < r}

/-- A set is open for `d` if it contains with each of its points a ball around it. -/
def IsOpenFor {X : Type*} (d : X → X → ℝ) (U : Set X) : Prop :=
  ∀ p ∈ U, ∃ r > 0, ball d p r ⊆ U

/-- A family `O` of subsets of `X` is a topology: the empty set and `X` belong to it, and so do all
unions and all finite intersections of its members. -/
structure IsTopology {X : Type*} (O : Set (Set X)) : Prop where
  empty : ∅ ∈ O
  whole : Set.univ ∈ O
  union : ∀ F : Set (Set X), F ⊆ O → ⋃₀ F ∈ O
  inter : ∀ F : Set (Set X), F.Finite → F ⊆ O → ⋂₀ F ∈ O

/-- `x` converges to `p` for the family `O` of open sets: every open set that contains `p` contains
all terms from some place on. -/
def ConvergesIn {X : Type*} (O : Set (Set X)) (x : ℕ → X) (p : X) : Prop :=
  ∀ U ∈ O, p ∈ U → ∃ N, ∀ n ≥ N, x n ∈ U

/-- The family of the sets empty, `{1}`, `S`. -/
def O : Set (Set (Fin 2)) := {∅, {1}, Set.univ}

/-- The members of `O` are the sets that contain 1 if they contain 0. -/
theorem mem_O (U : Set (Fin 2)) : U ∈ O ↔ (0 ∈ U → 1 ∈ U) := by
  constructor
  · rintro (rfl | rfl | rfl) <;> simp
  · intro h
    by_cases h0 : (0 : Fin 2) ∈ U
    · right; right
      ext i
      fin_cases i <;> simp [h0, h h0]
    · by_cases h1 : (1 : Fin 2) ∈ U
      · right; left
        ext i
        fin_cases i <;> simp [h0, h1]
      · left
        ext i
        fin_cases i <;> simp [h0, h1]

/-- The claim `m4`. -/
theorem certificate :
    -- the sets empty, `{1}`, `S` form a topology
    IsTopology ({∅, {1}, Set.univ} : Set (Set (Fin 2))) ∧
    -- it comes from no metric: whatever distance function is taken, its open sets are not these
    (¬ ∃ d : Fin 2 → Fin 2 → ℝ, IsMetric d ∧
      ∀ U : Set (Fin 2), U ∈ ({∅, {1}, Set.univ} : Set (Set (Fin 2))) ↔ IsOpenFor d U) ∧
    -- the sequence 1, 1, 1, ... converges to 1 and to 0
    ConvergesIn ({∅, {1}, Set.univ} : Set (Set (Fin 2))) (fun _ => 1) 1 ∧
    ConvergesIn ({∅, {1}, Set.univ} : Set (Set (Fin 2))) (fun _ => 1) 0 := by
  change IsTopology O ∧ (¬ ∃ d : Fin 2 → Fin 2 → ℝ, IsMetric d ∧ ∀ U, U ∈ O ↔ IsOpenFor d U) ∧
    ConvergesIn O (fun _ => 1) 1 ∧ ConvergesIn O (fun _ => 1) 0
  refine ⟨⟨?_, ?_, fun F hF => ?_, fun F _ hF => ?_⟩, ?_, fun U _ h => ⟨0, fun _ _ => h⟩,
    fun U hU h => ⟨0, fun _ _ => (mem_O U).1 hU h⟩⟩
  · simp [mem_O]
  · simp [mem_O]
  · rw [mem_O]
    rintro ⟨U, hU, h⟩
    exact ⟨U, hU, (mem_O U).1 (hF hU) h⟩
  · rw [mem_O]
    exact fun h U hU => (mem_O U).1 (hF hU) (h U hU)
  · rintro ⟨d, hd, H⟩
    -- the ball around 0 whose radius is the distance from 1 to 0 is `{0}`, so `{0}` would be open
    have pos : 0 < d 1 0 :=
      lt_of_le_of_ne (hd.nonneg 1 0) fun e => absurd ((hd.eq_zero 1 0).1 e.symm) (by decide)
    have op : IsOpenFor d {0} := by
      rintro p rfl
      refine ⟨d 1 0, pos, fun x hx => ?_⟩
      fin_cases x
      · rfl
      · exact absurd hx (lt_irrefl (d 1 0))
    have := (mem_O {0}).1 ((H {0}).2 op) rfl
    exact absurd this (by simp)

end Arche.Developments.OpenSetsOnly.Claim4
