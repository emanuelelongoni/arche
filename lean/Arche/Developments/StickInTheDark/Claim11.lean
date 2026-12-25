import Arche.Lessons.First.W5Operators.NotAttained
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

set_option autoImplicit false

namespace Arche.Developments.StickInTheDark.Claim11

/-!
Certificate for the claim `m11` of `dev.ana.operators.dual-norm.stick-in-the-dark`, stated in the
section "One direction at a time": adding one direction after the other does not reach every vector.

The null sequences `c0`, with the largest size of an entry as length, are those of the certificate
of `ana.operators.false-attained`. The argument is Baire's: a complete space is not the union of
countably many closed sets without interior points.
-/

open Filter Topology
open Arche.Lessons.First.W5Operators.NotAttained

/-- In a complete space without a finite basis a sequence of subspaces with finite bases misses some
vector. -/
theorem missed {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (hV : ¬ FiniteDimensional ℝ V) (U : ℕ → Submodule ℝ V) (hU : ∀ n, FiniteDimensional ℝ (U n)) :
    ∃ x, ∀ n, x ∉ U n := by
  by_contra! h
  obtain ⟨n, hn⟩ := nonempty_interior_of_iUnion_of_closed
    (fun n => (U n).isClosed_of_finiteDimensional) (Set.iUnion_eq_univ_iff.2 h)
  have top : U n = ⊤ := (U n).eq_top_of_nonempty_interior' hn
  have := hU n
  rw [top] at this
  exact hV (LinearEquiv.finiteDimensional Submodule.topEquiv)

/-- The null sequences have no finite basis, for on a space with a finite basis every functional
reaches its norm. -/
theorem no_finite_basis : ¬ FiniteDimensional ℝ c0 := fun _ => by
  obtain ⟨x, hx, h⟩ := attained_of_finiteDimensional f
  rw [norm_f] at h
  exact (abs_f_lt hx).ne h

/-- The vectors that `n` steps from the line of `x` reach have a finite basis. -/
theorem steps_finite {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (x : V) (y : ℕ → V)
    (n : ℕ) : FiniteDimensional ℝ (Submodule.span ℝ (insert x (y '' {k | k < n}))) :=
  FiniteDimensional.span_of_finite ℝ (((Set.finite_lt_nat n).image y).insert x)

/-- The claim `m11`. After `n` steps from the line of `x` one has the span of `x` and of the first
`n` new directions. -/
theorem certificate :
    -- without a finite basis, finitely many steps never reach every vector
    (∀ (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V], ¬ FiniteDimensional ℝ V →
      ∀ (x : V) (y : ℕ → V) (n : ℕ), ∃ v, v ∉ Submodule.span ℝ (insert x (y '' {k | k < n}))) ∧
    -- `c0` consists of all the null sequences, and the length is the largest `|x n|`
    ((∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) ↔ ∃ x : c0, ∀ n, x n = u n) ∧
      ∀ x : c0, IsGreatest (Set.range fun n => |x n|) ‖x‖) ∧
    -- there no increasing sequence of subspaces with finite bases covers everything
    (∀ U : ℕ → Submodule ℝ c0, Monotone U → (∀ n, FiniteDimensional ℝ (U n)) →
      ∃ v, ∀ n, v ∉ U n) ∧
    -- so not even an infinite sequence of steps reaches every vector
    ∀ (x : c0) (y : ℕ → c0), ∃ v, ∀ n, v ∉ Submodule.span ℝ (insert x (y '' {k | k < n})) := by
  refine ⟨fun V _ _ hV x y n => ?_, ⟨fun u => ⟨fun h => ⟨ofSeq u h, fun _ => rfl⟩, fun ⟨x, hx⟩ =>
    (tendsto_zero x).congr hx⟩, norm_isGreatest⟩, fun U _ hU => missed no_finite_basis U hU,
    fun x y => missed no_finite_basis _ (steps_finite x y)⟩
  by_contra! h
  have := steps_finite x y n
  rw [Submodule.eq_top_iff'.2 h] at this
  exact hV (LinearEquiv.finiteDimensional Submodule.topEquiv)

end Arche.Developments.StickInTheDark.Claim11
