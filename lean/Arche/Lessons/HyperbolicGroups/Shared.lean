import Arche.Lessons.HyperbolicGroups.Chains
import Mathlib.GroupTheory.OrderOfElement

/-!
Auxiliary lemmas on groups with a word metric, written for any left invariant metric with
integral geodesics and finite balls (`WordLike`). Lengths are distances from `1`.
-/

namespace Arche.Lessons.HyperbolicGroups.Shared

open Arche.Lessons.HyperbolicGroups

/-- The word metric as a metric on `G` itself. -/
lemma onGroup {G I : Type*} [Group G] [Finite I] (S : Group.Generators G I) :
    @WordLike G _ (wordMetric S) := wordLike S

lemma length_eq {G I : Type*} [Group G] (S : Group.Generators G I) (g : G) :
    @dist G (wordMetric S).toDist 1 g = S.wordLength g := by
  change (S.wordLength (1⁻¹ * g) : ℝ) = _
  rw [inv_one, one_mul]

variable {G : Type*} [Group G] [MetricSpace G]

lemma dist_one_inv (W : WordLike G) (g : G) : dist 1 g⁻¹ = dist 1 g := by
  rw [← W.inv g, mul_one, mul_inv_cancel, dist_comm]

lemma dist_eq_one (W : WordLike G) (g h : G) : dist g h = dist 1 (g⁻¹ * h) := by
  rw [← W.inv g⁻¹, inv_mul_cancel]

lemma dist_one_mul (W : WordLike G) (g h : G) : dist 1 (g * h) ≤ dist 1 g + dist 1 h := by
  have := dist_triangle 1 g (g * h)
  rwa [dist_eq_one W g, inv_mul_cancel_left] at this

lemma dist_one_pow (W : WordLike G) (g : G) (n : ℕ) : dist 1 (g ^ n) ≤ n * dist 1 g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    push_cast
    linarith [dist_one_mul W (g ^ n) g]

/-- Distances are natural numbers. -/
lemma integral (W : WordLike G) (g h : G) : ∃ n : ℕ, dist g h = n :=
  (W.geo g h).imp fun _ ⟨_, e, _⟩ => e

/-- Only finitely many powers of an element of infinite order lie in a ball. -/
lemma finite_powers (W : WordLike G) {g : G} (hg : ¬IsOfFinOrder g) (r : ℝ) :
    {n : ℤ | dist 1 (g ^ n) ≤ r}.Finite :=
  (W.ball 1 r).preimage (f := fun n : ℤ => g ^ n)
    (injective_zpow_iff_not_isOfFinOrder.mpr hg).injOn

/-- A geodesic of a word metric in the general form. -/
lemma geodesic (W : WordLike G) (g h : G) : ∃ T γ, Geodesic T γ g h := by
  obtain ⟨L, p, hL, h0, h1, iso⟩ := W.geo g h
  exact ⟨_, _, geodesic_of_nat hL h0 h1 iso⟩

end Arche.Lessons.HyperbolicGroups.Shared
