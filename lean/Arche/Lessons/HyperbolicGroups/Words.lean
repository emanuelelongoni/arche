import Arche.Lessons.HyperbolicGroups.Space

/-!
Lengths in a group with a finite generating family, as natural numbers: the inequality for four
points, balls, and the division of an element along a shortest path.
-/

namespace Arche.Lessons.HyperbolicGroups.Words

open Arche.Lessons.HyperbolicGroups

variable {G I : Type*} [Group G] (S : Group.Generators G I)

/-- The inequality for four points, written with lengths. -/
lemma four {δ : ℝ} (h : Hyp (WordSpace S) δ) (x y z w : G) :
    (S.wordLength (x⁻¹ * y) : ℝ) + S.wordLength (z⁻¹ * w) ≤
      max ((S.wordLength (x⁻¹ * z) : ℝ) + S.wordLength (y⁻¹ * w))
        ((S.wordLength (y⁻¹ * z) : ℝ) + S.wordLength (x⁻¹ * w)) + 2 * δ :=
  h.four (X := WordSpace S) x y z w

lemma flip (g h : G) : S.wordLength (g⁻¹ * h) = S.wordLength (h⁻¹ * g) := by
  rw [← S.wordLength_inv (g⁻¹ * h)]; simp

/-- The ball of radius `r` around `e`. -/
def ball (r : ℝ) : Set G := {g | (S.wordLength g : ℝ) ≤ r}

/-- The number `b(r)` of its elements. -/
noncomputable def size (r : ℝ) : ℕ := (ball S r).ncard

lemma ball_finite [Finite I] (r : ℝ) : (ball S r).Finite := by
  refine (finite_ball S (1 : G) r).subset fun g hg => ?_
  have e (k : G) : S.wordLength ((1 : G)⁻¹ * k) = S.wordLength k := by simp
  exact (congrArg (Nat.cast (R := ℝ)) (e g)).trans_le hg

/-- A shortest path to `g` passes a point at each distance `i ≤ |g|`. -/
lemma split (g : G) {i : ℕ} (hi : i ≤ S.wordLength g) :
    ∃ x y, x * y = g ∧ S.wordLength x = i ∧ S.wordLength y = S.wordLength g - i := by
  obtain ⟨p, p0, pL, d⟩ := nat_word S 1 g
  rw [inv_one, one_mul] at pL d
  have a := d 0 i (by omega)
  have b := d i (S.wordLength g - i) (by omega)
  rw [show i + (S.wordLength g - i) = S.wordLength g by omega, pL] at b
  exact ⟨p i, (p i)⁻¹ * g, by group, by simpa [p0] using a, b⟩

/-- In an infinite group there are elements of arbitrary length. -/
lemma long [Finite I] [Infinite G] (n : ℕ) : ∃ g : G, n ≤ S.wordLength g := by
  by_contra h
  push Not at h
  refine Set.infinite_univ (α := G) ((ball_finite S n).subset fun g _ => ?_)
  exact Nat.cast_le (α := ℝ).mpr (h g).le

end Arche.Lessons.HyperbolicGroups.Words
