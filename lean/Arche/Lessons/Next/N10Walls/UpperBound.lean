import Arche.Lessons.Next.N10Walls.Outward

/-! geo.walls.upper-bound.proof (McMullen). Steps 1 to 3 are in `UpperBoundSimple.lean`, and Step 4
is in `Outward.lean`. -/

open Set Module
namespace Arche.Lessons.Next.N10Walls.UpperBound
open Polytopes.Shared Polytopes.DehnSommerville SharedA UpperBoundSimple

lemma bound_two {n : ℕ} (hn : 2 < n) : bound n 2 = n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  simp [bound, Finset.sum_range_succ]
  omega

lemma bound_three {n : ℕ} (hn : 3 < n) : bound n 3 = 2 * n - 4 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  simp [bound, Finset.sum_range_succ]
  omega

lemma bound_four {n : ℕ} (hn : 4 < n) : bound n 4 = n * (n - 3) / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  have two : 2 * (m + 2).choose 2 = (m + 2) * (m + 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
    rfl
  have e : bound (4 + m + 1) 4 = 1 + (m + 1) + (m + 2).choose 2 + (m + 1) + 1 := by
    rw [bound, show 4 + m + 1 - 4 - 1 = m by omega]
    simp [Finset.sum_range_succ]
  rw [e, show 4 + m + 1 - 3 = m + 2 by omega]
  symm
  refine Nat.div_eq_of_eq_mul_right two_pos ?_
  nlinarith

/-- geo.walls.upper-bound.proof (McMullen). Here `bound n d` is `M(n, d)`. In (a) the numbers `h_i`
are taken for any linear function `c` with different values at the vertices, and such functions
exist. In (b) the space has the dimension `d`. At the end the three examples. -/
theorem upper_bound {n d : ℕ} (hd : 2 ≤ d) (hn : d < n) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    bound n d = ∑ i ∈ Finset.range (d + 1),
      (n - d - 1 + min i (d - i)).choose (min i (d - i)) ∧
    -- (a)
    (∀ P : Set E, IsPolytope P → dim P = d → IsSimple P → {G | IsFacet P G}.ncard = n →
      (∃ c : E →ₗ[ℝ] ℝ, InjOn c (P.extremePoints ℝ)) ∧
      (∀ c : E →ₗ[ℝ] ℝ, InjOn c (P.extremePoints ℝ) →
        ∀ i ≤ d, hNumber P c i ≤ (n - d - 1 + i).choose i) ∧
      (P.extremePoints ℝ).ncard ≤ bound n d) ∧
    -- (b)
    (finrank ℝ E = d → ∀ (a : Fin n → E →ₗ[ℝ] ℝ) (b : Fin n → ℝ), IsPolytope (poly a b) →
      dim (poly a b) = d → ((poly a b).extremePoints ℝ).ncard ≤ bound n d) ∧
    (d = 2 → bound n d = n) ∧ (d = 3 → bound n d = 2 * n - 4) ∧
      (d = 4 → bound n d = n * (n - 3) / 2) := by
  refine ⟨rfl, fun P h dP hS hf => ?_, fun hE a b h full => ?_, ?_, ?_, ?_⟩
  · subst dP
    have ne : P.Nonempty := by
      by_contra e
      rw [not_nonempty_iff_eq_empty.mp e, dim, vectorSpan_empty, finrank_bot] at hd
      omega
    exact ⟨(dehnSommerville h hS).1, fun c inj i hi => h_le h hS ne inj hf i hi,
      simple_bound h hS ne hf⟩
  · subst hE
    exact Outward.walls_bound h full (by omega)
  · rintro rfl
    exact bound_two hn
  · rintro rfl
    exact bound_three hn
  · rintro rfl
    exact bound_four hn

end Arche.Lessons.Next.N10Walls.UpperBound
