import Arche.Lessons.LowerBounds.Fooling

/-!
# Disjointness and equality by fooling sets
-/

namespace Arche.Lessons.LowerBounds.DisjointnessFooling

open Protocol Fooling

/-- Step 2 for disjointness. The pairs of a set and its complement form a fooling set. -/
theorem count_disjointness {n : ℕ} {P : Prot (Finset (Fin n)) (Finset (Fin n)) Bool}
    (hP : P.Computes (disjointness n)) : 2 ^ n ≤ count P true := by
  classical
  let S : Finset (Finset (Fin n) × Finset (Fin n)) := Finset.univ.image fun x => (x, xᶜ)
  have hS : S.card = 2 ^ n := by
    rw [Finset.card_image_of_injective _ fun x x' h => congrArg Prod.fst h]
    simp
  rw [← hS]
  refine fooling_set hP true S ?_ ?_
  · intro s hs
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hs
    simpa [disjointness] using disjoint_compl_right
  · intro s hs t ht hst
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨x', -, rfl⟩ := Finset.mem_image.1 ht
    by_contra h
    push Not at h
    simp only [disjointness, decide_eq_true_eq] at h
    have h1 : x ⊆ x' := disjoint_compl_right_iff.1 h.1
    have h2 : x' ⊆ x := disjoint_compl_right_iff.1 h.2
    exact hst (by rw [h1.antisymm h2])

/-- Step 2 for equality. The pairs `(x, x)` form a fooling set. -/
theorem count_equality {n : ℕ} {P : Prot (Fin n → Bool) (Fin n → Bool) Bool}
    (hP : P.Computes (equality n)) : 2 ^ n ≤ count P true := by
  classical
  let S : Finset ((Fin n → Bool) × (Fin n → Bool)) := Finset.univ.image fun x => (x, x)
  have hS : S.card = 2 ^ n := by
    rw [Finset.card_image_of_injective _ fun x x' h => congrArg Prod.fst h]
    simp
  rw [← hS]
  refine fooling_set hP true S ?_ ?_
  · intro s hs
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hs
    simp [equality]
  · intro s hs t ht hst
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨x', -, rfl⟩ := Finset.mem_image.1 ht
    left
    simp only [equality, ne_eq, decide_eq_true_eq]
    exact fun h => hst (by rw [h])

/-- `logic.lower-bounds.disjointness.proof-by-fooling-sets`. For `n ≥ 1` the least cost of a
protocol for disjointness is `n + 1`, and so is the least cost of a protocol for equality. -/
theorem least_cost {n : ℕ} (hn : 1 ≤ n) :
    IsLeast {c | ∃ P : Prot (Finset (Fin n)) (Finset (Fin n)) Bool,
      P.Computes (disjointness n) ∧ P.cost = c} (n + 1) ∧
    IsLeast {c | ∃ P : Prot (Fin n → Bool) (Fin n → Bool) Bool,
      P.Computes (equality n) ∧ P.cost = c} (n + 1) := by
  refine ⟨⟨exists_disjointness n, ?_⟩, ⟨exists_equality n, ?_⟩⟩
  · rintro _ ⟨P, hP, rfl⟩
    exact (Nat.pow_lt_pow_iff_right one_lt_two).1
      (lt_two_pow hP (count_disjointness hP) (disjointness_zero hn))
  · rintro _ ⟨P, hP, rfl⟩
    exact (Nat.pow_lt_pow_iff_right one_lt_two).1
      (lt_two_pow hP (count_equality hP) (equality_zero hn))

end Arche.Lessons.LowerBounds.DisjointnessFooling
