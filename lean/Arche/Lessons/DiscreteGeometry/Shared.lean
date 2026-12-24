import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic

/-! Convex hulls of finite families, by weights. -/

namespace Arche.Lessons.DiscreteGeometry.Shared
open Finset

variable {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]

/-- A point of the hull of the points `x i`, `i ∈ s`, is a convex combination of them. -/
lemma exists_weights {s : Set ι} {x : ι → E} {p : E} (h : p ∈ convexHull ℝ (x '' s)) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i ∉ s, w i = 0) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • x i = p := by
  classical
  refine convexHull_min (t := {p | ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i ∉ s, w i = 0) ∧
    ∑ i, w i = 1 ∧ ∑ i, w i • x i = p}) ?_ ?_ h
  · rintro _ ⟨i, hi, rfl⟩
    refine ⟨Pi.single i 1, fun j => ?_, fun j hj => ?_, by simp, ?_⟩
    · rw [Pi.single_apply]; split_ifs <;> norm_num
    · exact Pi.single_eq_of_ne (fun e => hj (by rw [e]; exact hi)) _
    · rw [sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul]) (by simp),
        Pi.single_eq_same, one_smul]
  · rintro _ ⟨w, h0, hs, h1, rfl⟩ _ ⟨w', h0', hs', h1', rfl⟩ a b ha hb hab
    refine ⟨fun i => a * w i + b * w' i, fun i => by have := h0 i; have := h0' i; positivity,
      fun i hi => by simp only [hs i hi, hs' i hi]; ring, ?_, ?_⟩
    · rw [sum_add_distrib, ← mul_sum, ← mul_sum, h1, h1']; linarith
    · simp only [add_smul, mul_smul, sum_add_distrib, smul_sum]

/-- Every convex combination of points of a set lies in its hull; the weights outside `s` are 0. -/
lemma mem_hull {s : Set ι} {x : ι → E} (w : ι → ℝ) (h0 : ∀ i, 0 ≤ w i) (hs : ∀ i ∉ s, w i = 0)
    (h1 : ∑ i, w i = 1) : ∑ i, w i • x i ∈ convexHull ℝ (x '' s) := by
  classical
  have e1 : ∑ i with i ∈ s, w i = 1 := by
    rw [← h1]; exact sum_subset (filter_subset _ _) fun i _ hi => hs i (by simpa using hi)
  have e2 : ∑ i with i ∈ s, w i • x i = ∑ i, w i • x i :=
    sum_subset (filter_subset _ _) fun i _ hi => by rw [hs i (by simpa using hi), zero_smul]
  rw [← e2]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => h0 i) e1
    fun i hi => subset_convexHull ℝ _ ⟨i, (mem_filter.1 hi).2, rfl⟩

end Arche.Lessons.DiscreteGeometry.Shared
