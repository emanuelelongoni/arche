import Arche.Developments.FromOutside.Claim1
import Arche.Lessons.First.W4Topology.ClosureFailures
import Arche.Lessons.First.W4Topology.Kuratowski
import Mathlib.Topology.Instances.Int

set_option autoImplicit false

open Set Topology

namespace Arche.Developments.FromOutside

open Arche.Lessons.First.W4Topology.Kuratowski (Rules rules_closure kuratowski)
open Arche.Lessons.First.W4Topology.ClosureFailures (closure_inter_subset closure_ball_euclidean)

/-!
Certificate for the claim `m3` of `dev.top.nearness.touching.from-outside`, stated in "Rules once
more", its margin notes, its note and its two pauses. `Rules c` are the four rules
`c ∅ = ∅`, `A ⊆ c A`, `c (c A) = c A` and `c (A ∪ B) = c A ∪ c B`.
-/

/-- The pixels that touch `A`: those in `A` or next to a pixel of `A`. -/
def pixels (A : Set ℤ) : Set ℤ := {n | n - 1 ∈ A ∨ n ∈ A ∨ n + 1 ∈ A}

theorem zero_touches_fractions :
    (0 : ℝ) ∈ closure (⋃ (n : ℕ) (_ : 1 ≤ n), {1 / (n : ℝ)}) := by
  refine Metric.mem_closure_iff.2 fun r hr => ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
  refine ⟨1 / ((n + 1 : ℕ) : ℝ), mem_iUnion₂.2 ⟨n + 1, by omega, rfl⟩, ?_⟩
  rw [dist_comm, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  push_cast
  exact hn

theorem closure_unit_ball_real (x : ℝ) : closure (Metric.ball x 1) = {y | |y - x| ≤ 1} := by
  rw [closure_ball x one_ne_zero]
  rfl

theorem Claim3.certificate :
    -- the four rules, and the converse
    (∀ (X : Type*) [TopologicalSpace X], Rules (closure : Set X → Set X)) ∧
    (∀ (X : Type*) (c : Set X → Set X), Rules c →
      (∃! t : TopologicalSpace X, ∀ A, @closure X t A = c A) ∧
      ∀ t : TopologicalSpace X, (∀ A, @closure X t A = c A) → ∀ F, IsClosed[t] F ↔ c F = F) ∧
    -- the pixels
    (pixels {0} = {-1, 0, 1} ∧ pixels (pixels {0}) = {-2, -1, 0, 1, 2}) ∧
    -- infinitely many sets: `0` touches the union of the sets `{1/n}` and none of them
    ((∀ n : ℕ, 1 ≤ n → IsClosed {1 / (n : ℝ)} ∧ (0 : ℝ) ∉ closure {1 / (n : ℝ)}) ∧
      (0 : ℝ) ∈ closure (⋃ (n : ℕ) (_ : 1 ≤ n), {1 / (n : ℝ)})) ∧
    -- generated subgroups
    ((AddSubgroup.closure (∅ : Set ℤ) : Set ℤ) = {0} ∧
      ¬ ∃ H : AddSubgroup ℤ, (H : Set ℤ) =
        (AddSubgroup.closure {(2 : ℤ)} : Set ℤ) ∪ (AddSubgroup.closure {(3 : ℤ)} : Set ℤ)) ∧
    -- the first pause
    ((∀ (X : Type*) [TopologicalSpace X] (A B : Set X),
        closure (A ∩ B) ⊆ closure A ∩ closure B) ∧
      (1 : ℝ) ∈ closure (Ioo 0 1) ∧ (1 : ℝ) ∈ closure (Ioo 1 2) ∧ Ioo (0 : ℝ) 1 ∩ Ioo 1 2 = ∅) ∧
    -- the second pause: the integers, the line and the plane
    ((∀ m n : ℤ, dist m n = |(m : ℝ) - n|) ∧ {n : ℤ | dist n 0 < 1} = {0} ∧
      IsClosed ({0} : Set ℤ) ∧ {n : ℤ | dist n 0 ≤ 1}.ncard = 3) ∧
    (∀ x : ℝ, closure {y : ℝ | |y - x| < 1} = {y | |y - x| ≤ 1}) ∧
    ∀ x : EuclideanSpace ℝ (Fin 2), closure {y | dist y x < 1} = {y | dist y x ≤ 1} := by
  refine ⟨fun X _ => rules_closure, fun X c h => kuratowski.2 X c h, ⟨?_, ?_⟩,
    ⟨fun n hn => ⟨isClosed_singleton, ?_⟩, zero_touches_fractions⟩, ⟨?_, ?_⟩,
    ⟨fun X _ A B => closure_inter_subset A B, ?_, ?_, ?_⟩,
    ⟨Int.dist_eq, ?_, isClosed_discrete _, ?_⟩, closure_unit_ball_real,
    fun x => closure_ball_euclidean 2 x one_pos⟩
  · ext n
    simp only [pixels, mem_ofPred_eq, mem_singleton_iff, mem_insert_iff]
    omega
  · ext n
    simp only [pixels, mem_ofPred_eq, mem_singleton_iff, mem_insert_iff]
    omega
  · have : (0 : ℝ) < n := by exact_mod_cast hn
    rw [closure_singleton, mem_singleton_iff]
    positivity
  · rw [AddSubgroup.closure_empty, AddSubgroup.coe_bot]
  · rintro ⟨H, h⟩
    have h2 : (2 : ℤ) ∈ H := by
      rw [← SetLike.mem_coe, h]
      exact .inl (AddSubgroup.subset_closure rfl)
    have h3 : (3 : ℤ) ∈ H := by
      rw [← SetLike.mem_coe, h]
      exact .inr (AddSubgroup.subset_closure rfl)
    have h1 : (3 - 2 : ℤ) ∈ (H : Set ℤ) := H.sub_mem h3 h2
    rw [h] at h1
    simp only [mem_union, SetLike.mem_coe, AddSubgroup.mem_closure_singleton, smul_eq_mul] at h1
    rcases h1 with ⟨k, hk⟩ | ⟨k, hk⟩ <;> omega
  · rw [closure_Ioo (by norm_num)]
    norm_num
  · rw [closure_Ioo (by norm_num)]
    norm_num
  · exact eq_empty_of_forall_notMem fun x hx => lt_asymm hx.1.2 hx.2.1
  · ext n
    simp only [mem_ofPred_eq, mem_singleton_iff, Int.dist_eq, Int.cast_zero, sub_zero]
    norm_cast
    exact Int.abs_lt_one_iff
  · have : {n : ℤ | dist n 0 ≤ 1} = (({-1, 0, 1} : Finset ℤ) : Set ℤ) := by
      ext n
      simp only [mem_ofPred_eq, Int.dist_eq, Int.cast_zero, sub_zero, Finset.coe_insert,
        Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]
      norm_cast
      rw [abs_le]
      omega
    rw [this, ncard_coe_finset]
    rfl

end Arche.Developments.FromOutside
