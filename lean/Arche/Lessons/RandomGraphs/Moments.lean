import Mathlib
import Arche.Lessons.RandomGraphs.Shared
import Arche.Lessons.FiniteChance.SecondMoment

/-! Auxiliary for the folder `RandomGraphs`: the second moment method for the random graph, and the
moments of a number of patterns, each of which needs certain pairs as edges. -/

noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Arche.Lessons.RandomGraphs.Moments
open Arche.Lessons.FiniteChance Arche.Lessons.RandomGraphs.Shared

variable {V : Type} [Fintype V]

/-- The second moment method: a count with a large mean and a small variance is rarely zero. -/
lemma prob_zero_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (X : SimpleGraph V → ℕ)
    (h : 0 < mean p fun G => (X G : ℝ)) :
    prob p (fun G => X G = 0) ≤
      (mean p (fun G => (X G : ℝ) ^ 2) - mean p (fun G => (X G : ℝ)) ^ 2) /
        mean p (fun G => (X G : ℝ)) ^ 2 := by
  have := (SecondMoment.bounds (law (V := V) h0 h1) X (by rwa [E_law])).1
  rwa [Space.varIdentity, P_law, E_law, E_law] at this

/-- The first moment method. -/
lemma prob_pos_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (X : SimpleGraph V → ℕ) :
    prob p (fun G => 1 ≤ X G) ≤ mean p fun G => (X G : ℝ) := by
  refine mean_mono h0 h1 fun G => ?_
  by_cases h : 1 ≤ X G
  · rw [ind_pos h]; exact_mod_cast h
  · rw [ind_neg h]; positivity

variable {κ : Type*} [Fintype κ] (S : κ → Finset (Sym2 V))

/-- The number of the patterns `k` for which all pairs in `S k` are edges. -/
def patterns (G : SimpleGraph V) : ℕ := #(univ.filter fun k => ∀ e ∈ S k, e ∈ G.edgeSet)

variable {S} (hS : ∀ k, ∀ e ∈ S k, ¬ e.IsDiag)
include hS

lemma mean_patterns (p : ℝ) : mean p (fun G => (patterns S G : ℝ)) = ∑ k, p ^ #(S k) := by
  have e := mean_card p (univ : Finset κ) fun k (G : SimpleGraph V) => ∀ e ∈ S k, e ∈ G.edgeSet
  exact e.trans (sum_congr rfl fun k _ => contains p _ (hS k))

lemma mean_patterns_sq (p : ℝ) :
    mean p (fun G => (patterns S G : ℝ) ^ 2) = ∑ k, ∑ l, p ^ #(S k ∪ S l) := by
  have c : ∀ G : SimpleGraph V, (patterns S G : ℝ) ^ 2 =
      ∑ k, ∑ l, ind (∀ e ∈ S k ∪ S l, e ∈ G.edgeSet) := by
    intro G
    have a : (patterns S G : ℝ) = ∑ k, ind (∀ e ∈ S k, e ∈ G.edgeSet) := by
      rw [patterns, card_filter, Nat.cast_sum]
      exact sum_congr rfl fun k _ => by unfold ind; split_ifs <;> simp
    rw [a, sq, sum_mul_sum]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [← ind_and]
    congr 1
    simp only [mem_union, or_imp, forall_and]
  simp_rw [c, mean_sum]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => contains p _ fun e he => ?_
  exact (mem_union.mp he).elim (hS k e) (hS l e)

/-- Patterns without a common pair are independent, so only the others contribute to the
variance. -/
lemma variance_le {p : ℝ} (h0 : 0 ≤ p) :
    mean p (fun G => (patterns S G : ℝ) ^ 2) - mean p (fun G => (patterns S G : ℝ)) ^ 2 ≤
      ∑ k, ∑ l, if (S k ∩ S l).Nonempty then p ^ #(S k ∪ S l) else 0 := by
  rw [mean_patterns_sq hS, mean_patterns hS, sq, sum_mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun l _ => ?_
  split_ifs with h
  · exact sub_le_self _ (by positivity)
  · rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at h
    rw [card_union_of_disjoint h, pow_add, sub_self]

end Arche.Lessons.RandomGraphs.Moments
