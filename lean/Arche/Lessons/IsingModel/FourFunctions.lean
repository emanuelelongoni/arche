import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# The four functions inequality of Ahlswede and Daykin

The points of the finite set are removed one after the other. For a single point the statement
is an inequality for eight numbers.
-/

namespace Arche.Lessons.IsingModel.FourFunctions

open Finset

/-- Step 1: the inequality for one point. -/
lemma one_point {a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ : ℝ}
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁)
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁)
    (h₀₀ : a₀ * b₀ ≤ c₀ * d₀) (h₀₁ : a₀ * b₁ ≤ c₁ * d₀)
    (h₁₀ : a₁ * b₀ ≤ c₁ * d₀) (h₁₁ : a₁ * b₁ ≤ c₁ * d₁) :
    (a₀ + a₁) * (b₀ + b₁) ≤ (c₀ + c₁) * (d₀ + d₁) := by
  -- it is enough to compare the two mixed products
  suffices key : a₀ * b₁ + a₁ * b₀ ≤ c₁ * d₀ + c₀ * d₁ by
    calc (a₀ + a₁) * (b₀ + b₁) = a₀ * b₀ + (a₀ * b₁ + a₁ * b₀) + a₁ * b₁ := by ring
      _ ≤ c₀ * d₀ + (c₁ * d₀ + c₀ * d₁) + c₁ * d₁ := add_le_add (add_le_add h₀₀ key) h₁₁
      _ = (c₀ + c₁) * (d₀ + d₁) := by ring
  have hu : 0 ≤ a₀ * b₁ := mul_nonneg ha₀ hb₁
  have hv : 0 ≤ a₁ * b₀ := mul_nonneg ha₁ hb₀
  have hr : 0 ≤ c₀ * d₁ := mul_nonneg hc₀ hd₁
  have huv : (a₀ * b₁) * (a₁ * b₀) ≤ (c₁ * d₀) * (c₀ * d₁) := by
    calc (a₀ * b₁) * (a₁ * b₀) = (a₀ * b₀) * (a₁ * b₁) := by ring
      _ ≤ (c₀ * d₀) * (c₁ * d₁) :=
        mul_le_mul h₀₀ h₁₁ (mul_nonneg ha₁ hb₁) (mul_nonneg hc₀ hd₀)
      _ = (c₁ * d₀) * (c₀ * d₁) := by ring
  generalize a₀ * b₁ = u at *
  generalize a₁ * b₀ = v at *
  generalize c₀ * d₁ = r at *
  have hs : 0 ≤ c₁ * d₀ := mul_nonneg hc₁ hd₀
  generalize c₁ * d₀ = s at *
  rcases hs.eq_or_lt with hs | hs
  · -- `s = 0` forces `u = v = 0`
    have hu0 : u = 0 := le_antisymm (hs ▸ h₀₁) hu
    have hv0 : v = 0 := le_antisymm (hs ▸ h₁₀) hv
    rw [hu0, hv0, ← hs]
    simpa using hr
  · have hprod : 0 ≤ (s - u) * (s - v) := mul_nonneg (sub_nonneg.2 h₀₁) (sub_nonneg.2 h₁₀)
    have hmul : s * (u + v) ≤ s * (s + r) := by
      calc s * (u + v) = s ^ 2 + u * v - (s - u) * (s - v) := by ring
        _ ≤ s ^ 2 + u * v := by linarith
        _ ≤ s ^ 2 + s * r := by linarith
        _ = s * (s + r) := by ring
    exact le_of_mul_le_mul_left hmul hs

/-- The four functions inequality, certifying `prob.ising.four-functions.proof`.
The functions need to be nonnegative and to satisfy the assumption only on subsets of `X`. -/
theorem four_functions {α : Type*} [DecidableEq α] (X : Finset α) (a b c d : Finset α → ℝ)
    (ha : ∀ S ⊆ X, 0 ≤ a S) (hb : ∀ S ⊆ X, 0 ≤ b S)
    (hc : ∀ S ⊆ X, 0 ≤ c S) (hd : ∀ S ⊆ X, 0 ≤ d S)
    (h : ∀ S ⊆ X, ∀ T ⊆ X, a S * b T ≤ c (S ∪ T) * d (S ∩ T)) :
    (∑ S ∈ X.powerset, a S) * (∑ S ∈ X.powerset, b S) ≤
      (∑ S ∈ X.powerset, c S) * (∑ S ∈ X.powerset, d S) := by
  induction X using Finset.induction_on generalizing a b c d with
  | empty => simpa using h ∅ subset_rfl ∅ subset_rfl
  | insert p Y hp ih =>
    have up : ∀ {S : Finset α}, S ⊆ Y → S ⊆ insert p Y := fun hS =>
      hS.trans (subset_insert p Y)
    have up' : ∀ {S : Finset α}, S ⊆ Y → insert p S ⊆ insert p Y := fun hS =>
      insert_subset_insert p hS
    -- the sums of the new functions on `Y` are the sums of the old ones
    have hsum : ∀ f : Finset α → ℝ, ∑ S ∈ (insert p Y).powerset, f S =
        ∑ S ∈ Y.powerset, (f S + f (insert p S)) := fun f => by
      rw [sum_powerset_insert hp, sum_add_distrib]
    rw [hsum a, hsum b, hsum c, hsum d]
    refine ih (fun S => a S + a (insert p S)) (fun S => b S + b (insert p S))
      (fun S => c S + c (insert p S)) (fun S => d S + d (insert p S))
      (fun S hS => add_nonneg (ha _ (up hS)) (ha _ (up' hS)))
      (fun S hS => add_nonneg (hb _ (up hS)) (hb _ (up' hS)))
      (fun S hS => add_nonneg (hc _ (up hS)) (hc _ (up' hS)))
      (fun S hS => add_nonneg (hd _ (up hS)) (hd _ (up' hS))) ?_
    intro S hS T hT
    have hpS : p ∉ S := fun hx => hp (hS hx)
    have hpT : p ∉ T := fun hx => hp (hT hx)
    have hU : S ∪ T ⊆ Y := union_subset hS hT
    have hI : S ∩ T ⊆ Y := inter_subset_left.trans hS
    -- the four conditions are the assumption for the four pairs of sets
    refine one_point (ha _ (up hS)) (ha _ (up' hS)) (hb _ (up hT)) (hb _ (up' hT))
      (hc _ (up hU)) (hc _ (up' hU)) (hd _ (up hI)) (hd _ (up' hI))
      (h S (up hS) T (up hT)) ?_ ?_ ?_
    · have := h S (up hS) (insert p T) (up' hT)
      rwa [union_insert, inter_insert_of_notMem hpS] at this
    · have := h (insert p S) (up' hS) T (up hT)
      rwa [insert_union, insert_inter_of_notMem hpT] at this
    · have := h (insert p S) (up' hS) (insert p T) (up' hT)
      rwa [← insert_union_distrib, ← insert_inter_distrib] at this

end Arche.Lessons.IsingModel.FourFunctions
