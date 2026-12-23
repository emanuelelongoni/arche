import Arche.Lessons.Degrees.Oracle
import Mathlib.SetTheory.Cardinal.Continuum

/-! # Everything below is countable (x.logic.degrees.chains.solution) -/

noncomputable section
open Cardinal
namespace Arche.Lessons.Degrees.Chains
open Shared Oracle

/-- Two sets have the same degree if each is computable from the other. -/
instance sameDegree : Setoid (Set ℕ) where
  r A B := A ≤ₜ B ∧ B ≤ₜ A
  iseqv := ⟨fun A => ⟨red_refl A, red_refl A⟩, fun h => ⟨h.2, h.1⟩,
    fun h h' => ⟨red_trans h.1 h'.1, red_trans h'.2 h.2⟩⟩

/-- The degrees of the sets of natural numbers. -/
abbrev Degree : Type := Quotient sameDegree

/-- The order of the degrees. -/
instance : LE Degree where
  le := Quotient.lift₂ Red fun _ _ _ _ h h' =>
    propext ⟨fun k => red_trans (red_trans h.2 k) h'.1, fun k => red_trans (red_trans h.1 k) h'.2⟩

lemma mk_le_mk {A B : Set ℕ} : (⟦A⟧ : Degree) ≤ ⟦B⟧ ↔ A ≤ₜ B := Iff.rfl

/-- The answer: below each degree there are at most countably many others. -/
lemma countable_below (d : Degree) : {c | c ≤ d}.Countable := by
  induction d using Quotient.inductionOn with | _ A
  refine ((countable_red A).image (Quotient.mk sameDegree)).mono fun c hc => ?_
  induction c using Quotient.inductionOn with | _ B
  exact ⟨B, hc, rfl⟩

/-! ### Step 1: all degrees -/

/-- Each degree consists of countably many sets. -/
lemma countable_fibre (d : Degree) : {A : Set ℕ | (⟦A⟧ : Degree) = d}.Countable := by
  induction d using Quotient.inductionOn with | _ B
  exact (countable_red B).mono fun A hA => (Quotient.exact hA).1

/-- There are `κ` degrees with `κ · ℵ₀ = 2^ℵ₀`, and so `κ = 2^ℵ₀`. -/
theorem card_degree : #Degree = 2 ^ ℵ₀ := by
  have hsets : #(Set ℕ) = 2 ^ ℵ₀ := by simp
  have hle : #Degree ≤ 2 ^ ℵ₀ := hsets ▸ mk_quotient_le
  have hsum : (2 : Cardinal) ^ ℵ₀ ≤ #Degree * ℵ₀ := by
    rw [← hsets, ← mk_congr (Equiv.sigmaFiberEquiv (Quotient.mk sameDegree)), mk_sigma]
    refine (sum_le_sum _ (fun _ => ℵ₀) fun d => ?_).trans_eq (by simp)
    exact mk_le_aleph0_iff.2 (countable_fibre d).to_subtype
  refine hle.antisymm (not_lt.1 fun hlt => ?_)
  -- a product of two smaller cardinals is smaller
  exact absurd hsum (not_le.2 (mul_lt_of_lt (cantor ℵ₀).le hlt (cantor ℵ₀)))

/-! ### Step 2: lines -/

/-- A set of degrees any two of which are comparable has at most `ℵ₁` elements. -/
theorem card_line {C : Set Degree} (hC : ∀ a ∈ C, ∀ b ∈ C, a ≤ b ∨ b ≤ a) : #C ≤ ℵ₁ := by
  by_contra! hlt
  -- a subset with exactly `ℵ₁` elements
  obtain ⟨D, hDC, hD⟩ := le_mk_iff_exists_subset.1 hlt.le
  -- at most `ℵ₁ · ℵ₀ = ℵ₁` degrees are below some element of it
  have hbelow : #(⋃ d : D, {c | c ≤ (d : Degree)} : Set Degree) ≤ ℵ₁ := by
    refine (mk_iUnion_le_sum_mk).trans ((sum_le_sum _ (fun _ => ℵ₀) fun d : D =>
      mk_le_aleph0_iff.2 (countable_below d.1).to_subtype).trans ?_)
    rw [sum_const', hD]
    exact (mul_eq_left (aleph0_le_aleph 1) (aleph0_le_aleph 1) aleph0_ne_zero).le
  -- so some `c` in `C` is not below any element of `D`
  obtain ⟨c, hcC, hc⟩ : ∃ c ∈ C, c ∉ ⋃ d : D, {c | c ≤ (d : Degree)} := by
    by_contra! h
    exact absurd ((mk_le_mk_of_subset h).trans hbelow) (not_le.2 hlt)
  -- then all elements of `D` are below `c`, but only countably many degrees are
  have hsub : D ⊆ {a | a ≤ c} := fun d hd =>
    (hC c hcC d (hDC hd)).resolve_left fun h => hc (Set.mem_iUnion.2 ⟨⟨d, hd⟩, h⟩)
  have : #D ≤ ℵ₀ := mk_le_aleph0_iff.2 ((countable_below c).mono hsub).to_subtype
  rw [hD] at this
  exact absurd this (not_le.2 aleph0_lt_aleph_one)

/-- x.logic.degrees.chains.solution. Below each degree there are at most countably many others. A set of
degrees any two of which are comparable has at most `ℵ₁` elements, and there are `2^ℵ₀` degrees
altogether. -/
theorem chains : (∀ d : Degree, {c | c ≤ d}.Countable) ∧
    (∀ C : Set Degree, (∀ a ∈ C, ∀ b ∈ C, a ≤ b ∨ b ≤ a) → #C ≤ ℵ₁) ∧ #Degree = 2 ^ ℵ₀ :=
  ⟨countable_below, fun _ => card_line, card_degree⟩

end Arche.Lessons.Degrees.Chains
