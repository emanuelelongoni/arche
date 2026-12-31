import Mathlib

namespace Trial

open Equiv Equiv.Perm Subgroup
open scoped Pointwise

/-- \(S_5\) as permutations of \(\{0,1,2,3,4\}\). -/
abbrev S5 := Perm (Fin 5)

/-- Source \((1\,2\,3)(4\,5)\), 0-indexed. -/
abbrev src : S5 := c[0, 1, 2] * c[3, 4]

/-- Target \((1\,4\,2)(3\,5)\), 0-indexed. -/
abbrev tgt : S5 := c[0, 3, 1] * c[2, 4]

/-- Listed conjugators in the example's order, 0-indexed:
\((2\,4\,3)\), \((2\,4\,5\,3)\), \((1\,4\,3)\), \((1\,4\,5\,3)\),
\((1\,2)(3\,4)\), \((1\,2)(3\,4\,5)\). -/
abbrev listed : Finset S5 :=
  {c[1, 3, 2], c[1, 3, 4, 2], c[0, 3, 2], c[0, 3, 4, 2],
    c[0, 1] * c[2, 3], c[0, 1] * c[2, 3, 4]}

/-- First listed conjugator \((2\,4\,3)\). -/
abbrev σ0 : S5 := c[1, 3, 2]

lemma commute_iff_conj_eq {G : Type*} [Group G] {x y : G} :
    Commute x y ↔ x * y * x⁻¹ = y := by
  constructor
  · exact Commute.mul_inv_cancel
  · intro h
    refine commute_iff_eq.mpr ?_
    simpa [mul_assoc] using congrArg (· * x) h

/-- In any group, the solutions of \(\sigma a \sigma^{-1} = g a g^{-1}\)
are the left coset \(g\,C_G(a)\). -/
theorem conjugators_eq_leftCoset {G : Type*} [Group G] (a g : G) :
    {σ : G | σ * a * σ⁻¹ = g * a * g⁻¹} = g • (centralizer {a} : Set G) := by
  ext σ
  simp only [mem_leftCoset_iff, SetLike.mem_coe, mem_centralizer_singleton_iff]
  rw [commute_iff_conj_eq]
  constructor
  · intro h
    calc
      (g⁻¹ * σ) * a * (g⁻¹ * σ)⁻¹ = g⁻¹ * (σ * a * σ⁻¹) * g := by group
      _ = g⁻¹ * (g * a * g⁻¹) * g := by rw [h]
      _ = a := by group
  · intro h
    calc
      σ * a * σ⁻¹ = g * ((g⁻¹ * σ) * a * (g⁻¹ * σ)⁻¹) * g⁻¹ := by group
      _ = g * a * g⁻¹ := by rw [h]

theorem main :
    (∀ σ ∈ listed, σ * src * σ⁻¹ = tgt) ∧
    listed.card = 6 ∧
    (∀ σ : S5, σ * src * σ⁻¹ = tgt ↔ σ ∈ listed) ∧
    Nat.card (centralizer {src}) = 6 ∧
    {σ : S5 | σ * src * σ⁻¹ = tgt} = σ0 • (centralizer {src} : Set S5) := by
  sorry

end Trial
