import Arche.Lessons.Astra.ClaimsDevGrpActionsDecompositionIntoOrbitsPieces1.Transitive
import Arche.Lessons.Astra.ClaimsDevGrpActionsDecompositionIntoOrbitsPieces1.Shared

namespace Arche.Lessons.Astra.ClaimsDevGrpActionsDecompositionIntoOrbitsPieces1.Symmetric
open Arche.Drills.Items.PiecesOfActions MulAction

universe u v
lemma totals (X : Type*) [MulAction S3 X] [Finite X] (g : S3) :
    fixed X g = orbitsOfSize S3 X 1 +
      orbitsOfSize S3 X 2 * (if g^3 = 1 then 2 else 0) +
      orbitsOfSize S3 X 3 * (if g = 1 then 3 else if g^2 = 1 then 1 else 0) +
      orbitsOfSize S3 X 6 * (if g = 1 then 6 else 0) := by
  classical
  have : Finite (Orbits S3 X) := Quotient.finite _
  let := Fintype.ofFinite (Orbits S3 X)
  rw [Shared.total]
  have h (ω : Orbits S3 X) := by
    have : Nonempty ω.orbit := Set.nonempty_coe_sort.mpr ω.nonempty_orbit
    exact Transitive.marks ω.orbit g
  simp only [h, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
    smul_eq_mul, mul_one, orbitsOfSize, Nat.card_eq_fintype_card, Fintype.card_subtype]
  by_cases hg : g = 1 <;> by_cases hc : g^3 = 1 <;> simp [hg,hc]

def claim.{a,b} : Prop :=
  ∀ (X : Type a) (Y : Type b) [MulAction S3 X] [MulAction S3 Y] [Finite X] [Finite Y],
    (∀ g : S3, fixed X g = fixed Y g) ↔ ∃ t : ℤ,
      (orbitsOfSize S3 Y 1 : ℤ) = orbitsOfSize S3 X 1 - 2*t ∧
      (orbitsOfSize S3 Y 6 : ℤ) = orbitsOfSize S3 X 6 - t ∧
      (orbitsOfSize S3 Y 2 : ℤ) = orbitsOfSize S3 X 2 + t ∧
      (orbitsOfSize S3 Y 3 : ℤ) = orbitsOfSize S3 X 3 + 2*t

theorem certificate : claim.{u,v} := by
  intro X Y _ _ _ _
  simp only [totals X, totals Y]
  constructor
  · intro h
    obtain ⟨s,hs,hs2,hs3⟩ : ∃ s : S3, s ≠ 1 ∧ s^2 = 1 ∧ s^3 ≠ 1 := by decide
    obtain ⟨r,hr,hr2,hr3⟩ : ∃ r : S3, r ≠ 1 ∧ r^2 ≠ 1 ∧ r^3 = 1 := by decide
    have e := h 1
    have a := h s
    have b := h r
    simp [hs,hs2,hs3,hr,hr2,hr3] at e a b
    exact ⟨(orbitsOfSize S3 X 6 : ℤ) - orbitsOfSize S3 Y 6, by omega⟩
  · rintro ⟨t,h1,h6,h2,h3⟩ g
    have cases : ∀ s : S3, s = 1 ∨ (s ≠ 1 ∧ s^2 = 1 ∧ s^3 ≠ 1) ∨
        (s ≠ 1 ∧ s^2 ≠ 1 ∧ s^3 = 1) := by decide
    rcases cases g with rfl | ⟨a,b,c⟩ | ⟨a,b,c⟩
    · simp; omega
    · simp [a,b,c]; omega
    · simp [a,b,c]; omega

end Arche.Lessons.Astra.ClaimsDevGrpActionsDecompositionIntoOrbitsPieces1.Symmetric
