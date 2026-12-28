import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.QuotientGroup.Basic

set_option autoImplicit false

namespace Arche.Developments.TwoSmallClocks.Claim6

/-!
Certificate for the claim `m6` of `dev.mod.sequences.sections.two-small-clocks`, stated in the section
"Clocks in general": in the group of all rearrangements of three things the rotations have a section,
and still the group is not the group of the pairs.

The three things are `0, 1, 2`, and `S₃` is `Equiv.Perm (Fin 3)`.
-/

open Equiv

/-- The part `A` of `S₃`: the rearrangements of sign `1`. The certificate shows that they are the three
rotations. -/
abbrev A : Subgroup (Perm (Fin 3)) := (Perm.sign : Perm (Fin 3) →* ℤˣ).ker

/-- The exchange of two different things gives a homomorphic section of the sign. -/
theorem exists_section (i j : Fin 3) (h : i ≠ j) :
    ∃ s : ℤˣ →* Perm (Fin 3), s (-1) = swap i j ∧ ∀ u, Perm.sign (s u) = u := by
  have mul : ∀ i j : Fin 3, ∀ u v : ℤˣ, (if u * v = 1 then 1 else swap i j) =
      (if u = 1 then 1 else swap i j) * (if v = 1 then 1 else swap i j) := by decide
  refine ⟨MonoidHom.mk' (fun u => if u = 1 then 1 else swap i j) (mul i j), ?_, ?_⟩
  · exact (by decide : ∀ i j : Fin 3, (if (-1 : ℤˣ) = 1 then 1 else swap i j) = swap i j) i j
  · exact (by decide : ∀ i j : Fin 3, i ≠ j → ∀ u : ℤˣ,
      Perm.sign (if u = 1 then 1 else swap i j) = u) i j h

/-- The claim `m6`. -/
theorem certificate :
    -- `A` consists of the three rotations `x ↦ x + k`, and it is a normal subgroup
    (∀ σ : Perm (Fin 3), σ ∈ A ↔ ∃ k : Fin 3, ∀ x, σ x = x + k) ∧ Nat.card A = 3 ∧ A.Normal ∧
    -- each exchange of two things gives a section: a homomorphism `s` from the quotient by `A` back
    -- to `S₃`, with `s c` in the class `c`, whose values are the identity and the exchange
    (∀ i j : Fin 3, i ≠ j → ∃ s : Perm (Fin 3) ⧸ A →* Perm (Fin 3),
      (∀ c, (s c : Perm (Fin 3) ⧸ A) = c) ∧ Set.range s = {1, swap i j}) ∧
    -- `S₃` is not commutative, and the group of the pairs from `A` and the quotient is
    (∃ σ τ : Perm (Fin 3), σ * τ ≠ τ * σ) ∧
    (∀ p q : A × (Perm (Fin 3) ⧸ A), p * q = q * p) ∧
    -- so the two groups are not isomorphic
    IsEmpty (Perm (Fin 3) ≃* A × (Perm (Fin 3) ⧸ A)) := by
  have noncomm : ∃ σ τ : Perm (Fin 3), σ * τ ≠ τ * σ := by decide
  have commA : ∀ a b : A, a * b = b * a := by
    have : ∀ a b : Perm (Fin 3), Perm.sign a = 1 → Perm.sign b = 1 → a * b = b * a := by decide
    exact fun a b => Subtype.ext (this a b a.2 b.2)
  let e : Perm (Fin 3) ⧸ A →* ℤˣ := QuotientGroup.kerLift Perm.sign
  have he : Function.Injective e := QuotientGroup.kerLift_injective _
  have pairs : ∀ p q : A × (Perm (Fin 3) ⧸ A), p * q = q * p := fun p q =>
    Prod.ext (commA _ _) (he (by simp only [Prod.snd_mul, map_mul, mul_comm]))
  refine ⟨?_, ?_, inferInstance, fun i j h => ?_, noncomm, pairs, ⟨fun f => ?_⟩⟩
  · have : ∀ σ : Perm (Fin 3), Perm.sign σ = 1 ↔ ∃ k : Fin 3, ∀ x, σ x = x + k := by decide
    exact this
  · have : Fintype.card {σ : Perm (Fin 3) // Perm.sign σ = 1} = 3 := by decide
    exact (Nat.card_eq_fintype_card (α := {σ : Perm (Fin 3) // Perm.sign σ = 1})).trans this
  · obtain ⟨s, hs, sec⟩ := exists_section i j h
    refine ⟨s.comp e, fun c => he (sec (e c)), Set.ext fun σ => ⟨?_, ?_⟩⟩
    · rintro ⟨c, rfl⟩
      rcases Int.units_eq_one_or (e c) with h1 | h1
      · exact Or.inl (by simp [h1])
      · exact Or.inr (by simp [h1, hs])
    · rintro (rfl | rfl)
      · exact ⟨1, map_one _⟩
      · refine ⟨(swap i j : Perm (Fin 3)), ?_⟩
        change s (Perm.sign (swap i j)) = _
        rw [Perm.sign_swap h, hs]
  · obtain ⟨σ, τ, h⟩ := noncomm
    exact h (f.injective (by rw [map_mul, map_mul, pairs]))

end Arche.Developments.TwoSmallClocks.Claim6
