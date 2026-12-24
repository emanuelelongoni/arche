import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Scalar
import Mathlib.Algebra.Group.Pointwise.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card

set_option autoImplicit false

open Pointwise

namespace Arche.Developments.LagrangeEqualCosets.Check04

/-!
Certificate for the check `dev.grp.cosets.lagrange.equal-cosets.check-04`.

For a non-empty finite subset `S` of a group `G` (not assumed to be a subgroup), every left
translate `g • S` has as many elements as `S` and every element of `G` lies in some translate.
Two translates sharing an element need not be equal and `|S|` need not divide `|G|`: the
counterexample is `S = {0, 1, 2}` in `ZMod 4`, and its multiplicative copy in
`Multiplicative (ZMod 4)`. Cardinality is stated with `Set.ncard`. Since `Set.ncard` is `0` on infinite sets, the first
conjunct of `certificate` also gives, for arbitrary `S`, a bijection `↥S ≃ ↥(g • S)` (finite or
not), namely `x ↦ g * x`.
-/

/-- The translate of any subset `S` is in bijection with `S` via `x ↦ g * x`. -/
theorem translate_equiv {G : Type} [Group G] (S : Set G) (g : G) :
    Nonempty (↥S ≃ ↥(g • S)) :=
  ⟨(Equiv.Set.image (fun x : G => g * x) S (mul_right_injective g)).trans
    (Equiv.subtypeEquivRight (fun y => by
      rw [Set.mem_smul_set]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩))⟩

/-- Option (A): translates have the same size, and finiteness is preserved. -/
theorem translate_ncard {G : Type} [Group G] (S : Set G) (g : G) :
    (g • S).ncard = S.ncard := Set.ncard_smul_set g S

theorem translate_finite {G : Type} [Group G] (S : Set G) (hS : S.Finite) (g : G) :
    (g • S).Finite := hS.smul_set

/-- Option (B): every element lies in a translate of a non-empty `S`. -/
theorem mem_some_translate {G : Type} [Group G] (S : Set G) (hS : S.Nonempty) (x : G) :
    ∃ g : G, x ∈ g • S := by
  obtain ⟨s, hs⟩ := hS
  exact ⟨x * s⁻¹, ⟨s, hs, by simp⟩⟩

/-- The set `{0, 1, 2}` in `ZMod 4`. -/
def S : Set (ZMod 4) := {0, 1, 2}

theorem S_nonempty : S.Nonempty := ⟨0, by simp [S]⟩

theorem S_finite : S.Finite := by simp [S]

theorem S_ncard : S.ncard = 3 := by
  have : S = ((({0, 1, 2} : Finset (ZMod 4))) : Set (ZMod 4)) := by simp [S]
  rw [this, Set.ncard_coe_finset]; decide

theorem translate_one : (1 : ZMod 4) +ᵥ S = {1, 2, 3} := by
  ext x
  simp only [S, Set.mem_vadd_set, Set.mem_insert_iff, Set.mem_singleton_iff, vadd_eq_add]
  revert x; decide

theorem translate_zero : (0 : ZMod 4) +ᵥ S = S := by
  simp

theorem translates_meet : (((0 : ZMod 4) +ᵥ S) ∩ ((1 : ZMod 4) +ᵥ S)).Nonempty := by
  rw [translate_one, translate_zero]
  exact ⟨1, by simp [S]⟩

theorem translates_ne : (0 : ZMod 4) +ᵥ S ≠ (1 : ZMod 4) +ᵥ S := by
  rw [translate_one, translate_zero]
  intro h
  have : (3 : ZMod 4) ∈ S := by rw [h]; simp
  revert this; simp [S]; decide

theorem card_zmod4 : Nat.card (ZMod 4) = 4 := by simp

theorem not_dvd : ¬ (S.ncard ∣ Nat.card (ZMod 4)) := by
  rw [S_ncard, card_zmod4]; decide

/-- Multiplicative copy of `S`. -/
def S' : Set (Multiplicative (ZMod 4)) := Multiplicative.ofAdd '' S

theorem S'_nonempty : S'.Nonempty := S_nonempty.image _

theorem S'_finite : S'.Finite := S_finite.image _

theorem S'_ncard : S'.ncard = 3 := by
  rw [S', Set.ncard_image_of_injective _ Multiplicative.ofAdd.injective, S_ncard]

theorem C_false :
    ¬ ∀ (G : Type) [Group G] (S : Set G), S.Nonempty → S.Finite → ∀ g g' : G,
      (g • S ∩ g' • S).Nonempty → g • S = g' • S := by
  intro h
  have key := h (Multiplicative (ZMod 4)) S' S'_nonempty S'_finite
    (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 1) (by
      obtain ⟨x, hx⟩ := translates_meet
      refine ⟨Multiplicative.ofAdd x, ?_, ?_⟩
      · obtain ⟨hx1, _⟩ := hx
        obtain ⟨s, hs, rfl⟩ := hx1
        exact ⟨Multiplicative.ofAdd s, ⟨s, hs, rfl⟩, rfl⟩
      · obtain ⟨_, hx2⟩ := hx
        obtain ⟨s, hs, rfl⟩ := hx2
        exact ⟨Multiplicative.ofAdd s, ⟨s, hs, rfl⟩, rfl⟩)
  have h0 : (Multiplicative.ofAdd (0 : ZMod 4)) ∈ (Multiplicative.ofAdd (0 : ZMod 4)) • S' :=
    ⟨Multiplicative.ofAdd 0, ⟨0, by simp [S], rfl⟩, rfl⟩
  rw [key] at h0
  obtain ⟨_, ⟨s, hs, rfl⟩, e⟩ := h0
  have e' : (1 : ZMod 4) + s = 0 := e
  have hs3 : s = 3 := by
    clear e hs; revert e'; revert s; decide
  rw [hs3] at hs
  revert hs; simp [S]; decide

theorem D_false :
    ¬ ∀ (G : Type) [Group G] [Finite G] (S : Set G), S.Nonempty → S.Finite →
      S.ncard ∣ Nat.card G := by
  intro h
  have : Finite (Multiplicative (ZMod 4)) := Finite.of_equiv (ZMod 4) Multiplicative.ofAdd
  have key := h (Multiplicative (ZMod 4)) S' S'_nonempty S'_finite
  rw [S'_ncard] at key
  have hc : Nat.card (Multiplicative (ZMod 4)) = 4 := by
    exact (Nat.card_congr Multiplicative.toAdd).trans card_zmod4
  rw [hc] at key
  revert key; decide

/-- The certificate for check 04. -/
theorem certificate :
    (∀ (G : Type) [Group G] (S : Set G) (g : G), Nonempty (↥S ≃ ↥(g • S))) ∧
    (∀ (G : Type) [Group G] (S : Set G) (g : G), (g • S).ncard = S.ncard) ∧
    (∀ (G : Type) [Group G] (S : Set G), S.Finite → ∀ g : G, (g • S).Finite) ∧
    (∀ (G : Type) [Group G] (S : Set G), S.Nonempty → ∀ x : G, ∃ g : G, x ∈ g • S) ∧
    (S.Nonempty ∧ S.Finite ∧ S.ncard = 3) ∧
    ((1 : ZMod 4) +ᵥ S = {1, 2, 3}) ∧
    ((((0 : ZMod 4) +ᵥ S) ∩ ((1 : ZMod 4) +ᵥ S)).Nonempty) ∧
    ((0 : ZMod 4) +ᵥ S ≠ (1 : ZMod 4) +ᵥ S) ∧
    Nat.card (ZMod 4) = 4 ∧
    (¬ (S.ncard ∣ Nat.card (ZMod 4))) ∧
    (¬ ∀ (G : Type) [Group G] (S : Set G), S.Nonempty → S.Finite → ∀ g g' : G,
      (g • S ∩ g' • S).Nonempty → g • S = g' • S) ∧
    (¬ ∀ (G : Type) [Group G] [Finite G] (S : Set G), S.Nonempty → S.Finite →
      S.ncard ∣ Nat.card G) :=
  ⟨fun _ _ S g => translate_equiv S g, fun _ _ S g => translate_ncard S g, fun _ _ S hS g => translate_finite S hS g,
   fun _ _ S hS x => mem_some_translate S hS x, ⟨S_nonempty, S_finite, S_ncard⟩,
   translate_one, translates_meet, translates_ne, card_zmod4, not_dvd, C_false, D_false⟩

end Arche.Developments.LagrangeEqualCosets.Check04
