import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Scalar
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

open Pointwise

namespace Arche.Developments.LagrangeEqualCosets.Check06

/-!
Certificate for the check `dev.grp.cosets.lagrange.equal-cosets.check-06`.

The five lines of the proof of Lagrange's theorem are certified in the keyed order, with
`π = QuotientGroup.mk : G → G ⧸ H`: (1) `π` is onto; (2) the fibre over `π a` is `aH`; (3)
translation `h ↦ ah` is a bijection `H → aH`, so every fibre has `|H|` elements; (4) counting by
uniform fibres gives `|G| = |H| · |range π|`; (5) the range is everything, so
`|G| = |G ⧸ H| · |H|`. Lines 4 and 5 come from a general counting lemma about maps
(`uniform_fibres`), proved here; no Mathlib form of Lagrange's theorem is used.
-/

/-- Counting by uniform fibres: if every fibre over a point of the range has `m` elements, then
the domain has `m * |range f|` elements. -/
theorem uniform_fibres (X Y : Type) [Finite X] (f : X → Y) (m : ℕ)
    (h : ∀ y ∈ Set.range f, Nat.card {x // f x = y} = m) :
    Nat.card X = m * Nat.card (Set.range f) := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have : Finite (Set.range f) :=
    Finite.of_surjective (fun x : X => (⟨f x, x, rfl⟩ : Set.range f))
      (by rintro ⟨y, x, rfl⟩; exact ⟨x, rfl⟩)
  have : Fintype (Set.range f) := Fintype.ofFinite _
  let e : X ≃ Σ y : Set.range f, {x // f x = (y : Y)} :=
    { toFun := fun x => ⟨⟨f x, x, rfl⟩, ⟨x, rfl⟩⟩
      invFun := fun p => p.2.1
      left_inv := fun x => rfl
      right_inv := by
        rintro ⟨⟨y, hy⟩, ⟨x, hx⟩⟩
        have hx' : f x = y := hx
        subst hx'
        rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  rw [Finset.sum_congr rfl (fun (y : Set.range f) _ => h y.1 y.2), Finset.sum_const, smul_eq_mul, mul_comm]
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card]

section Lines

variable {G : Type} [Group G] (H : Subgroup G)

/-- Line 1: the quotient map is onto. -/
theorem line1 : Function.Surjective (QuotientGroup.mk : G → G ⧸ H) :=
  QuotientGroup.mk_surjective

/-- Line 2: `π b = π a` exactly when `b ∈ aH`. -/
theorem line2_iff (a b : G) :
    (QuotientGroup.mk b : G ⧸ H) = QuotientGroup.mk a ↔ b ∈ a • (H : Set G) := by
  rw [QuotientGroup.eq, Set.mem_smul_set_iff_inv_smul_mem]
  constructor
  · intro h
    have := H.inv_mem h
    simpa using this
  · intro h
    have := H.inv_mem h
    simpa using this

/-- Line 2: the fibre over `π a` is `aH`. -/
theorem line2_fibre (a : G) :
    (QuotientGroup.mk : G → G ⧸ H) ⁻¹' {QuotientGroup.mk a} = a • (H : Set G) := by
  ext b
  exact line2_iff H a b

/-- Line 3: translation `h ↦ ah` is a bijection from `H` onto `aH`. -/
theorem line3_bij (a : G) :
    Function.Bijective
      (fun h : H => (⟨a * h, Set.mem_smul_set.mpr ⟨h, h.2, rfl⟩⟩ : ↥(a • (H : Set G)))) := by
  constructor
  · intro x y hxy
    have := congrArg Subtype.val hxy
    exact Subtype.ext (mul_left_cancel this)
  · rintro ⟨b, hb⟩
    obtain ⟨h, hh, rfl⟩ := Set.mem_smul_set.mp hb
    exact ⟨⟨h, hh⟩, rfl⟩

/-- Line 3: each fibre has `|H|` elements. -/
theorem line3_card (a : G) :
    Nat.card ↥((QuotientGroup.mk : G → G ⧸ H) ⁻¹' {QuotientGroup.mk a}) = Nat.card H := by
  rw [line2_fibre H a]
  exact (Nat.card_congr (Equiv.ofBijective _ (line3_bij H a))).symm

/-- Lines 4 and 5 for finite `G`. -/
theorem line4 [Finite G] :
    Nat.card G = Nat.card H * Nat.card (Set.range (QuotientGroup.mk : G → G ⧸ H)) := by
  apply uniform_fibres G (G ⧸ H) QuotientGroup.mk (Nat.card H)
  rintro y ⟨a, rfl⟩
  have := line3_card H a
  rw [← this]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun x => by simp))

theorem line5_range : Set.range (QuotientGroup.mk : G → G ⧸ H) = Set.univ :=
  (line1 H).range_eq

theorem line5 [Finite G] : Nat.card G = Nat.card (G ⧸ H) * Nat.card H := by
  have h4 := line4 H
  rw [line5_range, Nat.card_univ] at h4
  rw [h4, mul_comm]

end Lines

/-- Lines 1 to 3, with no finiteness hypothesis. -/
theorem certificate_no_finiteness (G : Type) [Group G] (H : Subgroup G) :
    Function.Surjective (QuotientGroup.mk : G → G ⧸ H) ∧
    ((∀ a b : G, (QuotientGroup.mk b : G ⧸ H) = QuotientGroup.mk a ↔ b ∈ a • (H : Set G)) ∧
      ∀ a : G, (QuotientGroup.mk : G → G ⧸ H) ⁻¹' {QuotientGroup.mk a} = a • (H : Set G)) ∧
    ((∀ a : G, Function.Bijective
        (fun h : H => (⟨a * h, Set.mem_smul_set.mpr ⟨h, h.2, rfl⟩⟩ : ↥(a • (H : Set G))))) ∧
      ∀ a : G, Nat.card ↥((QuotientGroup.mk : G → G ⧸ H) ⁻¹' {QuotientGroup.mk a})
        = Nat.card H) :=
  ⟨line1 H, ⟨line2_iff H, line2_fibre H⟩, ⟨line3_bij H, line3_card H⟩⟩

/-- The five lines, in the keyed order, for a finite group. -/
theorem certificate (G : Type) [Group G] [Finite G] (H : Subgroup G) :
    Function.Surjective (QuotientGroup.mk : G → G ⧸ H) ∧
    ((∀ a b : G, (QuotientGroup.mk b : G ⧸ H) = QuotientGroup.mk a ↔ b ∈ a • (H : Set G)) ∧
      ∀ a : G, (QuotientGroup.mk : G → G ⧸ H) ⁻¹' {QuotientGroup.mk a} = a • (H : Set G)) ∧
    ((∀ a : G, Function.Bijective
        (fun h : H => (⟨a * h, Set.mem_smul_set.mpr ⟨h, h.2, rfl⟩⟩ : ↥(a • (H : Set G))))) ∧
      ∀ a : G, Nat.card ↥((QuotientGroup.mk : G → G ⧸ H) ⁻¹' {QuotientGroup.mk a})
        = Nat.card H) ∧
    Nat.card G = Nat.card H * Nat.card (Set.range (QuotientGroup.mk : G → G ⧸ H)) ∧
    (Set.range (QuotientGroup.mk : G → G ⧸ H) = Set.univ ∧
      Nat.card G = Nat.card (G ⧸ H) * Nat.card H) :=
  ⟨line1 H, ⟨line2_iff H, line2_fibre H⟩, ⟨line3_bij H, line3_card H⟩, line4 H,
    line5_range H, line5 H⟩

end Arche.Developments.LagrangeEqualCosets.Check06
