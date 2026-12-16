import Arche.Lessons.FiniteTowers
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Divisors

/-! Roman IV 11.1. Start with the actual field, specified only by its size. -/

noncomputable section
namespace Arche.Subfields
open Arche.FiniteTowers

variable (E : Type*) [Field E] [Fintype E] {p n : ℕ} [Fact p.Prime]

/-- Every subfield contains the same multiples of 1. -/
theorem primeBase (h : Fintype.card E = p ^ n) :
    CharP E p ∧ (∃ i : ZMod p →+* E, ∀ S : Subfield E, i.fieldRange ≤ S) ∧
    (∀ S : Subfield E, ∃ d : ℕ, 0 < d ∧ Nat.card S = p ^ d) := by
  let : CharP E p := charP_of_card_eq_prime_pow h
  let := ZMod.algebra E p
  refine ⟨inferInstance, ⟨algebraMap (ZMod p) E, ?_⟩, ?_⟩
  · rintro S _ ⟨x, rfl⟩
    obtain ⟨m, rfl⟩ := ZMod.natCast_zmod_surjective x
    rw [map_natCast]
    exact natCast_mem S m
  · intro S
    let : CharP S p := S.subtype.charP S.subtype.injective p
    let := ZMod.algebra S p
    refine ⟨Module.finrank (ZMod p) S, Module.finrank_pos, ?_⟩
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), ← Fintype.card_eq_nat_card, ZMod.card]

/-- Compare the images of *all* subfields under one embedding, then pull
each allowed fixed field back into the original E. -/
theorem classification (hn : 0 < n) (h : Fintype.card E = p ^ n) :
    Function.Injective (fun d : ℕ ↦ p ^ d) ∧
    Function.Injective (fun S : Subfield E ↦ Nat.card S) ∧
    (∀ S : Subfield E, ∃ d ∈ n.divisors, Nat.card S = p ^ d) ∧
    (∀ d ∈ n.divisors, ∃! S : Subfield E, Nat.card S = p ^ d) ∧
    (∀ (S T : Subfield E) (a b : ℕ), 0 < a → 0 < b →
      Nat.card S = p ^ a → Nat.card T = p ^ b → (S ≤ T ↔ a ∣ b)) := by
  obtain ⟨hc, _, size⟩ := primeBase E h
  let := ZMod.algebra E p
  let Ω := AlgebraicClosure (ZMod p)
  let f : E →+* Ω := (IsAlgClosed.lift : E →ₐ[ZMod p] Ω).toRingHom
  have mapped (S : Subfield E) : Nat.card (S.map f) = Nat.card S := by
    have e := Nat.card_congr (f.comp S.subtype).rangeRestrictFieldEquiv.toEquiv
    rw [← RingHom.map_fieldRange, Subfield.fieldRange_subtype] at e
    exact e.symm
  have image (S : Subfield E) {d : ℕ} (hd : 0 < d) (hs : Nat.card S = p ^ d) :
      S.map f = (K (ZMod p) Ω d).toSubfield :=
    uniqueSubfield (ZMod p) Ω hd _ (by rw [mapped, ZMod.card, hs])
  have ambient : f.fieldRange = (K (ZMod p) Ω n).toSubfield := by
    apply uniqueSubfield (ZMod p) Ω hn
    rw [← Nat.card_congr f.rangeRestrictFieldEquiv.toEquiv, ← Fintype.card_eq_nat_card,
      ZMod.card, h]
  have inject : Function.Injective (fun S : Subfield E ↦ Nat.card S) := by
    intro S T eq
    obtain ⟨d, hd, hs⟩ := size S
    apply Subfield.map_injective f
    exact (image S hd hs).trans (image T hd (eq.symm.trans hs)).symm
  refine ⟨Nat.pow_right_injective (Fact.out : p.Prime).one_lt, inject, ?_, ?_, ?_⟩
  · intro S
    obtain ⟨d, hd, hs⟩ := size S
    refine ⟨d, Nat.mem_divisors.mpr ⟨?_, hn.ne'⟩, hs⟩
    have le : S.map f ≤ f.fieldRange := by rw [← Subfield.map_top, Subfield.map_le_map_iff]; exact le_top
    rw [image S hd hs, ambient] at le
    exact (inclusionTest (ZMod p) Ω hd hn).mp le
  · intro d hd
    have dvd := Nat.dvd_of_mem_divisors hd
    have pos := Nat.pos_of_dvd_of_pos dvd hn
    let L := (K (ZMod p) Ω d).toSubfield
    have le : L ≤ f.fieldRange := by
      rw [ambient]
      exact (inclusionTest (ZMod p) Ω pos hn).mpr dvd
    have pulled : Nat.card (L.comap f) = p ^ d := by
      rw [← mapped, Subfield.map_comap_eq_self le]
      change Nat.card (K (ZMod p) Ω d) = _
      rw [stageCard (ZMod p) Ω pos, ZMod.card]
    exact ⟨_, pulled, fun S hs ↦ inject (hs.trans pulled.symm)⟩
  · intro S T a b ha hb hs ht
    rw [← Subfield.map_le_map_iff f, image S ha hs, image T hb ht]
    exact inclusionTest (ZMod p) Ω ha hb

/-- Spell out a filtered list of degrees, prove the orders give a bijection,
and only then count the surviving subfields. -/
theorem listOrders (hn : 0 < n) (h : Fintype.card E = p ^ n) (A : Set (Subfield E))
    (D L : Finset ℕ) (k : ℕ)
    (test : ∀ (S : Subfield E) (d : ℕ), d ∈ n.divisors → Nat.card S = p ^ d →
      (S ∈ A ↔ d ∈ D))
    (allowed : D ⊆ n.divisors) (orders : D.image (fun d ↦ p ^ d) = L)
    (count : L.card = k) :
    A.ncard = k ∧ Set.BijOn (fun S : Subfield E ↦ Nat.card S) A L := by
  obtain ⟨_, inj, degree, realise, _⟩ := classification E hn h
  have bij : Set.BijOn (fun S : Subfield E ↦ Nat.card S) A L := by
    refine ⟨?_, inj.injOn, ?_⟩
    · intro S hs
      obtain ⟨d, hd, he⟩ := degree S
      rw [← orders]
      exact Finset.mem_image.mpr ⟨d, (test S d hd he).mp hs, he.symm⟩
    · intro r hr
      rw [← orders] at hr
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨S, he, _⟩ := realise d (allowed hd)
      exact ⟨S, (test S d (allowed hd) he).mpr hd, he⟩
  exact ⟨by rw [bij.ncard_eq, Set.ncard_coe_finset, count], bij⟩

theorem allOrders (hn : 0 < n) (h : Fintype.card E = p ^ n)
    (D L : Finset ℕ) (k : ℕ) (divs : n.divisors = D)
    (orders : D.image (fun d ↦ p ^ d) = L) (count : L.card = k) :
    Nat.card (Subfield E) = k ∧ Set.BijOn (fun S : Subfield E ↦ Nat.card S) Set.univ L := by
  rw [← Set.ncard_univ]
  subst D
  exact listOrders E hn h Set.univ _ _ k (fun _ _ hd _ ↦ iff_of_true (Set.mem_univ _) hd)
    (Finset.Subset.refl _) orders count

theorem both (T : Type*) [Field T] [Fintype T]
    (h : Fintype.card E = 1024) (k : Fintype.card T = 729) :
    (Nat.card (Subfield E) = 4 ∧ Set.BijOn (fun S : Subfield E ↦ Nat.card S)
      Set.univ ({2, 4, 32, 1024} : Finset ℕ)) ∧
    (Nat.card (Subfield T) = 4 ∧ Set.BijOn (fun S : Subfield T ↦ Nat.card S)
      Set.univ ({3, 9, 27, 729} : Finset ℕ)) := by
  have h₂ : Fintype.card E = 2 ^ 10 := h
  have h₃ : Fintype.card T = 3 ^ 6 := k
  exact ⟨allOrders E (by decide) h₂ {1, 2, 5, 10} _ _ (by decide) (by decide) (by decide),
    allOrders T (by decide) h₃ {1, 2, 3, 6} _ _ (by decide) (by decide) (by decide)⟩

/-- In the first given field, precompose inclusion with the nontrivial
automorphism of the quadratic subfield. -/
theorem duplicate (h : Fintype.card E = 1024) :
    ∃ S : Subfield E, Nat.card S = 4 ∧ ∃ f g : S →+* E,
      (∀ x, f x = (x : E)) ∧ (∀ x, g x = (x : E) ^ 2) ∧ f ≠ g ∧
      f.fieldRange = S ∧ g.fieldRange = S := by
  have he : Fintype.card E = 2 ^ 10 := h
  obtain ⟨_, _, _, realise, _⟩ := classification E (by decide) he
  obtain ⟨S, hs, _⟩ := realise 2 (by decide)
  let : CharP E 2 := (primeBase E he).1
  let : CharP S 2 := S.subtype.charP S.subtype.injective 2
  let := ZMod.algebra S 2
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) S
  have period : orderOf φ = 2 := by
    rw [FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic]
    apply Nat.pow_right_injective (by decide : 1 < 2)
    have hz : Nat.card (ZMod 2) = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), hz] at hs
    exact hs
  refine ⟨S, hs, S.subtype, S.subtype.comp φ.toRingEquiv.toRingHom,
    fun _ ↦ rfl, ?_, ?_, Subfield.fieldRange_subtype _, ?_⟩
  · intro x
    change S.subtype (φ x) = _
    rw [show φ x = x ^ 2 by simp only [φ, FiniteField.coe_frobeniusAlgEquivOfAlgebraic,
      ZMod.card], map_pow]
    rfl
  · intro eq
    have same : φ = 1 := by
      ext x
      exact (DFunLike.congr_fun eq x).symm
    rw [same, orderOf_one] at period
    contradiction
  · have full : φ.toRingEquiv.toRingHom.fieldRange = ⊤ :=
      RingHom.fieldRange_eq_top_iff.mpr φ.surjective
    rw [← RingHom.map_fieldRange, full,
      Subfield.map_top, Subfield.fieldRange_subtype]

/-- Keep degrees over 𝔽₂, even for the second count. -/
theorem changeBase (h : Fintype.card E = 4096) (B : Subfield E) (hb : Nat.card B = 4) :
    (Nat.card (Subfield E) = 6 ∧ Set.BijOn (fun S : Subfield E ↦ Nat.card S)
      Set.univ ({2, 4, 8, 16, 64, 4096} : Finset ℕ)) ∧
    ({S : Subfield E | B ≤ S}.ncard = 4 ∧ Set.BijOn (fun S : Subfield E ↦ Nat.card S)
      {S | B ≤ S} ({4, 16, 64, 4096} : Finset ℕ)) ∧
    (∃ S : Subfield E, Nat.card S = 8 ∧ Nat.card B < Nat.card S ∧ ¬ B ≤ S) := by
  have he : Fintype.card E = 2 ^ 12 := h
  obtain ⟨_, _, _, realise, incl⟩ := classification E (by decide) he
  refine ⟨allOrders E (by decide) he {1, 2, 3, 4, 6, 12} _ _ (by decide) (by decide)
    (by decide), ?_, ?_⟩
  · have keep : {d ∈ (12 : ℕ).divisors | 2 ∣ d} = {2, 4, 6, 12} := by decide
    apply listOrders E (by decide) he _ {2, 4, 6, 12} _ _ _ (by decide) (by decide) (by decide)
    intro S d hd hs
    have pos := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (by decide)
    rw [Set.mem_ofPred, incl B S 2 d (by decide) pos hb hs, ← keep, Finset.mem_filter,
      and_iff_right hd]
  · obtain ⟨S, hs, _⟩ := realise 3 (by decide)
    refine ⟨S, hs, by rw [hb, hs]; decide, ?_⟩
    rw [incl B S 2 3 (by decide) (by decide) hb hs]
    decide
end Arche.Subfields
