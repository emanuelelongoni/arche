import Mathlib

/-! Certificate of `x.tech.fibres-are-cosets.07.solution`. Written in Cursor, read against the text by two Opus 5.6 readers. -/

namespace Arche.Lessons.EasyPieces.ThreeCarriers

open scoped Pointwise
open MulAction Subgroup Equiv

/-- The fibre of the orbit map `g ↦ g • x` over `g • x` is the left coset `g G_x`. -/
lemma fibre_eq_leftCoset {G X : Type*} [Group G] [MulAction G X] (x : X) (g : G) :
    {h : G | h • x = g • x} = (g : G) • (stabilizer G x : Set G) := by
  ext h
  constructor
  · intro hh
    refine ⟨g⁻¹ * h, ?_, by simp [smul_eq_mul]⟩
    rw [SetLike.mem_coe, mem_stabilizer_iff, mul_smul, hh, inv_smul_smul]
  · rintro ⟨s, hs, rfl⟩
    rw [SetLike.mem_coe, mem_stabilizer_iff] at hs
    simp [mul_smul, hs]

/-- Left multiplication by `g` identifies the stabilizer of `x` with that fibre. -/
def fibreEquiv {G X : Type*} [Group G] [MulAction G X] (x : X) (g : G) :
    stabilizer G x ≃ {h : G // h • x = g • x} where
  toFun s := ⟨g * (s : G), by
    rw [mul_smul, s.prop]⟩
  invFun h := ⟨g⁻¹ * (h : G), by
    rw [mem_stabilizer_iff, mul_smul, h.prop, inv_smul_smul]⟩
  left_inv s := Subtype.ext (by simp)
  right_inv h := Subtype.ext (by simp)

lemma natCard_fibre {G X : Type*} [Group G] [MulAction G X] [Finite G] (x : X) (g : G) :
    Nat.card {h : G // h • x = g • x} = Nat.card (stabilizer G x) :=
  (Nat.card_congr (fibreEquiv x g)).symm

/-- Orbit–stabiliser in the transitive finite case: `|G_x| = |G| / |X|`. -/
lemma natCard_stabilizer_of_pretransitive {G X : Type*} [Group G] [MulAction G X]
    [Finite G] [Finite X] [IsPretransitive G X] (x : X) :
    Nat.card (stabilizer G x) * Nat.card X = Nat.card G := by
  have h := (stabilizer G x).card_mul_index
  rwa [index_stabilizer_of_transitive G x] at h

lemma natCard_stabilizer_eq_four {G X : Type*} [Group G] [MulAction G X]
    [Finite G] [Finite X] [IsPretransitive G X]
    (hG : Nat.card G = 24) (hX : Nat.card X = 6) (x : X) :
    Nat.card (stabilizer G x) = 4 := by
  have h := natCard_stabilizer_of_pretransitive (G := G) x
  rw [hG, hX] at h
  omega

lemma natCard_fibre_eq_four {G X : Type*} [Group G] [MulAction G X]
    [Finite G] [Finite X] [IsPretransitive G X]
    (hG : Nat.card G = 24) (hX : Nat.card X = 6) (x y : X) :
    Nat.card {h : G // h • x = y} = 4 := by
  obtain ⟨g, hg⟩ := exists_smul_eq G x y
  have h := natCard_fibre (G := G) (X := X) x g
  simp only [hg] at h
  exact h.trans (natCard_stabilizer_eq_four (G := G) (X := X) hG hX x)

lemma never_three {G X : Type*} [Group G] [MulAction G X]
    [Finite G] [Finite X] [IsPretransitive G X]
    (hG : Nat.card G = 24) (hX : Nat.card X = 6) (x y : X) (_hxy : x ≠ y) :
    Nat.card {h : G // h • x = y} ≠ 3 := by
  rw [natCard_fibre_eq_four hG hX x y]
  decide

lemma card_S4 : Nat.card (Perm (Fin 4)) = 24 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  decide

lemma card_twoSubsets : Nat.card (Set.powersetCard (Fin 4) 2) = 6 := by
  rw [Set.powersetCard.card, Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

lemma pretransitive_twoSubsets :
    IsPretransitive (Perm (Fin 4)) (Set.powersetCard (Fin 4) 2) :=
  Set.powersetCard.isPretransitive

/-- There is no group of order 24 acting transitively on 6 points with a fibre of size 3;
the fibre is always a coset of a stabilizer of order 4. An action of this kind (order 24,
transitive on 6 points) does exist: `S₄` on the 2-subsets of a 4-set. -/
theorem main :
    (∀ (G X : Type) [Group G] [MulAction G X] [Finite G] [Finite X],
      Nat.card G = 24 → Nat.card X = 6 → IsPretransitive G X →
        (∀ x : X, Nat.card (stabilizer G x) = 4) ∧
        (∀ x y : X, ∃ g : G,
          g • x = y ∧
          {h : G | h • x = y} = (g : G) • (stabilizer G x : Set G) ∧
          Nat.card {h : G // h • x = y} = 4) ∧
        (∀ x y : X, x ≠ y → Nat.card {h : G // h • x = y} ≠ 3)) ∧
    ¬ (∃ (G X : Type) (_ : Group G) (_ : MulAction G X) (_ : Finite G) (_ : Finite X),
        Nat.card G = 24 ∧ Nat.card X = 6 ∧ IsPretransitive G X ∧
          ∃ x y : X, x ≠ y ∧ Nat.card {h : G // h • x = y} = 3) ∧
    Nat.card (Perm (Fin 4)) = 24 ∧
    Nat.card (Set.powersetCard (Fin 4) 2) = 6 ∧
    IsPretransitive (Perm (Fin 4)) (Set.powersetCard (Fin 4) 2) := by
  refine ⟨?no, ?neg, card_S4, card_twoSubsets, pretransitive_twoSubsets⟩
  · intro G X _ _ _ _ hG hX htrans
    refine ⟨natCard_stabilizer_eq_four hG hX, ?fibres, never_three hG hX⟩
    intro x y
    obtain ⟨g, hg⟩ := exists_smul_eq G x y
    refine ⟨g, hg, ?_, natCard_fibre_eq_four hG hX x y⟩
    simpa [hg] using fibre_eq_leftCoset (G := G) (X := X) x g
  · rintro ⟨G, X, _, _, _, _, hG, hX, htrans, x, y, hxy, h3⟩
    exact never_three hG hX x y hxy h3

end Arche.Lessons.EasyPieces.ThreeCarriers
