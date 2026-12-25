import Arche.Lessons.Catalogue.Actions.SharedA03
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic

/-! Colourings with all colours different, by two proofs, and an element of a transitive group that
fixes no point: three uses of orbit counting and orbit sizes. -/

namespace Arche.Lessons.Catalogue.Actions.DistinctColourings

open MulAction Function

variable (G X K : Type*) [Group G] [MulAction G X]

/-- The colourings that give different points different colours. -/
def Distinct := {f : X → K // Injective f}

/-- The action on them: `(g f)(x) = f (g⁻¹ x)`. -/
instance : MulAction G (Distinct X K) where
  smul g f := ⟨fun x => f.1 (g⁻¹ • x), f.2.comp (MulAction.injective g⁻¹)⟩
  one_smul f := Subtype.ext (funext fun x => by
    change f.1 ((1 : G)⁻¹ • x) = f.1 x
    rw [inv_one, one_smul])
  mul_smul g h f := Subtype.ext (funext fun x => by
    change f.1 ((g * h)⁻¹ • x) = f.1 (h⁻¹ • g⁻¹ • x)
    rw [mul_inv_rev, mul_smul])

/-- The theorem on colourings with all colours different. -/
def Claim : Prop :=
  (∀ (g : G) (f : Distinct X K) (x : X), (g • f).1 x = f.1 (g⁻¹ • x)) ∧
  (∀ (g : G) (f : Distinct X K), g • f = f → g = 1) ∧
  (Nat.card (orbitRel.Quotient G (Distinct X K)) : ℚ) =
    (∏ i ∈ Finset.range (Nat.card X), ((Nat.card K : ℚ) - i)) / Nat.card G ∧
  (Nat.card K = Nat.card X → (∀ f : X → K, Injective f ↔ Bijective f) ∧
    (Nat.card (orbitRel.Quotient G (Distinct X K)) : ℚ) =
      ((Nat.card X).factorial : ℚ) / Nat.card G)

variable {G X K}

/-- An element that fixes an injective colouring fixes every point, so it is the identity. -/
theorem free [FaithfulSMul G X] (g : G) (f : Distinct X K) (h : g • f = f) : g = 1 := by
  have fix (x : X) : g⁻¹ • x = x := f.2 (congrFun (congrArg Subtype.val h) x)
  exact inv_eq_one.mp (FaithfulSMul.eq_of_smul_eq_smul (α := X) fun x => by rw [fix, one_smul])

instance [Finite X] [Finite K] : Finite (Distinct X K) := Subtype.finite

/-- The number of injective colourings. -/
theorem card_distinct [Finite X] [Finite K] :
    Nat.card (Distinct X K) = (Nat.card K).descFactorial (Nat.card X) := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite K
  have e : Distinct X K ≃ (X ↪ K) := Equiv.subtypeInjectiveEquivEmbedding X K
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]

/-- From the count `orbits · |G| = |I|` to the two formulas. -/
theorem formulas [Finite G] [Finite X] [Finite K] [FaithfulSMul G X] (le : Nat.card X ≤ Nat.card K)
    (h : Nat.card (orbitRel.Quotient G (Distinct X K)) * Nat.card G = Nat.card (Distinct X K)) :
    Claim G X K := by
  have pos : (Nat.card G : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [card_distinct] at h
  refine ⟨fun _ _ _ => rfl, free, ?_, fun e => ⟨fun f => ?_, ?_⟩⟩
  · rw [eq_div_iff pos]
    have hq : (Nat.card (orbitRel.Quotient G (Distinct X K)) : ℚ) * Nat.card G =
        ((Nat.card K).descFactorial (Nat.card X) : ℕ) := by exact_mod_cast h
    rw [hq, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Nat.cast_sub ((Finset.mem_range.mp hi).le.trans le)]
  · exact ⟨fun i => (Nat.bijective_iff_injective_and_card f).mpr ⟨i, e.symm⟩, Bijective.injective⟩
  · rw [eq_div_iff pos]
    rw [e, Nat.descFactorial_self] at h
    exact_mod_cast h

/-- Atom: `grp.actions.distinct-colourings.proof-the-action-on-bijections-is-free`.
Proof A: the action is free, so every orbit has `|G|` colourings, and the orbits partition them. -/
theorem by_free_action [Finite G] [Finite X] [Finite K] [FaithfulSMul G X]
    (le : Nat.card X ≤ Nat.card K) : Claim G X K := by
  apply formulas le
  have size (f : Distinct X K) : Nat.card (orbit G f) = Nat.card G := by
    have triv : stabilizer G f = ⊥ := by
      rw [eq_bot_iff]
      intro g hg
      exact Subgroup.mem_bot.mpr (free g f hg)
    have := Nat.card_congr (orbitProdStabilizerEquivGroup G f)
    rwa [Nat.card_prod, triv, Subgroup.card_bot, mul_one] at this
  have := Fintype.ofFinite (orbitRel.Quotient G (Distinct X K))
  rw [Nat.card_congr (selfEquivSigmaOrbits G (Distinct X K)), Nat.card_sigma,
    Finset.sum_congr rfl fun ω _ => size ω.out]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

/-- Atom: `grp.actions.distinct-colourings.proof-only-the-identity-fixes-one`.
Proof B: orbit counting, where the identity fixes all injective colourings and no other element
fixes one. -/
theorem by_averaging [Finite G] [Finite X] [Finite K] [FaithfulSMul G X]
    (le : Nat.card X ≤ Nat.card K) : Claim G X K := by
  classical
  apply formulas le
  have := Fintype.ofFinite G
  rw [← SharedA03.orbit_counting, Finset.sum_eq_single (1 : G)]
  · refine Nat.card_congr (Equiv.subtypeUnivEquiv fun f => ?_)
    exact one_smul G f
  · intro g _ hg
    -- `g` moves a point, so `g⁻¹` does, and an injective colouring sees it
    have : IsEmpty (fixedBy (Distinct X K) g) := by
      constructor
      rintro ⟨f, hf⟩
      obtain ⟨x, hx⟩ : ∃ x : X, g⁻¹ • x ≠ x := by
        by_contra! all
        exact hg (inv_eq_one.mp
          (FaithfulSMul.eq_of_smul_eq_smul (α := X) fun x => by rw [all, one_smul]))
      exact hx (f.2 (congrFun (congrArg Subtype.val hf) x))
    exact Nat.card_of_isEmpty
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Atom: `grp.actions.derangement-exists.proof-average-one-and-the-identity-fixes-more`.
A finite group that acts transitively on a set with at least two elements has an element that fixes
no point: the average number of fixed points is `1` and the identity fixes more. -/
theorem derangement_exists {G X : Type*} [Group G] [MulAction G X] [Finite G] [IsPretransitive G X]
    [Nontrivial X] : ∃ g : G, ∀ x : X, g • x ≠ x := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨p⟩ : Nonempty X := inferInstance
  have : Finite X := Finite.of_surjective (fun g : G => g • p) (exists_smul_eq G p)
  have one : Nat.card (orbitRel.Quotient G X) = 1 := by
    have := (pretransitive_iff_subsingleton_quotient G X).mp inferInstance
    have : Nonempty (orbitRel.Quotient G X) := ⟨Quotient.mk'' p⟩
    exact Nat.card_unique
  have total := SharedA03.orbit_counting G X
  rw [one, one_mul] at total
  by_contra! h
  have each (g : G) : 1 ≤ Nat.card (fixedBy X g) := by
    obtain ⟨x, hx⟩ := h g
    have : Nonempty (fixedBy X g) := ⟨⟨x, hx⟩⟩
    exact Nat.card_pos
  have all : Nat.card (fixedBy X (1 : G)) = Nat.card X :=
    Nat.card_congr (Equiv.subtypeUnivEquiv fun x => one_smul G x)
  have two : 1 < Nat.card (fixedBy X (1 : G)) := by
    rw [all]
    exact Finite.one_lt_card
  have more : ∑ _g : G, 1 < ∑ g : G, Nat.card (fixedBy X g) :=
    Finset.sum_lt_sum (fun g _ => each g) ⟨1, Finset.mem_univ _, two⟩
  rw [total, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    Nat.card_eq_fintype_card] at more
  exact lt_irrefl _ more

end Arche.Lessons.Catalogue.Actions.DistinctColourings
