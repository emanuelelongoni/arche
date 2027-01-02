import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic

/-! # Counting with the cosets of a normaliser, and inside one -/

namespace Arche.Lessons.Catalogue.Actions.NormaliserCosets

open Subgroup MulAction

variable {G : Type*} [Group G]

/-- The conjugate `a H a⁻¹`. -/
abbrev conj (H : Subgroup G) (a : G) : Subgroup G := H.map (MulAut.conj a).toMonoidHom

lemma conj_conj (H : Subgroup G) (a b : G) : conj (conj H b) a = conj H (a * b) := by
  rw [conj, conj, conj, map_map, map_mul]; rfl

lemma conj_one (H : Subgroup G) : conj H 1 = H := by
  ext x; simp [conj, mem_map]

lemma mem_normalizer_iff_conj {H : Subgroup G} {g : G} :
    g ∈ normalizer (H : Set G) ↔ conj H g = H := mem_normalizer_iff_map_conj_eq

/-- Two elements conjugate `H` to the same subgroup exactly when they name one coset of the
normaliser. -/
lemma conj_eq_iff (H : Subgroup G) (a b : G) :
    conj H a = conj H b ↔ (a : G ⧸ normalizer (H : Set G)) = b := by
  rw [eq_comm (a := (a : G ⧸ normalizer (H : Set G))), QuotientGroup.eq, mem_normalizer_iff_conj, ← conj_conj]
  constructor
  · intro h
    rw [h, conj_conj, inv_mul_cancel, conj_one]
  · intro h
    have h' := congrArg (fun K => conj K b) h
    simpa only [conj_conj, mul_inv_cancel_left] using h'

/-- Atom: `grp.actions.number-of-conjugates.proof-cosets-of-the-normaliser-directly`.
For any subgroup `H` of any group, `a N(H) ↦ a H a⁻¹` is a well-defined bijection from the left
cosets of the normaliser to the conjugates of `H`, so the number of conjugates is the index of the
normaliser. -/
theorem conjugatesCount (H : Subgroup G) :
    (∃ ψ : G ⧸ normalizer (H : Set G) → {K : Subgroup G // ∃ a : G, K = conj H a},
      (∀ a : G, (ψ (a : G ⧸ normalizer (H : Set G))).1 = conj H a) ∧ Function.Bijective ψ) ∧
    Nat.card {K : Subgroup G // ∃ a : G, K = conj H a} = (normalizer (H : Set G)).index := by
  let ψ : G ⧸ normalizer (H : Set G) → {K : Subgroup G // ∃ a : G, K = conj H a} :=
    Quotient.lift (fun a => ⟨conj H a, a, rfl⟩) fun a b h =>
      Subtype.ext ((conj_eq_iff H a b).mpr (Quotient.sound h))
  have bij : Function.Bijective ψ := by
    constructor
    · intro x y
      induction x using QuotientGroup.induction_on with | H a => ?_
      induction y using QuotientGroup.induction_on with | H b => ?_
      intro h
      exact (conj_eq_iff H a b).mp (congrArg Subtype.val h)
    · rintro ⟨_, a, rfl⟩
      exact ⟨(a : G ⧸ _), rfl⟩
  exact ⟨⟨ψ, fun _ => rfl, bij⟩, (Nat.card_congr (Equiv.ofBijective ψ bij)).symm⟩

/-- The coset `gH` is fixed by `H` exactly when `g` normalises the finite subgroup `H`. -/
lemma fixed_iff (H : Subgroup G) [Finite H] (g : G) :
    (g : G ⧸ H) ∈ fixedPoints H (G ⧸ H) ↔ g ∈ normalizer (H : Set G) := by
  have fixed : (g : G ⧸ H) ∈ fixedPoints H (G ⧸ H) ↔ conj H g⁻¹ ≤ H := by
    rw [mem_fixedPoints]
    constructor
    · rintro h _ ⟨x, hx, rfl⟩
      have e : (g : G ⧸ H) = ((x * g : G) : G ⧸ H) := (h ⟨x, hx⟩).symm
      simpa [mul_assoc] using QuotientGroup.eq.mp e
    · intro h x
      have m : g⁻¹ * x * g ∈ H := h ⟨x, x.2, by simp⟩
      exact (QuotientGroup.eq.mpr (by simpa [mul_assoc] using m) :
        (g : G ⧸ H) = ((x * g : G) : G ⧸ H)).symm
  have card : Nat.card H ≤ Nat.card (conj H g⁻¹) :=
    (Nat.card_congr (H.equivMapOfInjective _ (MulAut.conj g⁻¹).injective).toEquiv).le
  rw [fixed, ← inv_mem_iff, mem_normalizer_iff_conj]
  exact ⟨fun h => eq_of_le_of_card_ge h card, le_of_eq⟩

/-- The fixed cosets are the cosets of `H` in its normaliser. -/
lemma card_fixed (H : Subgroup G) [Finite H] :
    Nat.card (fixedPoints H (G ⧸ H)) = (H.subgroupOf (normalizer (H : Set G))).index := by
  let ι : normalizer (H : Set G) ⧸ H.subgroupOf (normalizer (H : Set G)) →
      fixedPoints H (G ⧸ H) :=
    Quotient.lift (fun g => ⟨((g : G) : G ⧸ H), (fixed_iff H g).mpr g.2⟩) fun a b h =>
      Subtype.ext (QuotientGroup.eq.mpr (by
        have m := QuotientGroup.leftRel_apply.mp h
        simpa [mem_subgroupOf] using m))
  refine (Nat.card_congr (Equiv.ofBijective ι ⟨?_, ?_⟩)).symm
  · intro x y
    induction x using QuotientGroup.induction_on with | H a => ?_
    induction y using QuotientGroup.induction_on with | H b => ?_
    intro h
    have e : ((a : G) : G ⧸ H) = ((b : G) : G ⧸ H) := congrArg Subtype.val h
    refine QuotientGroup.eq.mpr ?_
    simpa [mem_subgroupOf] using QuotientGroup.eq.mp e
  · rintro ⟨x, hx⟩
    induction x using QuotientGroup.induction_on with | H g => ?_
    exact ⟨((⟨g, (fixed_iff H g).mp hx⟩ : normalizer (H : Set G)) : _ ⧸ _), rfl⟩

/-- Atom: `grp.actions.p-subgroup-normaliser-congruence.proof-fixed-cosets`.
Let `H` be a subgroup of order `p ^ m` in a finite group `G`. Then `[N(H) : H] ≡ [G : H]` modulo `p`;
if `p` divides `[G : H]`, it divides `[N(H) : H]`, and `N(H)` is strictly larger than `H`. -/
theorem normaliserCongruence [Finite G] {p m : ℕ} (hp : p.Prime) (H : Subgroup G)
    (card : Nat.card H = p ^ m) :
    (H.subgroupOf (normalizer (H : Set G))).index ≡ H.index [MOD p] ∧
    (p ∣ H.index → p ∣ (H.subgroupOf (normalizer (H : Set G))).index ∧
      H < normalizer (H : Set G)) := by
  have := Fact.mk hp
  have cong : (H.subgroupOf (normalizer (H : Set G))).index ≡ H.index [MOD p] := by
    rw [← card_fixed]
    exact ((IsPGroup.of_card card).card_modEq_card_fixedPoints (G ⧸ H)).symm
  refine ⟨cong, fun h => ?_⟩
  have d := (cong.dvd_iff dvd_rfl).mpr h
  refine ⟨d, lt_of_le_of_ne le_normalizer fun e => ?_⟩
  have one : (H.subgroupOf (normalizer (H : Set G))).index = 1 := by
    rw [index_eq_one, subgroupOf_eq_top]
    exact e.ge
  rw [one] at d
  exact hp.one_lt.ne' (Nat.dvd_one.mp d)

end Arche.Lessons.Catalogue.Actions.NormaliserCosets
