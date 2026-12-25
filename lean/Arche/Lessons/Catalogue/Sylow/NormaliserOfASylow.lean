import Arche.Lessons.Sylow.ConjugateAndCounted
import Mathlib.Tactic

/-! What the normaliser of a Sylow subgroup contains, and the subgroups above it. -/

namespace Arche.Lessons.Catalogue.Sylow.NormaliserOfASylow

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

/-- Part 1 from part 3: the image of a `p`-subgroup in `N/S` has an order dividing two coprime
numbers. -/
lemma trivialImage (S : Sylow p G)
    (prime_to : ¬ p ∣ S.relIndex (normalizer (S : Set G))) (T : Subgroup G) (hT : IsPGroup p T)
    (hN : T ≤ normalizer (S : Set G)) : T ≤ S.toSubgroup := by
  let N := normalizer (S : Set G)
  let D : Subgroup N := S.toSubgroup.subgroupOf N
  have normal : D.Normal := normal_in_normalizer
  let π := QuotientGroup.mk' D
  let T' : Subgroup N := T.subgroupOf N
  have hT' : IsPGroup p T' :=
    hT.comap_of_injective N.subtype N.subtype_injective
  obtain ⟨k, hk⟩ := hT'.exists_card_eq
  -- the order of the image divides the order of `T` and the order of `N/S`
  have one : Nat.card (T'.map π) ∣ p ^ k := hk ▸ card_map_dvd T' π
  have two : Nat.card (T'.map π) ∣ S.relIndex N := card_subgroup_dvd_card (T'.map π)
  have coprime : (p ^ k).Coprime (S.relIndex N) :=
    ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr prime_to).pow_left k
  have trivial : T'.map π = ⊥ :=
    eq_bot_of_card_eq _ (Nat.eq_one_of_dvd_coprimes coprime one two)
  have inside : T' ≤ D := by
    have := (map_eq_bot_iff T').mp trivial
    rwa [QuotientGroup.ker_mk'] at this
  exact fun x hx => inside (show (⟨x, hN hx⟩ : N) ∈ T' from hx)

/-- Atom: `grp.sylow.normaliser-p-elements.proof-no-p-part-in-the-quotient`. -/
theorem quotientPrimeToP (S : Sylow p G) :
    (∀ T : Subgroup G, IsPGroup p T → T ≤ normalizer (S : Set G) → T ≤ S.toSubgroup) ∧
    (∀ x ∈ normalizer (S : Set G), ∀ k : ℕ, orderOf x = p ^ k → x ∈ S) ∧
    (¬ p ∣ S.relIndex (normalizer (S : Set G))) ∧
    (∀ R : Sylow p G, R.toSubgroup ≤ normalizer (S : Set G) → R = S) ∧
    (∀ R : Sylow p (normalizer (S : Set G)), R = S.subtype le_normalizer) := by
  -- part 3, by Cauchy in the quotient and the preimage of a subgroup of order `p`
  have three := (Arche.Lessons.Sylow.ConjugateAndCounted.normaliser S).2.2.1
  have inside := trivialImage S three
  refine ⟨inside, fun x hx k hk => ?_, three, fun R hR => ?_, fun R => ?_⟩
  · exact inside (zpowers x) (IsPGroup.of_card ((Nat.card_zpowers x).trans hk))
      (zpowers_le.mpr hx) (mem_zpowers x)
  · exact Sylow.ext (R.maximal_isPGroup.eq_of_ge S.isPGroup (inside _ R.isPGroup hR)).symm
  · have h := inside _ (R.isPGroup.map (normalizer (S : Set G)).subtype) (map_subtype_le _)
    have le : R.toSubgroup ≤ (S.subtype le_normalizer).toSubgroup := fun x hx => h ⟨x, hx, rfl⟩
    exact Sylow.ext (R.maximal_isPGroup.eq_of_ge (S.subtype le_normalizer).isPGroup le).symm

omit [Finite G] hp in
/-- The remark after (b), read off (b). -/
lemma remark (P : Sylow p G)
    (b : ∀ H : Subgroup G, normalizer (P : Set G) ≤ H → normalizer (H : Set G) = H) :
    (∀ H : Subgroup G, normalizer (P : Set G) ≤ H → H.Normal → H = ⊤) ∧
    ((normalizer (P : Set G)).Normal → P.toSubgroup.Normal) := by
  have a : ∀ H : Subgroup G, normalizer (P : Set G) ≤ H → H.Normal → H = ⊤ := fun H h n =>
    (b H h).symm.trans (normalizer_eq_top_iff.mpr n)
  exact ⟨a, fun n => normalizer_eq_top_iff.mp (a _ le_rfl n)⟩

/-- Atom: `grp.sylow.normaliser-self-normalising.proof-frattini`. -/
theorem selfNormalisingByFrattini (P : Sylow p G) :
    normalizer (normalizer (P : Set G) : Set G) = normalizer (P : Set G) ∧
    (∀ H : Subgroup G, normalizer (P : Set G) ≤ H → normalizer (H : Set G) = H) ∧
    (∀ H : Subgroup G, normalizer (P : Set G) ≤ H → H.Normal → H = ⊤) ∧
    ((normalizer (P : Set G)).Normal → P.toSubgroup.Normal) := by
  have b : ∀ H : Subgroup G, normalizer (P : Set G) ≤ H → normalizer (H : Set G) = H := by
    intro H hH
    refine le_antisymm ?_ le_normalizer
    let L := normalizer (H : Set G)
    have PH : P.toSubgroup ≤ H := le_normalizer.trans hH
    have PL : P.toSubgroup ≤ L := PH.trans le_normalizer
    let H' : Subgroup L := H.subgroupOf L
    have : H'.Normal := normal_in_normalizer
    let P' : Sylow p L := P.subtype PL
    -- the Frattini argument in `L`
    have frattini : normalizer (P' : Set L) ⊔ H' = ⊤ :=
      P'.normalizer_sup_eq_top' fun x hx => PH hx
    -- what normalises `P` in `L` lies in `H` already
    have small : normalizer (P' : Set L) ≤ H' := by
      intro x hx
      apply hH
      intro y
      constructor
      · intro hy
        exact (hx ⟨y, PL hy⟩).mp hy
      · intro hy
        have yL : y ∈ L := by
          have := L.mul_mem (L.mul_mem (L.inv_mem x.2) (PL hy)) x.2
          simpa [mul_assoc] using this
        exact (hx ⟨y, yL⟩).mpr hy
    rw [sup_eq_right.mpr small] at frattini
    exact fun x hx => (frattini ▸ mem_top (⟨x, hx⟩ : L) : (⟨x, hx⟩ : L) ∈ H')
  exact ⟨b _ le_rfl, b, remark P b⟩

/-- Atom: `grp.sylow.normaliser-self-normalising.proof-unique-sylow-of-its-normaliser`. -/
theorem selfNormalisingByUniqueness (P : Sylow p G) :
    normalizer (normalizer (P : Set G) : Set G) = normalizer (P : Set G) ∧
    (∀ H : Subgroup G, normalizer (P : Set G) ≤ H → normalizer (H : Set G) = H) ∧
    (∀ H : Subgroup G, normalizer (P : Set G) ≤ H → H.Normal → H = ⊤) ∧
    ((normalizer (P : Set G)).Normal → P.toSubgroup.Normal) := by
  -- an element that normalises `H ≥ P` carries `P` into `H`
  have carried : ∀ H : Subgroup G, P.toSubgroup ≤ H → ∀ g ∈ normalizer (H : Set G),
      (g • P).toSubgroup ≤ H := by
    intro H hP g hg x hx
    rw [Sylow.coe_subgroup_smul] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact (hg y).mp (hP hy)
  have a : normalizer (normalizer (P : Set G) : Set G) = normalizer (P : Set G) := by
    refine le_antisymm (fun g hg => ?_) le_normalizer
    exact Sylow.smul_eq_iff_mem_normalizer.mp
      ((Arche.Lessons.Sylow.ConjugateAndCounted.normaliser P).2.2.2.1 (g • P)
        (carried _ le_normalizer g hg))
  have b : ∀ H : Subgroup G, normalizer (P : Set G) ≤ H → normalizer (H : Set G) = H := by
    intro H hH
    refine le_antisymm (fun g hg => ?_) le_normalizer
    have PH : P.toSubgroup ≤ H := le_normalizer.trans hH
    have gPH := carried H PH g hg
    -- conjugacy in `H`
    obtain ⟨h, hh⟩ := Arche.Lessons.Sylow.ConjugateAndCounted.conjugacy
      (P.subtype PH) ((g • P).subtype gPH)
    rw [Sylow.smul_subtype PH h] at hh
    have same : g • P = (h : G) • P := Sylow.subtype_injective hh
    have n : (h : G)⁻¹ * g ∈ normalizer (P : Set G) := by
      apply Sylow.smul_eq_iff_mem_normalizer.mp
      rw [mul_smul, same, inv_smul_smul]
    simpa using H.mul_mem h.2 (hH n)
  exact ⟨a, b, remark P b⟩

end Arche.Lessons.Catalogue.Sylow.NormaliserOfASylow
