import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic
import Arche.Lessons.GroupProofs.Cosets.QuotientsByCentreAndCyclic

/-!
# Normal subgroups without rivals, and subgroups of a cyclic normal subgroup

A subgroup that is alone with its order, its index or its isomorphism type is normal. Every subgroup of a
cyclic normal subgroup is normal: once because conjugation acts on the cyclic group as a power map, once
because a subgroup of a cyclic group is determined by its order and its index.
-/

namespace Arche.Lessons.GroupProofs.Cosets.NormalByUniqueness

open Subgroup
open Arche.Lessons.GroupProofs.Cosets.QuotientsByCentreAndCyclic (zpow_mem_zpowers_pow eq_zpowers_of_card)

/-! ## A subgroup without rivals -/

section Rivals

variable {G : Type*} [Group G]

/-- The conjugate `g H g⁻¹`. -/
def conjugate (g : G) (H : Subgroup G) : Subgroup G := H.map (MulAut.conj g).toMonoidHom

/-- Conjugation is an isomorphism from `H` onto its conjugate. -/
noncomputable def equivConjugate (g : G) (H : Subgroup G) : H ≃* conjugate g H :=
  H.equivMapOfInjective _ (MulAut.conj g).injective

/-- Conjugation carries the left cosets of `H` to the left cosets of its conjugate. -/
def cosetsConjugate (g : G) (H : Subgroup G) : G ⧸ H ≃ G ⧸ conjugate g H :=
  Quotient.congr (MulAut.conj g).toEquiv fun a b => by
    change QuotientGroup.leftRel H a b ↔
      QuotientGroup.leftRel (conjugate g H) (MulAut.conj g a) (MulAut.conj g b)
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, ← map_inv, ← map_mul]
    exact (mem_map_iff_mem (f := (MulAut.conj g).toMonoidHom) (MulAut.conj g).injective).symm

theorem normal_of_conjugate_eq {H : Subgroup G} (h : ∀ g : G, conjugate g H = H) : H.Normal where
  conj_mem x hx g := by
    have : g * x * g⁻¹ ∈ conjugate g H := ⟨x, hx, rfl⟩
    rwa [h g] at this

/-- `grp.cosets.unique-subgroup-of-its-order-normal.proof-conjugate-has-the-same-order`. The conjugate has
the same order, index and isomorphism type as `H`, so under each hypothesis it is `H`. -/
theorem normal_without_rivals (H : Subgroup G) :
    ((∀ K : Subgroup G, Nonempty (K ≃ H) → K = H) → H.Normal) ∧
    ((∀ K : Subgroup G, Nonempty (G ⧸ K ≃ G ⧸ H) → K = H) → H.Normal) ∧
    ((∀ K : Subgroup G, Nonempty (K ≃* H) → K = H) → H.Normal) :=
  ⟨fun h => normal_of_conjugate_eq fun g => h _ ⟨(equivConjugate g H).symm.toEquiv⟩,
    fun h => normal_of_conjugate_eq fun g => h _ ⟨(cosetsConjugate g H).symm⟩,
    fun h => normal_of_conjugate_eq fun g => h _ ⟨(equivConjugate g H).symm⟩⟩

end Rivals

/-! ## Subgroups of a cyclic normal subgroup -/

/-- The claim: every subgroup of a cyclic normal subgroup, finite or infinite, is normal in the group. -/
def SubgroupsOfNormalCyclic (G : Type*) [Group G] : Prop :=
  ∀ C : Subgroup G, C.Normal → IsCyclic C → ∀ H : Subgroup G, H ≤ C → H.Normal

/-- `grp.cosets.subgroup-of-normal-cyclic.proof-conjugate-the-generator`. If `g c g⁻¹ = c ^ k` and
`H = ⟨c ^ d⟩`, then conjugation by `g` takes `(c ^ d) ^ t` to `(c ^ d) ^ (k t)`. -/
theorem normal_by_power_map (G : Type*) [Group G] : SubgroupsOfNormalCyclic G := by
  intro C hC cyc H hH
  obtain ⟨c, rfl⟩ := (C.isCyclic_iff_exists_zpowers_eq).mp cyc
  have cycH : IsCyclic H := isCyclic_of_le hH
  obtain ⟨x, rfl⟩ := (H.isCyclic_iff_exists_zpowers_eq).mp cycH
  obtain ⟨d, rfl⟩ := mem_zpowers_iff.mp (hH (mem_zpowers x))
  refine ⟨fun h hh g => ?_⟩
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (hC.conj_mem c (mem_zpowers c) g)
  obtain ⟨t, rfl⟩ := mem_zpowers_iff.mp hh
  refine mem_zpowers_iff.mpr ⟨k * t, ?_⟩
  calc (c ^ d) ^ (k * t) = (c ^ k) ^ (d * t) := by rw [← zpow_mul, ← zpow_mul]; congr 1; ring
    _ = (g * c * g⁻¹) ^ (d * t) := by rw [hk]
    _ = g * (c ^ d) ^ t * g⁻¹ := by rw [conj_zpow, zpow_mul]

section Cyclic

variable {A : Type*} [Group A]

/-- In an infinite cyclic group `⟨c⟩`, the subgroup `⟨c ^ d⟩` with `d ≥ 1` has exactly the `d` cosets of
`c ^ i` for `0 ≤ i < d`, by division with remainder. -/
theorem index_zpowers_pow [Infinite A] {c : A} (hc : zpowers c = ⊤) {d : ℕ} (hd : 0 < d) :
    (zpowers (c ^ d)).index = d := by
  have h0 : orderOf c = 0 := by rw [orderOf_eq_card_of_zpowers_eq_top hc, Nat.card_eq_zero_of_infinite]
  have same (i j : ℤ) :
      ((c ^ i : A) : A ⧸ zpowers (c ^ d)) = ((c ^ j : A) : A ⧸ zpowers (c ^ d)) ↔ (d : ℤ) ∣ j - i := by
    rw [QuotientGroup.eq, ← zpow_neg, ← zpow_add, zpow_mem_zpowers_pow (h0 ▸ dvd_zero d), neg_add_eq_sub]
  have bij : Function.Bijective fun i : Fin d => ((c ^ (i.val : ℤ) : A) : A ⧸ zpowers (c ^ d)) := by
    constructor
    · intro i j h
      obtain ⟨k, hk⟩ := (same _ _).mp h
      have hi := i.isLt
      have hj := j.isLt
      have hk0 : k = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · nlinarith
        · nlinarith
      rw [hk0, mul_zero] at hk
      exact Fin.ext (by omega)
    · intro q
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp (hc ▸ mem_top a)
      have h0 : 0 ≤ k % d := Int.emod_nonneg _ (by omega)
      have h1 : k % d < d := Int.emod_lt_of_pos _ (by omega)
      refine ⟨⟨(k % d).toNat, by omega⟩, ?_⟩
      change ((c ^ (((k % d).toNat : ℕ) : ℤ) : A) : A ⧸ zpowers (c ^ d)) = _
      rw [Int.toNat_of_nonneg h0, same]
      exact Int.dvd_self_sub_emod
  exact (Nat.card_eq_of_bijective _ bij).symm.trans (Nat.card_fin d)

/-- A subgroup of a cyclic group is `⟨c ^ d⟩` for some `d ≥ 0`. -/
theorem eq_zpowers_pow {c : A} (hc : zpowers c = ⊤) (H : Subgroup A) : ∃ d : ℕ, H = zpowers (c ^ d) := by
  obtain ⟨d, hd⟩ := exists_zpowers_eq_of_zpowers_eq_top hc H
  rcases Int.eq_nat_or_neg d with ⟨n, rfl | rfl⟩
  · exact ⟨n, by rw [← hd, zpow_natCast]⟩
  · exact ⟨n, by rw [← hd, zpow_neg, zpow_natCast, zpowers_inv]⟩

/-- Two subgroups of a cyclic group with the same order and the same index are equal. In the finite case the
order suffices; in the infinite case the index `d` determines `⟨c ^ d⟩`, except for the trivial subgroup, the
only one of order `1`. -/
theorem eq_of_card_of_index (hA : IsCyclic A) {H K : Subgroup A} (card : Nat.card H = Nat.card K)
    (index : H.index = K.index) : H = K := by
  obtain ⟨c, hc⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hA
  rcases finite_or_infinite A with _ | _
  · rw [eq_zpowers_of_card hc H, eq_zpowers_of_card hc K, card]
  · obtain ⟨d, rfl⟩ := eq_zpowers_pow hc H
    obtain ⟨e, rfl⟩ := eq_zpowers_pow hc K
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [pow_zero, zpowers_one_eq_bot, card_bot] at card
      rw [pow_zero, zpowers_one_eq_bot, card_eq_one.mp card.symm]
    · rcases Nat.eq_zero_or_pos e with rfl | he
      · rw [pow_zero, zpowers_one_eq_bot, card_bot] at card
        rw [pow_zero, zpowers_one_eq_bot, card_eq_one.mp card]
      · rw [index_zpowers_pow hc hd, index_zpowers_pow hc he] at index
        rw [index]

end Cyclic

/-- `grp.cosets.subgroup-of-normal-cyclic.proof-unique-subgroup-of-its-order`. Conjugation by `g` restricts
to an automorphism of `C`; it carries `H` to a subgroup of `C` of the same order and the same index in `C`,
which is therefore `H`. -/
theorem normal_by_unique_order_and_index (G : Type*) [Group G] : SubgroupsOfNormalCyclic G := by
  intro C hC cyc H hH
  refine ⟨fun h hh g => ?_⟩
  let φ : C ≃* C := MulAut.conjNormal g
  have fixed : (H.subgroupOf C).map φ.toMonoidHom = H.subgroupOf C :=
    eq_of_card_of_index cyc
      (Nat.card_congr ((H.subgroupOf C).equivMapOfInjective _ φ.injective).toEquiv).symm
      (index_map_equiv _ φ)
  have : φ ⟨h, hH hh⟩ ∈ (H.subgroupOf C).map φ.toMonoidHom := ⟨⟨h, hH hh⟩, hh, rfl⟩
  rw [fixed, mem_subgroupOf] at this
  simpa [φ] using this

end Arche.Lessons.GroupProofs.Cosets.NormalByUniqueness
