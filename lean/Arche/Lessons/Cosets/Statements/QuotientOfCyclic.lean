import Mathlib
import Arche.Lessons.Cosets.QuotientGroup

namespace Arche.Lessons.Cosets.Statements.QuotientOfCyclic

open Arche.Lessons.Cosets.QuotientGroup (quotientCyclicGenerator powersInCyclicSubgroupByExponent quotientOrderOfCyclicGeneratorByLeastPower cyclicQuotientCardFromGenerator finiteCyclicQuotientByLeastExponent infiniteCyclicQuotientByLeastExponent integerQuotientResidueRepresentative integerQuotientGeneratedByOne integerQuotientOrderAndZeroModel integerQuotientByZero)

open Subgroup

variable {G : Type*} [Group G]

private theorem quotientOrderByPowerMembership (N : Subgroup G) [N.Normal] (g : G) :
    (∀ m : ℕ, orderOf (g : G ⧸ N) ∣ m ↔ g ^ m ∈ N) ∧
    (∀ k : ℕ, 0 < k → (orderOf (g : G ⧸ N) = k ↔
      g ^ k ∈ N ∧ ∀ j : ℕ, j < k → 0 < j → g ^ j ∉ N)) := by
  have pow_iff (m : ℕ) : (g : G ⧸ N) ^ m = 1 ↔ g ^ m ∈ N := by
    rw [← QuotientGroup.mk_pow]
    exact QuotientGroup.eq_one_iff _
  refine ⟨fun m => orderOf_dvd_iff_pow_eq_one.trans (pow_iff m), ?_⟩
  intro k hk
  rw [orderOf_eq_iff hk, pow_iff k]
  exact and_congr_right fun _ => forall_congr' fun j =>
    forall_congr' fun _ => forall_congr' fun _ => not_congr (pow_iff j)

private theorem quotientGeneratedByCosetsOfGenerators (N : Subgroup G) [N.Normal]
    (S : Set G) (generates : closure S = ⊤) :
    closure (QuotientGroup.mk' N '' S) = ⊤ := by
  rw [← MonoidHom.map_closure, generates, ← MonoidHom.range_eq_map]
  exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective N)

/-- Source: grp.cosets.quotient-of-cyclic. -/
theorem quotientOfCyclic :
    (∀ n : ℕ, 0 < n →
      let Q := ℤ ⧸ AddSubgroup.zmultiples (n : ℤ)
      let coset := QuotientAddGroup.mk' (AddSubgroup.zmultiples (n : ℤ))
      Nat.card Q = n ∧ AddSubgroup.zmultiples (coset 1) = ⊤ ∧
      (∃ e : Q ≃+ ZMod n, ∀ a : ℤ, e (coset a) = (a : ZMod n)) ∧
      Function.Bijective (fun k : Fin n => coset (k.val : ℤ)) ∧
      (∀ a b : Fin n, coset (a.val : ℤ) + coset (b.val : ℤ) =
        coset (((a.val + b.val) % n : ℕ) : ℤ))) ∧
    (∃ e : ℤ ≃+ (ℤ ⧸ AddSubgroup.zmultiples (0 : ℤ)),
      ∀ a : ℤ, e a = (a : ℤ ⧸ AddSubgroup.zmultiples (0 : ℤ))) ∧
    (∀ {G : Type*} [Group G] (g : G), zpowers g = ⊤ → ∀ (_hG : Finite G) (d : ℕ), d ∣ Nat.card G →
      let m := Nat.card G / d
      let K := zpowers (g ^ m)
      ∃ normal : K.Normal,
        letI := normal
        Nat.card K = d ∧ (∀ H : Subgroup G, Nat.card H = d → H = K) ∧
        Nat.card (G ⧸ K) = m ∧ zpowers (g : G ⧸ K) = ⊤) ∧
    (∀ {G : Type*} [Group G] (g : G), zpowers g = ⊤ → Infinite G → ∀ m : ℕ, 0 < m →
      let K := zpowers (g ^ m)
      ∃ normal : K.Normal,
        letI := normal
        Nat.card (G ⧸ K) = m ∧ zpowers (g : G ⧸ K) = ⊤) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn Q coset
    let : NeZero n := ⟨hn.ne'⟩
    let e := Int.quotientZMultiplesNatEquivZMod n
    refine ⟨(integerQuotientOrderAndZeroModel n).2, integerQuotientGeneratedByOne n,
      ⟨e, integerQuotientResidueRepresentative n⟩, ⟨?_, ?_⟩, ?_⟩
    · intro a b same
      apply Fin.ext
      have hs := congrArg (ZMod.val ∘ e) same
      change ((a.val : ℤ) : ZMod n).val = ((b.val : ℤ) : ZMod n).val at hs
      simpa only [Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using hs
    · intro x
      refine ⟨⟨(e x).val, ZMod.val_lt _⟩, e.injective ?_⟩
      change (((e x).val : ℤ) : ZMod n) = e x
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    · intro a b
      apply e.injective
      rw [map_add]
      change ((a.val : ℤ) : ZMod n) + ((b.val : ℤ) : ZMod n) =
        ((((a.val + b.val) % n : ℕ) : ℤ) : ZMod n)
      simp [Nat.cast_add]
  · refine ⟨integerQuotientByZero.symm, fun a => ?_⟩
    apply integerQuotientByZero.injective
    rw [AddEquiv.apply_symm_apply]
    rfl
  · intro G _ g gen finite d hd m K
    let := finite
    let : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, gen⟩
    let : CommGroup G := IsCyclic.commGroup
    obtain ⟨hK, unique, genQ, _, cardQ⟩ := finiteCyclicQuotientByLeastExponent g gen d hd
    exact ⟨inferInstance, hK, unique, cardQ, genQ⟩
  · intro G _ g gen infinite m hm K
    let := infinite
    let : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, gen⟩
    let : CommGroup G := IsCyclic.commGroup
    have order : orderOf g = 0 := (orderOf_eq_card_of_zpowers_eq_top gen).trans Nat.card_eq_zero_of_infinite
    obtain ⟨genQ, _, cardQ⟩ := infiniteCyclicQuotientByLeastExponent g gen order hm
    exact ⟨inferInstance, cardQ, genQ⟩

end Arche.Lessons.Cosets.Statements.QuotientOfCyclic
