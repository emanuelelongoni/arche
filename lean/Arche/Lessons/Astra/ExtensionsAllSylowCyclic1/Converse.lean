import Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Shared
open Filter Topology
namespace Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Converse
open Arche.Lessons.Astra.FreeWordsAndRelations1.Shared
open Subgroup
variable {G : Type*} [Group G] [Finite G]
open Shared
open scoped commutatorElement
variable {m n : ℕ} [NeZero m] [NeZero n] {r : ℤ} {a b : G}

omit [Finite G] in
lemma normal (h : Fits m n r a b) (k : ℤ) : (zpowers (a ^ k)).Normal := by
  constructor
  intro x hx g
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨⟨u,v⟩,rfl⟩ := ((iff_forms h.1).mp h).2 g
  simp only [form,← conj_zpow]
  have e : a ^ u.val * b ^ v.val * a * (a ^ u.val * b ^ v.val)⁻¹ = a ^ (r ^ v.val) := by
    rw [mul_inv_rev,← mul_assoc, mul_assoc (a ^ u.val),mul_assoc (a ^ u.val),
      conjugate h.1,← zpow_natCast,← zpow_add,mul_inv_eq_iff_eq_mul,← zpow_add,add_comm]
  rw [e]
  exact ⟨r ^ v.val * i,by simp only [← zpow_mul]; ring_nf⟩

omit [Finite G] in
lemma derived (h : Fits m n r a b) : commutator G = zpowers (a ^ (r-1)) := by
  let L := zpowers (a ^ (r-1))
  have : L.Normal := normal h _
  have E : ⁅b,a⁆ = a ^ (r-1) := by rw [commutatorElement_def,h.1.act,zpow_sub,zpow_one]
  rw [commutator_def]
  apply le_antisymm
  · let f := QuotientGroup.mk' L
    have C : Commute (f b) (f a) := by
      apply commutatorElement_eq_one_iff_commute.mp
      rw [← map_commutatorElement,E]
      exact (QuotientGroup.eq_one_iff _).mpr (mem_zpowers _)
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    obtain ⟨i,rfl⟩ := ((iff_forms h.1).mp h).2 x
    obtain ⟨j,rfl⟩ := ((iff_forms h.1).mp h).2 y
    apply (QuotientGroup.eq_one_iff (N := L) _).mp
    change f _ = 1
    rw [map_commutatorElement,commutatorElement_eq_one_iff_commute]
    simp only [form,map_mul,map_pow]
    exact (((Commute.refl _).pow_pow _ _).mul_right (C.symm.pow_pow _ _)).mul_left
      ((C.pow_pow _ _).mul_right ((Commute.refl _).pow_pow _ _))
  · rw [zpowers_le,← E]
    exact Subgroup.commutator_mem_commutator (mem_top _) (mem_top _)

lemma fromIndex {p : ℕ} [hp : Fact p.Prime] (P : Sylow p G) (A : Subgroup G)
    [IsCyclic A] (ha : ¬ p ∣ A.index) : IsCyclic P := by
  let Q : Sylow p A := default
  have nd : ¬ p ∣ (Q.toSubgroup.map A.subtype).index := by
    rw [index_map_subtype]
    exact hp.out.not_dvd_mul Q.not_dvd_index ha
  let S := (Q.isPGroup.map A.subtype).toSylow nd
  have : IsCyclic S := isCyclic_of_surjective _ (A.subtype.subgroupMap_surjective Q)
  exact isCyclic_of_surjective _ (S.equiv P).surjective

lemma two (A B : Subgroup G) [IsCyclic A] [IsCyclic B] (c : IsComplement' A B)
    (cop : Nat.Coprime (Nat.card A) (Nat.card B)) : IsZGroup G := by
  constructor
  intro p hp P
  have := Fact.mk hp
  by_cases h : p ∣ Nat.card A
  · apply fromIndex P A
    rw [c.symm.index_eq_card]
    exact fun e => hp.not_dvd_one (cop ▸ Nat.dvd_gcd h e : p ∣ 1)
  · apply fromIndex P B
    rwa [c.index_eq_card]

lemma basic (v : Valid m n r) (h : Fits m n r a b) :
    commutator G = zpowers a ∧ Nat.card (commutator G) = m ∧
      (commutator G).index = n ∧ IsZGroup G := by
  have oa := (model h).2.1
  have ca := (Nat.card_zpowers a).trans oa
  have cb := (Nat.card_zpowers b).trans (model h).2.2.1
  have cp : Nat.Coprime (Nat.card (zpowers a)) (Nat.card (zpowers b)) := by
    rw [ca,cb]; exact v.cop
  have C := isComplement'_of_coprime (H := zpowers a) (K := zpowers b)
    (by rw [ca,cb,h.2.2]) cp
  have eq : commutator G = zpowers a := by
    rw [derived h]
    apply eq_of_le_of_card_ge (zpowers_le_of_mem (zpow_mem (mem_zpowers a) _))
    have g : Nat.gcd m (r-1).natAbs = 1 := by simpa [Int.gcd] using v.free
    rw [ca,Nat.card_zpowers,orderOf_zpow,oa,g,Nat.div_one]
  rw [eq]
  exact ⟨rfl,ca,C.symm.index_eq_card.trans cb,two _ _ C cp⟩

end Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Converse
