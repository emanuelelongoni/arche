import Mathlib

namespace Arche.Lessons.Astra.ZooSymmetricGroupS31.Lattice

open Equiv Subgroup
abbrev G := Perm (Fin 3)
abbrev S := Subgroup G
abbrev A := alternatingGroup (Fin 3)
def t : Fin 3 → G := ![swap 1 2, swap 0 2, swap 0 1]
def a : G := [0,1,2].formPerm
def B : Fin 6 → Finset G :=
  ![{1},{1,t 0},{1,t 1},{1,t 2},{1,a,a^2},Finset.univ]
def j : Fin 3 → Fin 6 := ![1,2,3]

def M (i : Fin 6) : S where
  carrier := B i
  one_mem' := (by decide : ∀ i, (1:G) ∈ B i) i
  mul_mem' := (by decide +kernel : ∀ i x y, x ∈ B i → y ∈ B i → x*y ∈ B i) i _ _
  inv_mem' := (by decide +kernel : ∀ i x, x ∈ B i → x⁻¹ ∈ B i) i _

lemma six : Nat.card G = 6 := by rw [Nat.card_perm,Nat.card_fin]; decide
lemma m0 : M 0 = ⊥ := by ext g; change g ∈ B 0 ↔ g = 1; revert g; decide
lemma m5 : M 5 = ⊤ := by ext g; change g ∈ B 5 ↔ True; revert g; decide
lemma m4 : M 4 = A := by ext g; change g ∈ B 4 ↔ g ∈ A; revert g; decide +kernel

lemma order_t (i : Fin 3) : orderOf (t i) = 2 := by
  apply orderOf_eq_prime <;> revert i <;> decide

lemma sCard (i : Fin 6) : Nat.card (M i) = ![1,2,2,2,3,6] i := by
  change Nat.card ↥(B i) = _
  rw [Nat.card_coe_finset]
  revert i; decide +kernel

lemma mT (i : Fin 3) : M (j i) = zpowers (t i) := by
  symm
  apply eq_of_le_of_card_ge
  · rw [zpowers_le]; change t i ∈ B (j i); revert i; decide
  · rw [Nat.card_zpowers,order_t,sCard]; revert i; decide

lemma incl (i k : Fin 6) : M i ≤ M k ↔ i = 0 ∨ i = k ∨ k = 5 := by
  change (∀ x, x ∈ B i → x ∈ B k) ↔ _
  revert i k; decide +kernel

lemma inj : Function.Injective M := by
  intro i k he
  have h := (incl _ _).mp he.le
  have h' := (incl _ _).mp he.ge
  omega

lemma a_normal : (M 4).Normal := by
  have e := (M 4).index_mul_card
  rw [sCard,six] at e
  apply normal_of_index_eq_two
  change (M 4).index * 3 = 6 at e
  omega

lemma conjugate (i k : Fin 3) :
    ∃ g : G, (M (j i)).map (MulAut.conj g).toMonoidHom = M (j k) := by
  have he : ∀ i k : Fin 3, ∃ g : G, g * t i * g⁻¹ = t k := by decide +kernel
  obtain ⟨g,hg⟩ := he i k
  refine ⟨g,?_⟩
  rw [mT,mT,MonoidHom.map_zpowers]
  exact congrArg zpowers hg

def ListComplete : Prop := Function.Surjective M

def Claim : Prop :=
  Nat.card S = 6 ∧ Function.Bijective M ∧ M 0 = ⊥ ∧ M 5 = ⊤ ∧ M 4 = A ∧
  (∀ i, M (j i) = zpowers (t i)) ∧ (∀ i, Nat.card (M i) = ![1,2,2,2,3,6] i) ∧
  (∀ i k, M i ≤ M k ↔ i = 0 ∨ i = k ∨ k = 5) ∧
  (∀ H : S, H.Normal ↔ H = ⊥ ∨ H = A ∨ H = ⊤) ∧
  ∀ i k, ∃ g : G, (M (j i)).map (MulAut.conj g).toMonoidHom = M (j k)

lemma finish (cover : ListComplete) (nn : ∀ i, ¬ (M (j i)).Normal) : Claim := by
  have bij : Function.Bijective M := ⟨inj,cover⟩
  refine ⟨(Nat.card_congr (Equiv.ofBijective M bij)).symm.trans (Nat.card_fin 6),
    bij,m0,m5,m4,mT,sCard,incl,?_,conjugate⟩
  intro H
  constructor
  · intro hn
    obtain ⟨i,rfl⟩ := cover H
    rcases (by decide : ∀ i : Fin 6, i = 0 ∨ i = 4 ∨ i = 5 ∨ ∃ k, i = j k) i with
      rfl|rfl|rfl|⟨k,rfl⟩
    · exact .inl m0
    · exact .inr (.inl m4)
    · exact .inr (.inr m5)
    · exact (nn k hn).elim
  · rintro (rfl|rfl|rfl)
    · infer_instance
    · rw [← m4]; exact a_normal
    · infer_instance

lemma by_size : ListComplete := by
  intro H
  have d := H.card_subgroup_dvd_card
  rw [six] at d
  have l := Nat.le_of_dvd (by decide : 0 < 6) d
  have cases : Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 3 ∨ Nat.card H = 6 := by
    generalize Nat.card H = k at *
    interval_cases k <;> revert d <;> decide
  rcases cases with h|h|h|h
  · exact ⟨0,m0.trans (card_eq_one.mp h).symm⟩
  · have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨x,hx⟩ := exists_ne (1:H)
    have hd := H.orderOf_dvd_natCard x.property
    rw [h] at hd
    have e := ((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left
      (fun he => hx (Subtype.ext (orderOf_eq_one_iff.mp he)))
    have ne : x.val ≠ 1 := fun q => hx (Subtype.ext q)
    obtain ⟨i,hi⟩ := (by decide +kernel : ∀ x : G, x^2 = 1 → x ≠ 1 → ∃ i, t i = x)
      x.val (by rw [← e,pow_orderOf_eq_one]) ne
    refine ⟨j i,?_⟩
    rw [mT,hi]
    exact eq_of_le_of_card_ge (zpowers_le.mpr x.property) (by rw [Nat.card_zpowers,e,h])
  · refine ⟨4,Eq.symm (eq_of_le_of_card_ge ?_ (by rw [sCard,h]; decide))⟩
    intro x hx
    have hd := H.orderOf_dvd_natCard hx
    rw [h] at hd
    exact (by decide +kernel : ∀ x : G, x^3 = 1 → x ∈ B 4) x
      (orderOf_dvd_iff_pow_eq_one.mp hd)
  · exact ⟨5,m5.trans (H.eq_top_of_card_eq (h.trans six.symm)).symm⟩

theorem by_order : Claim := by
  apply finish by_size
  intro i hn
  obtain ⟨k,hk⟩ := (by decide : ∀ i : Fin 3, ∃ k, j i ≠ j k) i
  obtain ⟨g,hg⟩ := conjugate i k
  have e : g ∈ normalizer (M (j i) : Set G) := subset_normalizer_of_normal
  exact hk (inj ((mem_normalizer_iff_map_conj_eq.mp e).symm.trans hg))
