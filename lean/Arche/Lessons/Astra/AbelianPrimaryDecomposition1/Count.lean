import Arche.Lessons.Astra.AbelianPrimaryDecomposition1.Component
import Arche.Lessons.Astra.AbelianPrimaryDecomposition1.Bezout

namespace Arche.Lessons.Astra.AbelianPrimaryDecomposition1.Count
open Arche.Lessons.CertFour.AbFinite Shared CommGroup
noncomputable section

variable {A : Type*} [CommGroup A] [Finite A]

lemma sizes {p : ℕ} (hp : p.Prime) :
    Nat.card (primaryComponent A p) = p ^ (Nat.card A).factorization p := by
  let n := Nat.card A
  let e := n.factorization p
  let q := Bezout.q n p
  have hn : n ≠ 0 := Nat.card_pos.ne'
  have eq : n = p^e * q := (Nat.ordProj_mul_ordCompl_eq_self n p).symm
  have co : p.Coprime q := Nat.coprime_ordCompl hp hn
  have pos : 0 < q := Nat.ordCompl_pos p hn
  have le : powers A (p^e) ≤ killed A q := by
    intro x hx
    obtain ⟨y,rfl⟩ := mem_powers.mp hx
    rw [mem_killed,← pow_mul,← eq]
    exact pow_card_eq_one'
  have cp := (CoprimeSplitting.killed_coprime (A := A) pos co.symm).coprime_dvd_left
    (Subgroup.card_dvd_of_le le)
  have card := (((Component.power A (p^e)).2.2.2.2 inferInstance).1)
  have nd := Nat.not_dvd_ordCompl hp hn
  rw [← Component.exactKernel hp e q eq nd] at card
  obtain ⟨k,hk⟩ := Component.sizePower hp e q eq nd
  exact (CoprimeSplitting.sizes (pow_pos hp.pos e) pos (card.symm.trans eq)
    (hk.symm ▸ co.pow_left k) (cp.pow_right e)).1

abbrev I (A : Type*) [CommGroup A] := ↥(Nat.card A).primeFactors
abbrev Parts (A : Type*) [CommGroup A] := ∀ p : I A, primaryComponent A (p : ℕ)

def mu (A : Type*) [CommGroup A] : Parts A →* A where
  toFun f := ∏ p, (f p : A)
  map_one' := by simp
  map_mul' f g := by simp [Finset.prod_mul_distrib]

omit [Finite A] in
lemma orderProd (f : Parts A) (s : Finset (I A)) :
    orderOf (∏ i ∈ s, (f i : A)) = ∏ i ∈ s, orderOf (f i : A) := by
  have hp (i : I A) := (Nat.mem_primeFactors.mp i.property).1
  have ho (i : I A) : ∃ t : ℕ, orderOf (f i : A) = (i : ℕ)^t := by
    have : Fact (i : ℕ).Prime := ⟨hp i⟩
    exact mem_primaryComponent_iff_orderOf.mp (f i).property
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
        (Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime, ih]
    rw [ih]
    apply Nat.coprime_prod_right_iff.mpr
    intro j hj
    obtain ⟨a,ha⟩ := ho i
    obtain ⟨b,hb⟩ := ho j
    rw [ha,hb]
    exact (((Nat.coprime_primes (hp i) (hp j)).mpr
      (fun h => hi (Subtype.ext h ▸ hj))).pow_left a).pow_right b

lemma bij : Function.Bijective (mu A) := by
  have inj : Function.Injective (mu A) := by
    apply (injective_iff_map_eq_one _).mpr
    intro f hf
    have h := orderProd f Finset.univ
    change orderOf (mu A f) = _ at h
    rw [hf,orderOf_one] at h
    funext i
    exact Subtype.ext (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one
      (h.symm ▸ Finset.dvd_prod_of_mem (fun j => orderOf (f j : A)) (Finset.mem_univ i))))
  apply inj.bijective_of_nat_card_le
  rw [Nat.card_pi]
  apply le_of_eq
  exact (Nat.prod_primeFactors_coe_pow_factorization Nat.card_pos.ne').trans
    (Finset.prod_congr rfl fun i _ => (sizes (A := A) (Nat.mem_primeFactors.mp i.property).1).symm)

lemma image {p : ℕ} (hp : p.Prime) :
    primaryComponent A p = powers A (Bezout.q (Nat.card A) p) := by
  let q := Bezout.q (Nat.card A) p
  let B := primaryComponent A p
  have co : p.Coprime q := Nat.coprime_ordCompl hp Nat.card_pos.ne'
  have inj : Function.Injective (powMonoidHom q : B →* B) := by
    apply (injective_iff_map_eq_one _).mpr
    intro x hx
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨k,hk⟩ := mem_primaryComponent_iff_orderOf.mp x.property
    have dvd : orderOf (x : A) ∣ q := orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hx)
    have cop : (orderOf (x : A)).Coprime q := hk.symm ▸ co.pow_left k
    exact Subtype.ext (orderOf_eq_one_iff.mp ((Nat.gcd_eq_left dvd).symm.trans cop.gcd_eq_one))
  apply le_antisymm
  · intro x hx
    obtain ⟨y,hy⟩ := Finite.surjective_of_injective inj ⟨x,hx⟩
    exact mem_powers.mpr ⟨y,congrArg Subtype.val hy⟩
  · intro x hx
    obtain ⟨y,rfl⟩ := mem_powers.mp hx
    exact Bezout.power_mem y (pow_card_eq_one') p

theorem certificate (A : Type*) [CommGroup A] [Finite A] :
    Function.Bijective (mu A) ∧
    (∀ p : I A, Nat.card (primaryComponent A p.val) = p.val ^ (Nat.card A).factorization p) ∧
    (∀ p : I A, primaryComponent A p.val = killed A (p.val ^ (Nat.card A).factorization p) ∧
      primaryComponent A p.val = powers A (Bezout.q (Nat.card A) p)) ∧
    (1 < Nat.card A →
      (Nat.card A).primeFactors.gcd (fun p => (Bezout.q (Nat.card A) p : ℤ)) = 1 ∧
      (∃ c : ℕ → ℤ, ∑ p ∈ (Nat.card A).primeFactors, c p * (Bezout.q (Nat.card A) p : ℤ) = 1) ∧
      ∀ c : ℕ → ℤ, ∑ p ∈ (Nat.card A).primeFactors, c p * (Bezout.q (Nat.card A) p : ℤ) = 1 →
        ∀ f : Parts A, ∀ i : I A, (f i : A) = mu A f ^ (c i * (Bezout.q (Nat.card A) i : ℤ))) := by
  refine ⟨bij,fun p => sizes (Nat.mem_primeFactors.mp p.property).1,?_,?_⟩
  · intro p
    have hp := (Nat.mem_primeFactors.mp p.property).1
    exact ⟨Component.exactKernel hp _ _ (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
      (Nat.not_dvd_ordCompl hp Nat.card_pos.ne'), image hp⟩
  · intro hn
    refine ⟨Bezout.gcd_one _ hn, Bezout.coefficients _ hn, ?_⟩
    intro c hc f i
    have h := Bezout.decompose hc (mu A f) (pow_card_eq_one')
    let g : Parts A := fun j => ⟨_,(h.1 j j.property).2⟩
    have eq : mu A g = mu A f := (Finset.prod_coe_sort _ _).trans h.2.2
    have ef : f = g := bij.1 eq.symm
    exact (congrArg (fun y : Parts A => (y i : A)) ef).trans
      (by simp only [g,Bezout.split,ite_eq_left i.property])
end
end Arche.Lessons.Astra.AbelianPrimaryDecomposition1.Count
