import Mathlib
import Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Numbers

namespace Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Cyclic
open Subgroup MulAction
open Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Numbers
open Arche.Lessons.Foundations.MixedSheet
open scoped Pointwise
universe u

lemma inherited {m n : ℕ} (h : n.Coprime n.totient) (d : m ∣ n) :
    m.Coprime m.totient :=
  (h.coprime_dvd_left d).coprime_dvd_right (Nat.totient_dvd_of_dvd d)

lemma arithmetic {n : ℕ} (hn : 0 < n) :
    n.Coprime n.totient ↔ Squarefree n ∧
      ∀ p q : ℕ, p.Prime → q.Prime → p ∣ n → q ∣ n → ¬ p ∣ q - 1 := by
  constructor
  · intro h
    refine ⟨sf h,fun p q hp hq pd qd e => ?_⟩
    have qt := Nat.totient_dvd_of_dvd qd
    rw [Nat.totient_prime hq] at qt
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt pd (e.trans qt) h
  · rintro ⟨sq,none⟩
    by_contra h
    rcases totientNoncoprimeForcesPrimeObstruction hn h with
      ⟨p,hp,d⟩ | ⟨p,q,hp,hq,pd,qd,e⟩
    · exact Nat.squarefree_iff_prime_squarefree.mp sq p hp (by simpa [pow_two] using d)
    · exact none p q hp hq pd qd e

variable {G : Type u} [Group G] [Finite G]

/-- The two routes converge here: the complement acts trivially on the cyclic normal
subgroup, so the product of generators has the full group order. -/
lemma combine (cop : (Nat.card G).Coprime (Nat.card G).totient)
    (K H : Subgroup G) [K.Normal] [IsCyclic K] [IsCyclic H]
    (prod : Nat.card K * Nat.card H = Nat.card G) : IsCyclic G := by
  let f : H →* MulAut K := (MulAut.conjNormal (H := K)).comp H.subtype
  have a : Nat.card f.range ∣ Nat.card G := (card_range_dvd f).trans H.card_subgroup_dvd_card
  have b : Nat.card f.range ∣ (Nat.card G).totient := by
    apply f.range.card_subgroup_dvd_card.trans
    rw [IsCyclic.card_mulAut]
    exact Nat.totient_dvd_of_dvd K.card_subgroup_dvd_card
  have trivial : f.range = ⊥ := card_eq_one.mp (Nat.eq_one_of_dvd_coprimes cop a b)
  obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := K)
  obtain ⟨y,hy⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
  have eq : f y = 1 := by
    have h : f y ∈ f.range := ⟨y,rfl⟩
    rwa [trivial,mem_bot] at h
  have conj : (y : G) * x * (y : G)⁻¹ = x :=
    congrArg Subtype.val (DFunLike.congr_fun eq x)
  have commute : Commute (x : G) (y : G) := (mul_inv_eq_iff_eq_mul.mp conj).symm
  have c : (orderOf (x : G)).Coprime (orderOf (y : G)) := by
    rw [Subgroup.orderOf_coe,Subgroup.orderOf_coe,hx,hy]
    exact Nat.coprime_of_squarefree_mul (prod.symm ▸ sf cop)
  apply isCyclic_of_orderOf_eq_card ((x : G) * y)
  rw [commute.orderOf_mul_eq_mul_orderOf_of_coprime c,Subgroup.orderOf_coe,
    Subgroup.orderOf_coe,hx,hy,prod]

theorem normal {n : ℕ} (hn : 1 ≤ n) (cop : n.Coprime n.totient)
    (G : Type u) [Group G] (eq : Nat.card G = n) : IsCyclic G := by
  induction n using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    subst n
    by_cases one : Nat.card G = 1
    · have := (Nat.card_eq_one_iff_unique.mp one).1
      infer_instance
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd one
    have : Fact p.Prime := ⟨hp⟩
    let P : Sylow p G := default
    obtain ⟨k,hk⟩ := P.isPGroup.exists_card_eq
    have card : Nat.card P = p := dvd_antisymm
      (hk.symm ▸ (sf cop).pow_dvd_of_pow_dvd (hk ▸ P.card_subgroup_dvd_card))
      (P.dvd_card_of_dvd_card d)
    have cyc : IsCyclic P := isCyclic_of_card_dvd_prime (p := p) card.dvd
    have bound := card_dvd_of_injective _ (QuotientGroup.kerLift_injective P.normalizerMonoidHom)
    rw [normalizerMonoidHom_ker,← index,← relIndex,cyc.card_mulAut] at bound
    have nc : normalizer P ≤ centralizer (P : Set G) :=
      relIndex_eq_one.mp (Nat.eq_one_of_dvd_coprimes cop
        ((relIndex_dvd_card ..).trans (card_subgroup_dvd_card _))
        (bound.trans (Nat.totient_dvd_of_dvd P.card_subgroup_dvd_card)))
    let K := (MonoidHom.transferSylow P nc).ker
    have c : K.IsComplement' P := MonoidHom.ker_transferSylow_isComplement' P nc
    have lt : Nat.card K < Nat.card G := by
      rw [← c.card_mul_card]
      exact lt_mul_of_one_lt_right Nat.card_pos (card.symm ▸ hp.one_lt)
    have : IsCyclic K := ih _ lt Nat.card_pos (inherited cop K.card_subgroup_dvd_card) K rfl
    exact combine cop K P c.card_mul_card
