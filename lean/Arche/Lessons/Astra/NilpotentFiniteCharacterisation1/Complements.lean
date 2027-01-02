import Mathlib
import Arche.Lessons.Nilpotent.DirectProductOfSylows

namespace Arche.Lessons.Astra.NilpotentFiniteCharacterisation1.Complements

open Subgroup Arche.Lessons.Nilpotent.DirectProductOfSylows
open scoped Pointwise

variable {G : Type*} [Group G] [Finite G] {p : ℕ}

def primary (p : ℕ) (x : G) := ∃ k : ℕ, orderOf x = p^k

def AllPrimary (G : Type*) [Group G] :=
  ∀ p : ℕ, p.Prime → ∃ P : Subgroup G, ∀ x, x ∈ P ↔ primary p x

def AllOther (G : Type*) [Group G] :=
  ∀ p : ℕ, p.Prime → ∃ Q : Subgroup G, ∀ x, x ∈ Q ↔ ¬ p ∣ orderOf x

private lemma pure {n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (h : ∀ q : ℕ, q.Prime → q ∣ n → q = p) : ∃ k : ℕ, n = p^k := by
  have hs : n.primeFactors ⊆ p.primeFactors := by
    intro q hq
    obtain ⟨hq,d,-⟩ := Nat.mem_primeFactors.mp hq
    rw [h q hq d]
    exact Nat.mem_primeFactors.mpr ⟨hp,dvd_refl _,hp.ne_zero⟩
  obtain ⟨_,hd⟩ := (Nat.exists_dvd_pow_iff hn hp.ne_zero).mpr hs
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hp).mp hd
  exact ⟨k,hk⟩

omit [Finite G] in
lemma outside (h : ¬ p ∣ Nat.card G) (x : G) :
    (¬ p ∣ orderOf x) ∧ (primary p x ↔ x = 1) := by
  have ho : ¬p ∣ orderOf x := fun d => h (d.trans (_root_.orderOf_dvd_natCard x))
  refine ⟨ho,?_,by rintro rfl; exact ⟨0,by simp⟩⟩
  rintro ⟨k,hk⟩
  cases k with
  | zero => exact orderOf_eq_one_iff.mp (by simpa using hk)
  | succ k => exact (ho (hk.symm ▸ dvd_pow_self _ (Nat.succ_ne_zero k))).elim

lemma intersect (h : AllOther G) : AllPrimary G := by
  intro p hp
  let π := (Nat.card G).primeFactors.erase p
  have hs (q : π) := h q (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp q.2).2)
  choose Q hQ using hs
  refine ⟨⨅ q, Q q, fun x => ?_⟩
  simp only [Subgroup.mem_iInf,hQ]
  constructor
  · intro hx
    refine pure hp (orderOf_pos x).ne' fun q hq d => ?_
    by_contra ne
    exact hx ⟨q,Finset.mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr
      ⟨hq,d.trans (_root_.orderOf_dvd_natCard x),Nat.card_pos.ne'⟩⟩⟩ d
  · rintro ⟨k,hk⟩ q hd
    obtain ⟨ne,hm⟩ := Finset.mem_erase.mp q.2
    have hq := Nat.prime_of_mem_primeFactors hm
    rw [hk] at hd
    exact ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd))

lemma finish (h : AllPrimary G) : Group.IsNilpotent G := by
  refine (Group.isNilpotent_of_finite_tfae.out 1 4).mpr ?_
  intro p hp P
  obtain ⟨S,hS⟩ := h p hp.out
  have hs : IsPGroup p S := by
    apply IsPGroup.iff_card.mpr
    refine pure hp.out Nat.card_pos.ne' ?_
    intro q hq hd
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' q hd
    obtain ⟨k,hk⟩ := (hS x).mp x.2
    rw [Subgroup.orderOf_coe,hx] at hk
    exact (Nat.prime_dvd_prime_iff_eq hq hp.out).mp
      (hq.dvd_of_dvd_pow (dvd_of_eq hk))
  have he (R : Sylow p G) : (R : Subgroup G) = S := by
    have hl : (R : Subgroup G) ≤ S := by
      intro x hx
      apply (hS x).mpr
      obtain ⟨k,hk⟩ := R.isPGroup.exists_orderOf_eq_pow ⟨x,hx⟩
      exact ⟨k,(Subgroup.orderOf_coe ⟨x,hx⟩).trans hk⟩
    exact le_antisymm hl (R.maximal_isPGroup.2 hs hl)
  have : Subsingleton (Sylow p G) := ⟨fun R T => Sylow.ext ((he R).trans (he T).symm)⟩
  exact P.normal_of_subsingleton


def Description (G : Type*) [Group G] (p : ℕ) :=
  Subsingleton (Sylow p G) ∧ ∀ P : Sylow p G,
    (∀ x, x ∈ P ↔ primary p x) ∧ ∃ Q : Subgroup G,
      (∀ x, x ∈ Q ↔ ¬ p ∣ orderOf x) ∧
      (∃ (k : ℕ) (q : Fin k → ℕ) (S : ∀ i, Sylow (q i) G),
        Function.Injective q ∧ Set.range q = {r | r.Prime ∧ r ∣ Nat.card G ∧ r ≠ p} ∧
        (Q : Set G) = productSet (fun i => (S i : Subgroup G))) ∧
      (P : Subgroup G).Normal ∧ Q.Normal ∧ (P : Subgroup G).IsComplement' Q ∧
      ∀ x ∈ P, ∀ y ∈ Q, Commute x y ∧ orderOf (x*y) = orderOf x * orderOf y

lemma describe (g : Group.IsNilpotent G) (hp : p.Prime) : Description G p := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Unique (Sylow p G) := Sylow.unique_of_normal default inferInstance
  refine ⟨inferInstance,fun P => ?_⟩
  let π := (Nat.card G).primeFactors.erase p
  let k := Fintype.card π
  let e := (Fintype.equivFin π).symm
  let q : Fin k → ℕ := fun i => e i
  have qi : Function.Injective q := Subtype.val_injective.comp e.injective
  have qm (i) : q i ∈ π := (e i).2
  have qp (i) := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (qm i)).2
  have fact (i) : Fact (q i).Prime := ⟨qp i⟩
  let S : ∀ i, Sylow (q i) G := fun i => default
  have im : Finset.univ.image q = π := by
    ext r
    refine ⟨fun hr => ?_,fun hr => ?_⟩
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
      exact qm i
    · obtain ⟨i,hi⟩ := e.surjective ⟨r,hr⟩
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg Subtype.val hi⟩
  obtain ⟨Q,hn,hset,hc⟩ := exists_partialProduct q (fun i => (S i : Subgroup G))
    ⟨qp,qi,fun i => (S i).isPGroup.exists_card_eq⟩ fun i => inferInstance
  have cop : Nat.Coprime p (Nat.card Q) := by
    rw [hc]
    refine Nat.Coprime.prod_right fun i _ => ?_
    rw [(S i).card_eq_multiplicity]
    exact ((Nat.coprime_primes hp (qp i)).mpr (Finset.mem_erase.mp (qm i)).1.symm).pow_right _
  have pc : Nat.Coprime (Nat.card P) (Nat.card Q) := by
    rw [P.card_eq_multiplicity]
    exact cop.pow_left _
  have prod : Nat.card P * Nat.card Q = Nat.card G := by
    rw [hc,P.card_eq_multiplicity]
    simp_rw [Sylow.card_eq_multiplicity]
    rw [← Finset.prod_image qi.injOn (f := fun r => r ^ (Nat.card G).factorization r),im]
    by_cases hm : p ∈ (Nat.card G).primeFactors
    · unfold π
      rw [Finset.mul_prod_erase _ (fun r => r ^ (Nat.card G).factorization r) hm]
      exact Nat.prod_factorization_pow_eq_self Nat.card_pos.ne'
    · have hz : (Nat.card G).factorization p = 0 := by
        exact Nat.factorization_eq_zero_of_not_dvd fun d => hm (Nat.mem_primeFactors.mpr ⟨hp,d,Nat.card_pos.ne'⟩)
      rw [hz,pow_zero,one_mul,show π = (Nat.card G).primeFactors from
        Finset.erase_eq_of_notMem hm]
      exact Nat.prod_factorization_pow_eq_self Nat.card_pos.ne'
  have direct := isComplement'_of_coprime (H := (P : Subgroup G)) (K := Q) prod pc
  have mul (x : G) (hx : x ∈ P) (y : G) (hy : y ∈ Q) :
      Commute x y ∧ orderOf (x*y) = orderOf x * orderOf y := by
    have c := commute_of_normal (H := (P : Subgroup G)) (K := Q)
      (inf_eq_bot_of_coprime_card pc) hx hy
    exact ⟨c,c.orderOf_mul_eq_mul_orderOf_of_coprime (pc.of_dvd
      ((P : Subgroup G).orderOf_dvd_natCard hx) (Q.orderOf_dvd_natCard hy))⟩
  refine ⟨fun x => ⟨fun hx => ?_,fun h => ?_⟩,Q,fun x => ⟨fun hx => ?_,fun h => ?_⟩,
    ⟨k,q,S,qi,?_,hset⟩,inferInstance,hn,direct,mul⟩
  · obtain ⟨n,hn⟩ := P.isPGroup.exists_orderOf_eq_pow ⟨x,hx⟩
    exact ⟨n,(Subgroup.orderOf_coe ⟨x,hx⟩).trans hn⟩
  · obtain ⟨⟨a,b⟩,rfl,_⟩ := direct.existsUnique x
    obtain ⟨n,h⟩ := h
    rw [(mul _ a.2 _ b.2).2] at h
    have hb : (b : G) = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
      (cop.pow_left n) (h ▸ dvd_mul_left _ _) (Q.orderOf_dvd_natCard b.2))
    simp [hb]
  · exact fun d => hp.coprime_iff_not_dvd.mp cop (d.trans (Q.orderOf_dvd_natCard hx))
  · obtain ⟨⟨a,b⟩,rfl,_⟩ := direct.existsUnique x
    rw [(mul _ a.2 _ b.2).2] at h
    have ha : a = 1 := by
      by_contra ne
      apply h
      apply dvd_mul_of_dvd_left
      rw [Subgroup.orderOf_coe]
      exact P.isPGroup.dvd_orderOf ne
    simp [ha]
  · ext r
    have := Finset.ext_iff.mp im r
    simpa [π,Nat.mem_primeFactors,Nat.card_pos.ne',and_comm,and_left_comm,and_assoc] using this

theorem complements (G : Type*) [Group G] [Finite G] :
    List.TFAE [Group.IsNilpotent G, AllOther G, AllPrimary G] ∧
    (Group.IsNilpotent G → ∀ p : ℕ, p.Prime → Description G p) ∧
    (∀ p : ℕ, p.Prime → ¬ p ∣ Nat.card G → ∀ x : G,
      (¬ p ∣ orderOf x) ∧ (primary p x ↔ x = 1)) := by
  refine ⟨?_,fun g _ hp => describe g hp,fun _ _ h x => outside h x⟩
  tfae_have 1 → 2 := by
    intro g p hp
    obtain ⟨Q,hQ,_⟩ := ((describe g hp).2 default).2
    exact ⟨Q,hQ⟩
  tfae_have 2 → 3 := intersect
  tfae_have 3 → 1 := finish
  tfae_finish

end Arche.Lessons.Astra.NilpotentFiniteCharacterisation1.Complements
