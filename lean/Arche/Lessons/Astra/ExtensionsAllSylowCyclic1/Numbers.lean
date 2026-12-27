import Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Shared
import Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Derived
import Arche.Lessons.Foundations.MixedSheet

namespace Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Numbers

open Shared Arche.Lessons.Foundations.MixedSheet

lemma squarefree (G : Type*) [Group G] [Finite G] (h : Squarefree (Nat.card G)) :
    IsZGroup G := by
  constructor
  intro p hp P
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,hk⟩ := P.isPGroup.exists_card_eq
  apply isCyclic_of_card_dvd_prime (p := p)
  rw [hk]
  exact h.pow_dvd_of_pow_dvd (hk ▸ P.card_subgroup_dvd_card)

lemma sf {n : ℕ} (h : n.Coprime n.totient) : Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hd
  have tot := Nat.totient_dvd_of_dvd hd
  rw [Nat.totient_mul_of_dvd dvd_rfl] at tot
  exact hp.ne_one (Nat.dvd_one.mp
    (h ▸ Nat.dvd_gcd ((dvd_mul_right _ _).trans hd) ((dvd_mul_right _ _).trans tot)))

lemma trivial {m n : ℕ} [NeZero n] {r : ℤ} (v : Valid m n r)
    (cop : (m*n).Coprime (m*n).totient) : m = 1 := by
  by_contra h
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd h
  have : Fact p.Prime := ⟨hp⟩
  let x : ZMod p := r
  have pn : (p : ℤ) ∣ (m : ℤ) := by exact_mod_cast pd
  have e : x ^ n = 1 := by
    have r1 : r ^ n ≡ 1 [ZMOD (p : ℤ)] := Int.modEq_of_dvd (pn.trans v.rel.dvd)
    simpa [x] using (ZMod.intCast_eq_intCast_iff _ _ _).mpr r1
  have ne : x ≠ 1 := by
    intro h1
    have eq : (1 : ℤ) ≡ r [ZMOD (p : ℤ)] := (ZMod.intCast_eq_intCast_iff _ _ _).mp
      (by simpa [x] using h1.symm)
    have d : p ∣ Int.gcd m (r-1) :=
      Nat.dvd_gcd (by simpa using pd : p ∣ (m : ℤ).natAbs)
        (by simpa using (Int.natAbs_dvd_natAbs.mpr eq.dvd))
    rw [v.free] at d
    exact hp.not_dvd_one d
  have nz : x ≠ 0 := fun z => by simp [z,NeZero.ne n] at e
  have ord : orderOf x ≠ 1 := mt orderOf_eq_one_iff.mp ne
  obtain ⟨l,hl,ld⟩ := Nat.exists_prime_and_dvd ord
  have ln := ld.trans (orderOf_dvd_of_pow_eq_one e)
  have lp := ld.trans (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz))
  have tot := Nat.totient_dvd_of_dvd (pd.trans (dvd_mul_right m n))
  rw [Nat.totient_prime hp] at tot
  exact Nat.not_coprime_of_dvd_of_dvd hl.one_lt (ln.trans (dvd_mul_left _ _)) (lp.trans tot) cop

lemma readOff (G : Type*) [Group G] [Finite G] [IsZGroup G] (cl : Classified G)
    (cop : (Nat.card G).Coprime (Nat.card G).totient) : IsCyclic G := by
  obtain ⟨m,n,_,_,r,_,_,v,_,_,hm,hn⟩ := cl
  rw [← (commutator G).card_mul_index,hm,hn] at cop
  have bot := (Subgroup.eq_bot_iff_card _).mpr (hm.trans (trivial v cop))
  have h := (Derived.certificate G).1
  apply isCyclic_of_injective (QuotientGroup.mk' (commutator G))
  rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk',bot]

lemma counter {N : ℕ} (hn : 0 < N) (h : ¬ N.Coprime N.totient) :
    ∃ (G : Type) (_ : Group G), Nat.card G = N ∧ ¬ IsCyclic G := by
  by_cases sq : Squarefree N
  · obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (show N.gcd N.totient ≠ 1 from h)
    obtain ⟨pd,pt⟩ := Nat.dvd_gcd_iff.mp d
    rw [Nat.totient_eq_prod_factorization hn.ne'] at pt
    obtain ⟨q,hq,dq⟩ := hp.prime.exists_mem_finset_dvd pt
    have pq := Nat.prime_of_mem_primeFactors hq
    have qd := Nat.dvd_of_mem_primeFactors hq
    have le : N.factorization q < 2 := by
      by_contra! he
      exact Nat.squarefree_iff_prime_squarefree.mp sq q pq
        (by simpa [pow_two] using (pow_dvd_pow q he).trans (Nat.ordProj_dvd N q))
    dsimp only at dq
    rw [show N.factorization q - 1 = 0 by omega,pow_zero,one_mul] at dq
    have : Fact q.Prime := ⟨pq⟩
    exact affinePrimeDivisorsGiveNoncyclicGroup hn hp pq pd qd dq inferInstance
  · rw [Nat.squarefree_iff_prime_squarefree] at sq
    push Not at sq
    obtain ⟨p,hp,d⟩ := sq
    let C (m : ℕ) := Multiplicative (ZMod m)
    have card (m : ℕ) : Nat.card (C m) = m := Nat.card_zmod m
    refine ⟨(C p × C p) × C (N / (p*p)), inferInstance, ?_, ?_⟩
    · rw [Nat.card_prod,Nat.card_prod,card,card,Nat.mul_div_cancel' d]
    · intro cyc
      have cy : IsCyclic (C p × C p) := (Group.isCyclic_prod_iff.mp cyc).1
      have cp := (Group.isCyclic_prod_iff.mp cy).2.2
      rw [card] at cp
      exact hp.ne_one (by simpa [Nat.Coprime] using cp)

theorem assembled
    (structureTheorem : ∀ G : Type, ∀ [Group G] [Finite G] [IsZGroup G], Classified G)
    (N : ℕ) (hn : 1 ≤ N) :
    (Squarefree N → ∀ G : Type, ∀ [Group G], Nat.card G = N → IsZGroup G) ∧
    ((∀ G : Type, ∀ [Group G], Nat.card G = N → IsCyclic G) ↔ N.Coprime N.totient) := by
  refine ⟨?_, ?_, ?_⟩
  · intro sf G _ eq
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    exact squarefree G (eq.symm ▸ sf)
  · intro all
    by_contra h
    obtain ⟨G,_,eq,ng⟩ := counter hn h
    exact ng (all G eq)
  · intro cop G _ eq
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    subst N
    have := squarefree G (sf cop)
    exact readOff G (structureTheorem G) cop

end Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Numbers
