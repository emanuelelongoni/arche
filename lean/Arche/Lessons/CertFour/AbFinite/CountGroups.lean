import Arche.Lessons.CertFour.AbFinite.ConverseLagrange
import TauCeti.GroupTheory.FiniteAbelian.PGroupClass

set_option autoImplicit false

namespace Arche.Lessons.CertFour.AbFinite.CountGroups

open Subgroup Shared ConverseLagrange TauCeti

universe u

/-! ### The number of isomorphism classes (grp.abelian.number-of-abelian-groups) -/

/-- An abelian group of order `n`. -/
structure AbOfOrder (n : ℕ) where
  carrier : Type
  [group : CommGroup carrier]
  card : Nat.card carrier = n

attribute [instance] AbOfOrder.group

/-- Two such groups are identified when they are isomorphic. -/
instance classes (n : ℕ) : Setoid (AbOfOrder n) where
  r G H := Nonempty (G.carrier ≃* H.carrier)
  iseqv := ⟨fun _ => ⟨MulEquiv.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

/-- `N(n)`: the number of isomorphism classes of abelian groups of order `n`. -/
noncomputable def numberOfClasses (n : ℕ) : ℕ := Nat.card (Quotient (classes n))

/-- The `p`-primary part of a product, over distinct primes, of groups of `p`-power order. -/
theorem primary_of_product {I : Finset ℕ} (prime : ∀ p ∈ I, p.Prime) (K : I → Type)
    [∀ p, CommGroup (K p)] (a : I → ℕ) (kills : ∀ p (x : K p), x ^ (p : ℕ) ^ a p = 1) (p : I) :
    Nonempty (primary (∀ q, K q) p ≃* K p) := by
  classical
  let f : primary (∀ q, K q) p →* K p := (Pi.evalMonoidHom K p).comp (primary _ p).subtype
  refine ⟨MulEquiv.ofBijective f ⟨?_, fun y => ?_⟩⟩
  · rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨k, hk⟩ := x.2
    refine Subtype.ext (funext fun q => ?_)
    by_cases h : q = p
    · subst h; exact hx
    · have cop : Nat.Coprime ((p : ℕ) ^ k) ((q : ℕ) ^ a q) := Nat.Coprime.pow _ _
        ((Nat.coprime_primes (prime _ p.2) (prime _ q.2)).mpr fun e => h (Subtype.ext e.symm))
      have d := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (congrFun hk q))
        (orderOf_dvd_of_pow_eq_one (kills q (x.1 q)))
      rw [cop] at d
      exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp d)
  · refine ⟨⟨Pi.mulSingle p y, a p, ?_⟩, Pi.mulSingle_eq_same p y⟩
    rw [← Pi.mulSingle_pow, kills, Pi.mulSingle_one]

/-- An isomorphism carries primary parts to primary parts. -/
theorem primary_congr {G H : Type} [CommGroup G] [CommGroup H] (e : G ≃* H) (p : ℕ) :
    Nonempty (primary G p ≃* primary H p) := by
  have h : (primary G p).map e.toMonoidHom = primary H p := by
    ext y
    constructor
    · rintro ⟨x, ⟨k, hk⟩, rfl⟩
      exact ⟨k, by rw [← map_pow, hk, map_one]⟩
    · rintro ⟨k, hk⟩
      exact ⟨e.symm y, ⟨k, by rw [← map_pow, hk, map_one]⟩, e.apply_symm_apply y⟩
  exact ⟨(e.subgroupMap _).trans (MulEquiv.subgroupCongr h)⟩

section
variable (n : ℕ)

/-- A partition of `a_p` for each prime `p` dividing `n = ∏ p ^ a_p`. -/
abbrev Types := ∀ p : n.primeFactors, Nat.Partition (n.factorization p)

/-- The factor of type `t p`: the product of the cyclic groups of orders `p ^ part`. -/
abbrev Factor (t : Types n) (p : n.primeFactors) : Type :=
  Multiplicative (FinAbPGroupClass.toGroup p ⟨n.factorization p, t p⟩)

theorem card_factor (t : Types n) (p : n.primeFactors) :
    Nat.card (Factor n t p) = (p : ℕ) ^ n.factorization p :=
  FinAbPGroupClass.card_toGroup p ⟨n.factorization p, t p⟩

/-- The group with a given choice of types. -/
def representative (hn : n ≠ 0) (t : Types n) : AbOfOrder n where
  carrier := ∀ p, Factor n t p
  card := by
    rw [Nat.card_pi, Finset.prod_congr rfl fun p _ => card_factor n t p,
      Finset.prod_coe_sort n.primeFactors fun p => p ^ n.factorization p]
    exact Nat.prod_factorization_pow_eq_self hn

/-- Different types give non-isomorphic groups. -/
theorem representative_injective (hn : n ≠ 0) :
    Function.Injective fun t : Types n => (⟦representative n hn t⟧ : Quotient (classes n)) := by
  intro s t h
  obtain ⟨e⟩ := Quotient.exact h
  funext p
  have prime (q) (hq : q ∈ n.primeFactors) : q.Prime := Nat.prime_of_mem_primeFactors hq
  have kills (r : Types n) (q : n.primeFactors) (x : Factor n r q) :
      x ^ (q : ℕ) ^ n.factorization q = 1 := by
    rw [← card_factor n r q]; exact pow_card_eq_one'
  obtain ⟨a⟩ := primary_of_product prime (Factor n s) (fun q => n.factorization q) (kills s) p
  obtain ⟨b⟩ := primary_of_product prime (Factor n t) (fun q => n.factorization q) (kills t) p
  obtain ⟨c⟩ := primary_congr (G := ∀ q, Factor n s q) (H := ∀ q, Factor n t q) e p
  have g : Factor n s p ≃* Factor n t p := a.symm.trans (c.trans b)
  have eq := (FinAbPGroupClass.nonempty_addEquiv_toGroup_iff (prime p p.2).one_lt).mp
    ⟨MulEquiv.toAdditive.symm.symm g⟩
  exact eq_of_heq (Sigma.mk.inj eq).2

/-- Every abelian group of order `n` has such a choice of types. -/
theorem representative_surjective (hn : n ≠ 0) :
    Function.Surjective fun t : Types n => (⟦representative n hn t⟧ : Quotient (classes n)) := by
  intro c
  obtain ⟨⟨G, card⟩, rfl⟩ := Quotient.exists_rep c
  subst card
  have : Finite G := Nat.finite_of_card_ne_zero hn
  have part (p : (Nat.card G).primeFactors) : ∃ t : Nat.Partition ((Nat.card G).factorization p),
      Nonempty (primary G p ≃* Multiplicative (FinAbPGroupClass.toGroup p ⟨_, t⟩)) := by
    have prime := Nat.prime_of_mem_primeFactors p.2
    have : Fact (p : ℕ).Prime := ⟨prime⟩
    have : NeZero (p : ℕ) := ⟨prime.ne_zero⟩
    have size := primary_card_eq G p
    have pg : IsAddPGroup p (Additive (primary G p)) := IsAddPGroup.iff_card.mpr ⟨_, size⟩
    obtain ⟨⟨m, μ⟩, ⟨e⟩⟩ := FinAbPGroupClass.exists_nonempty_addEquiv_toGroup prime _ pg
    have m_eq : m = (Nat.card G).factorization p := by
      have := (Nat.card_congr e.toEquiv).symm.trans size
      rw [FinAbPGroupClass.card_toGroup] at this
      exact Nat.pow_right_injective prime.two_le this
    subst m_eq
    exact ⟨μ, ⟨AddEquiv.toMultiplicativeRight e⟩⟩
  choose t ht using part
  obtain ⟨μ⟩ := primary_decomposition (G := G)
  exact ⟨t, Quotient.sound ⟨(MulEquiv.piCongrRight fun p => (ht p).some.symm).trans μ⟩⟩

/-- The count: `N(n) = ∏ P(a_p)`. -/
theorem count (hn : n ≠ 0) :
    numberOfClasses n = ∏ p ∈ n.primeFactors, Fintype.card (Nat.Partition (n.factorization p)) := by
  rw [numberOfClasses, ← Nat.card_congr (Equiv.ofBijective _
    ⟨representative_injective n hn, representative_surjective n hn⟩), Nat.card_pi,
    ← Finset.prod_coe_sort n.primeFactors
      fun p => Fintype.card (Nat.Partition (n.factorization p))]
  exact Finset.prod_congr rfl fun p _ => Nat.card_eq_fintype_card

end

/-! ### Squarefree orders -/

/-- `P(1) = 1`, while `a` and `(a - 1) + 1` are two partitions of `a ≥ 2`. -/
theorem partitions_eq_one_iff {a : ℕ} (ha : a ≠ 0) :
    Fintype.card (Nat.Partition a) = 1 ↔ a = 1 := by
  constructor
  · intro h
    by_contra h1
    have sub := Fintype.card_le_one_iff.mp h.le
    let s : Nat.Partition a := ⟨{a}, by simp; omega, by simp⟩
    let t : Nat.Partition a := ⟨{a - 1, 1}, by
      intro i hi
      have : i = a - 1 ∨ i = 1 := by simpa using hi
      omega, by
      rw [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]; omega⟩
    have := congrArg (fun x : Nat.Partition a => Multiset.card x.parts) (sub s t)
    simp [s, t] at this
  · rintro rfl
    exact Fintype.card_unique

/-- Every abelian group of order `n` is cyclic exactly when there is one class. -/
theorem all_cyclic_iff (n : ℕ) :
    (∀ (G : Type) [CommGroup G], Nat.card G = n → IsCyclic G) ↔ numberOfClasses n = 1 := by
  let Cn : AbOfOrder n := ⟨Multiplicative (ZMod n), Nat.card_zmod n⟩
  constructor
  · intro all
    refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b => ?_⟩, ⟨⟦Cn⟧⟩⟩
    obtain ⟨G, rfl⟩ := Quotient.exists_rep a
    obtain ⟨H, rfl⟩ := Quotient.exists_rep b
    have := all G.carrier G.card
    have := all H.carrier H.card
    exact Quotient.sound ⟨mulEquivOfCyclicCardEq (G.card.trans H.card.symm)⟩
  · intro one G _ hG
    have := (Nat.card_eq_one_iff_unique.mp one).1
    obtain ⟨e⟩ := Quotient.exact (Subsingleton.elim (⟦⟨G, hG⟩⟧ : Quotient (classes n)) ⟦Cn⟧)
    exact e.isCyclic.mpr (inferInstanceAs (IsCyclic (Multiplicative (ZMod n))))

/-- The statement does not depend on the universe of the groups. -/
theorem universe_free {n : ℕ} (hn : 0 < n) :
    (∀ (G : Type u) [CommGroup G], Nat.card G = n → IsCyclic G) ↔
      ∀ (G : Type) [CommGroup G], Nat.card G = n → IsCyclic G := by
  constructor
  · intro all G _ hG
    have e : ULift.{u} G ≃* G := MulEquiv.ulift
    exact e.isCyclic.mp (all _ (by rw [Nat.card_congr e.toEquiv, hG]))
  · intro all G _ hG
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have e : Shrink.{0} G ≃* G := Shrink.mulEquiv
    exact e.isCyclic.mp (all _ (by rw [Nat.card_congr e.toEquiv, hG]))

/-- grp.abelian.all-abelian-groups-of-order-n-cyclic.proof-from-the-count. -/
theorem by_count (n : ℕ) (hn : 0 < n) :
    (∀ (G : Type u) [CommGroup G], Nat.card G = n → IsCyclic G) ↔
      ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ n := by
  rw [universe_free hn, all_cyclic_iff n, count n hn.ne', Finset.prod_eq_one_iff]
  have pos (p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 := by
    rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hp
  constructor
  · intro all p hp h
    have mem : p ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p two_ne_zero).trans h, hn.ne'⟩
    have one := (partitions_eq_one_iff (pos p mem)).mp (all p mem)
    have := (hp.pow_dvd_iff_le_factorization hn.ne').mp h
    omega
  · intro sf p mem
    have hp := Nat.prime_of_mem_primeFactors mem
    refine (partitions_eq_one_iff (pos p mem)).mpr ?_
    have := pos p mem
    have small : ¬ 2 ≤ n.factorization p := fun h =>
      sf p hp ((hp.pow_dvd_iff_le_factorization hn.ne').mpr h)
    omega

end Arche.Lessons.CertFour.AbFinite.CountGroups
