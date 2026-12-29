import Arche.Lessons.Nilpotent.CoprimeOrdersCommute
import Arche.Lessons.Astra.ClassificationOrderCompleteness1.Six
import Mathlib.GroupTheory.IsSubnormal
import Mathlib.GroupTheory.Frattini
import Mathlib.Tactic

/-! Certificates for the solutions of exercises 2 to 9 on the characterisations of finite
nilpotent groups. -/

set_option autoImplicit false

namespace Arche.Lessons.Sol.L6.B22

open Subgroup
open scoped Pointwise commutatorElement
open Arche.Lessons.Nilpotent.CoprimeOrdersCommute

/-! ### Exercise 2 -/

/-- The order of an element, found by searching the exponents below `N`. -/
def ord {G : Type*} [Monoid G] [DecidableEq G] (N : ℕ) (x : G) : ℕ :=
  ((List.range N).find? fun n => decide (0 < n ∧ x ^ n = 1)).getD 0

lemma orderOf_eq_ord {G : Type*} [Group G] [DecidableEq G] (N : ℕ)
    (h : ∀ x : G, 0 < ord N x ∧ x ^ ord N x = 1 ∧ ∀ m < ord N x, x ^ m = 1 → m = 0) (x : G) :
    orderOf x = ord N x := by
  refine (orderOf_eq_iff (h x).1).2 ⟨(h x).2.1, fun m hm h0 he => ?_⟩
  have := (h x).2.2 m hm he
  omega

lemma card_order {G : Type*} [Group G] [Fintype G] [DecidableEq G] (N : ℕ)
    (h : ∀ x : G, 0 < ord N x ∧ x ^ ord N x = 1 ∧ ∀ m < ord N x, x ^ m = 1 → m = 0) (d : ℕ) :
    Nat.card {x : G // orderOf x = d} = (Finset.univ.filter fun x : G => ord N x = d).card := by
  have e : ∀ x : G, orderOf x = ord N x := orderOf_eq_ord N h
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [e]

lemma table {G : Type*} [Group G] [Fintype G] [DecidableEq G] (N B : ℕ)
    (h : ∀ x : G, 0 < ord N x ∧ x ^ ord N x = 1 ∧ ∀ m < ord N x, x ^ m = 1 → m = 0)
    (hB : ∀ x : G, ord N x < B) (t : ℕ → ℕ)
    (ht : ∀ d < B, (Finset.univ.filter fun x : G => ord N x = d).card = t d)
    (ht' : ∀ d, B ≤ d → t d = 0) (d : ℕ) :
    Nat.card {x : G // orderOf x = d} = t d := by
  rw [card_order N h]
  by_cases hd : d < B
  · exact ht d hd
  · rw [ht' d (by omega), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ he
    exact hd (he ▸ hB x)

/-- x.grp.nilpotent.finite-characterisation.02.solution -/
theorem order_counts :
    (∀ d, Nat.card {x : Multiplicative (ZMod 3) × DihedralGroup 4 // orderOf x = d} =
      if d = 1 then 1 else if d = 2 then 5 else if d = 3 then 2 else if d = 4 then 2
      else if d = 6 then 10 else if d = 12 then 4 else 0) ∧
    (∀ d, Nat.card {x : Multiplicative (ZMod 5) × QuaternionGroup 2 // orderOf x = d} =
      if d = 1 then 1 else if d = 2 then 1 else if d = 4 then 6 else if d = 5 then 4
      else if d = 10 then 4 else if d = 20 then 24 else 0) ∧
    (∀ d, Nat.card {x : Multiplicative (ZMod 9) × DihedralGroup 4 // orderOf x = d} =
      if d = 1 then 1 else if d = 2 then 5 else if d = 4 then 2 else if d = 3 then 2
      else if d = 6 then 10 else if d = 12 then 4 else if d = 9 then 6 else if d = 18 then 30
      else if d = 36 then 12 else 0) := by
  refine ⟨?_, ?_, ?_⟩
  · refine table 13 13 (by decide +kernel) (by decide +kernel) _ (by decide +kernel) ?_
    intro d hd
    repeat' split
    all_goals omega
  · refine table 21 21 (by decide +kernel) (by decide +kernel) _ (by decide +kernel) ?_
    intro d hd
    repeat' split
    all_goals omega
  · refine table 37 37 (by decide +kernel) (by decide +kernel) _ (by decide +kernel) ?_
    intro d hd
    repeat' split
    all_goals omega

/-! ### Exercise 3 -/

lemma not_nilpotent_of_pair {G : Type*} [Group G] [Finite G] (x y : G)
    (h : (orderOf x).Coprime (orderOf y)) (hxy : ¬ Commute x y) : ¬ Group.IsNilpotent G :=
  fun hn => hxy ((sylowSubgroupsCentraliseEachOther G).1 hn x y h)

lemma s3_card : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
  rw [Nat.card_eq_fintype_card]; decide

lemma s3_x : orderOf (Equiv.swap (0 : Fin 3) 1) = 2 :=
  orderOf_eq_prime (by decide) (by decide)

lemma s3_y : orderOf (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = 3 :=
  orderOf_eq_prime (by decide) (by decide)

lemma s3_not_nilpotent : ¬ Group.IsNilpotent (Equiv.Perm (Fin 3)) :=
  not_nilpotent_of_pair (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)
    (by rw [s3_x, s3_y]; decide) (by unfold Commute SemiconjBy; decide)

/-- A finite group all of whose Sylow subgroups, for the primes dividing its order, are unique is
nilpotent. -/
lemma nilpotent_of_unique {G : Type*} [Group G] [Finite G]
    (h : ∀ p, p.Prime → p ∣ Nat.card G → Nat.card (Sylow p G) = 1) : Group.IsNilpotent G := by
  refine Group.isNilpotent_of_product_of_sylow_group (Sylow.directProductOfNormal fun {p _} P => ?_)
  have hp : p.Prime := Fact.out
  by_cases hd : p ∣ Nat.card G
  · have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.1 (h p hp hd)).1
    exact P.normal_of_subsingleton
  · have : (P : Subgroup G) = ⊥ := by
      apply Subgroup.eq_bot_of_card_eq
      rw [P.card_eq_multiplicity, Nat.factorization_eq_zero_of_not_dvd hd, pow_zero]
    rw [this]; infer_instance

lemma s3_sylow3 : Nat.card (Sylow 3 (Equiv.Perm (Fin 3))) = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨P⟩ := Sylow.nonempty (p := 3) (G := Equiv.Perm (Fin 3))
  have h1 := card_sylow_modEq_one 3 (Equiv.Perm (Fin 3))
  have h2 := P.card_dvd_index
  have hP : Nat.card P = 3 := by
    rw [P.card_eq_multiplicity, s3_card, show (6 : ℕ) = 2 * 3 from rfl,
      Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_three,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 2), zero_add, pow_one]
  have hi : (P : Subgroup (Equiv.Perm (Fin 3))).index = 2 := by
    have := (P : Subgroup (Equiv.Perm (Fin 3))).card_mul_index
    change Nat.card P * _ = _ at this
    rw [hP, s3_card] at this
    omega
  rw [hi] at h2
  rcases (Nat.dvd_prime Nat.prime_two).1 h2 with h | h
  · exact h
  · rw [h] at h1
    exact absurd h1 (by decide)

lemma s3_sylow2 : Nat.card (Sylow 2 (Equiv.Perm (Fin 3))) = 3 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P⟩ := Sylow.nonempty (p := 2) (G := Equiv.Perm (Fin 3))
  have h2 := P.card_dvd_index
  have hP : Nat.card P = 2 := by
    rw [P.card_eq_multiplicity, s3_card, show (6 : ℕ) = 2 * 3 from rfl,
      Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 3), add_zero, pow_one]
  have hi : (P : Subgroup (Equiv.Perm (Fin 3))).index = 3 := by
    have := (P : Subgroup (Equiv.Perm (Fin 3))).card_mul_index
    change Nat.card P * _ = _ at this
    rw [hP, s3_card] at this
    omega
  rw [hi] at h2
  rcases (Nat.dvd_prime Nat.prime_three).1 h2 with h | h
  · refine absurd (nilpotent_of_unique (G := Equiv.Perm (Fin 3)) fun p hp hd => ?_) s3_not_nilpotent
    rw [s3_card, show (6 : ℕ) = 2 * 3 from rfl] at hd
    rcases (Nat.Prime.dvd_mul hp).1 hd with hd | hd
    · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hd]; exact h
    · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 hd]; exact s3_sylow3
  · exact h

abbrev A4 : Subgroup (Equiv.Perm (Fin 4)) := alternatingGroup (Fin 4)

lemma a4_card : Nat.card A4 = 12 := by
  rw [Nat.card_eq_fintype_card]; decide

def a4x : A4 := ⟨Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
def a4y : A4 := ⟨Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩

lemma a4_x : orderOf a4x = 2 := orderOf_eq_prime (by decide) (by decide)
lemma a4_y : orderOf a4y = 3 := orderOf_eq_prime (by decide) (by decide)
lemma a4_nc : ¬ Commute a4x a4y := by unfold Commute SemiconjBy; decide

lemma a4_not_nilpotent : ¬ Group.IsNilpotent A4 :=
  not_nilpotent_of_pair a4x a4y (by rw [a4_x, a4_y]; decide) a4_nc

lemma a4_sylow2 : Nat.card (Sylow 2 A4) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- the elements with `g ^ 2 = 1` form a normal subgroup of order four
  let V : Subgroup A4 :=
    { carrier := {g | g ^ 2 = 1}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb
        revert a b; simp only [Set.mem_setOf_eq]; decide
      inv_mem' := by
        intro a ha
        simpa [inv_pow] using ha }
  have hV : V.Normal := ⟨fun n hn g => by
    change (g * n * g⁻¹) ^ 2 = 1
    have hn' : n ^ 2 = 1 := hn
    rw [_root_.conj_pow, hn']; group⟩
  have cV : Nat.card V = 4 := by
    change Nat.card {g : A4 // g ^ 2 = 1} = 4
    rw [Nat.card_eq_fintype_card]; decide
  have hp : IsPGroup 2 V := IsPGroup.of_card (n := 2) (by rw [cV]; rfl)
  obtain ⟨P, hP⟩ := hp.exists_le_sylow
  have cP : Nat.card P = 4 := by
    rw [P.card_eq_multiplicity, a4_card, show (12 : ℕ) = 2 ^ 2 * 3 from rfl,
      Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 3)]
    rfl
  have e : V = (P : Subgroup A4) :=
    Subgroup.eq_of_le_of_card_ge hP (by change Nat.card P ≤ Nat.card V; rw [cP, cV])
  have : (P : Subgroup A4).Normal := e ▸ hV
  have := Sylow.unique_of_normal P ‹_›
  exact Nat.card_unique

lemma a4_sylow3 : Nat.card (Sylow 3 A4) = 4 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨P⟩ := Sylow.nonempty (p := 3) (G := A4)
  have h1 := card_sylow_modEq_one 3 A4
  have h2 := P.card_dvd_index
  have hP : Nat.card P = 3 := by
    rw [P.card_eq_multiplicity, a4_card, show (12 : ℕ) = 2 ^ 2 * 3 from rfl,
      Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_three,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 2 ^ 2), zero_add, pow_one]
  have hi : (P : Subgroup A4).index = 4 := by
    have := (P : Subgroup A4).card_mul_index
    change Nat.card P * _ = _ at this
    rw [hP, a4_card] at this
    omega
  rw [hi] at h2
  have hle := Nat.le_of_dvd (by norm_num) h2
  have : Nat.card (Sylow 3 A4) ≠ 1 := by
    intro h
    refine a4_not_nilpotent (nilpotent_of_unique fun p hp hd => ?_)
    rw [a4_card, show (12 : ℕ) = 2 * 2 * 3 from rfl] at hd
    rcases (Nat.Prime.dvd_mul hp).1 hd with hd | hd
    · have : p = 2 := by
        rcases (Nat.Prime.dvd_mul hp).1 hd with hd | hd <;>
          exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hd
      subst this; exact a4_sylow2
    · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 hd]; exact h
  unfold Nat.ModEq at h1
  interval_cases hn : Nat.card (Sylow 3 A4) <;> omega

/-- Part (b) of exercise 3. -/
lemma split_off (G : Type*) [Group G] [Finite G] (q : ℕ) (hq : q.Prime)
    (h : ∀ p, p.Prime → p ∣ Nat.card G → p ≠ q → Nat.card (Sylow p G) = 1) :
    ∃ N : Subgroup G, N.Normal ∧ Group.IsNilpotent N ∧
      ∀ Q : Sylow q G, N ⊓ (Q : Subgroup G) = ⊥ ∧
        ∀ g : G, ∃ n ∈ N, ∃ x ∈ (Q : Subgroup G), g = n * x := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  let s := (Nat.card G).primeFactors.erase q
  have pr : ∀ i : s, (i : ℕ).Prime := fun i =>
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase i.2)
  let S : (i : s) → Sylow (i : ℕ) G := fun i => default
  let P : s → Subgroup G := fun i => (S i : Subgroup G)
  have nor : ∀ i, (P i).Normal := fun i => by
    have : Fact (i : ℕ).Prime := ⟨pr i⟩
    have : Subsingleton (Sylow (i : ℕ) G) := (Nat.card_eq_one_iff_unique.1
      (h i (pr i) (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase i.2))
        (Finset.ne_of_mem_erase i.2))).1
    exact (S i).normal_of_subsingleton
  have cardP : ∀ i, Nat.card (P i) = (i : ℕ) ^ (Nat.card G).factorization i := fun i => by
    have : Fact (i : ℕ).Prime := ⟨pr i⟩
    exact (S i).card_eq_multiplicity
  have cop : Pairwise fun i j => Nat.Coprime (Nat.card (P i)) (Nat.card (P j)) := fun i j hij => by
    change Nat.Coprime (Nat.card (P i)) (Nat.card (P j))
    rw [cardP, cardP]
    exact Nat.coprime_pow_primes _ _ (pr i) (pr j) (fun e => hij (Subtype.ext e))
  have comm : Pairwise fun i j => ∀ x y : G, x ∈ P i → y ∈ P j → Commute x y := fun i j hij =>
    Subgroup.commute_of_normal_of_disjoint _ _ (nor i) (nor j)
      (Subgroup.disjoint_of_coprime_natCard (cop hij))
  have : ∀ i, Fintype (P i) := fun i => Fintype.ofFinite _
  have ind : iSupIndep P := Subgroup.independent_of_coprime_order comm
    (fun i j hij => by simpa only [Nat.card_eq_fintype_card] using cop hij)
  let f := Subgroup.noncommPiCoprod comm
  have inj : Function.Injective f := Subgroup.injective_noncommPiCoprod_of_iSupIndep ind
  have nil : ∀ i, Group.IsNilpotent (P i) := fun i => by
    have : Fact (i : ℕ).Prime := ⟨pr i⟩
    exact (S i).isPGroup'.isNilpotent
  have rng : f.range = ⨆ i, P i := Subgroup.noncommPiCoprod_range
  have cardN : Nat.card (⨆ i, P i : Subgroup G) = ∏ i : s, (i : ℕ) ^ (Nat.card G).factorization i := by
    rw [← rng, ← Nat.card_congr (MonoidHom.ofInjective inj).toEquiv, Nat.card_pi]
    exact Finset.prod_congr rfl fun i _ => cardP i
  have hN : (⨆ i, P i).Normal := by
    have := nor
    infer_instance
  refine ⟨⨆ i, P i, hN, ?_, fun Q => ?_⟩
  · have := nil
    have e : (∀ i, P i) ≃* (⨆ i, P i : Subgroup G) :=
      (MonoidHom.ofInjective inj).trans (MulEquiv.subgroupCongr rng)
    exact Group.nilpotent_of_mulEquiv e
  · have total : Nat.card (⨆ i, P i : Subgroup G) * Nat.card Q = Nat.card G := by
      rw [cardN, Q.card_eq_multiplicity,
        Finset.prod_coe_sort s (fun p => p ^ (Nat.card G).factorization p)]
      have full : ∏ p ∈ (Nat.card G).primeFactors, p ^ (Nat.card G).factorization p =
          Nat.card G := by
        simpa only [Finsupp.prod, Nat.support_factorization] using
          Nat.prod_factorization_pow_eq_self (n := Nat.card G) Nat.card_pos.ne'
      by_cases hm : q ∈ (Nat.card G).primeFactors
      · rw [Finset.prod_erase_mul _ (fun p => p ^ (Nat.card G).factorization p) hm, full]
      · have z : (Nat.card G).factorization q = 0 := by
          rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hm
        rw [z, pow_zero, mul_one]
        change ∏ p ∈ (Nat.card G).primeFactors.erase q, p ^ (Nat.card G).factorization p = _
        rw [Finset.erase_eq_of_notMem hm, full]
    have co : Nat.Coprime (Nat.card (⨆ i, P i : Subgroup G)) (Nat.card Q) := by
      rw [cardN, Q.card_eq_multiplicity]
      refine Nat.Coprime.prod_left fun i _ => ?_
      exact Nat.coprime_pow_primes _ _ (pr i) hq (Finset.ne_of_mem_erase i.2)
    refine ⟨disjoint_iff.1 (Subgroup.disjoint_of_coprime_natCard co), fun g => ?_⟩
    have c := Subgroup.isComplement'_of_coprime total co
    obtain ⟨⟨n, x⟩, hnx⟩ := c.surjective g
    exact ⟨n, n.2, x, x.2, hnx.symm⟩

/-- x.grp.nilpotent.finite-characterisation.03.solution -/
theorem unique_sylows_except_one :
    (-- (a) is false: `S₃`
      Nat.card (Sylow 3 (Equiv.Perm (Fin 3))) = 1 ∧ Nat.card (Sylow 2 (Equiv.Perm (Fin 3))) = 3 ∧
      ¬ Group.IsNilpotent (Equiv.Perm (Fin 3))) ∧
    (-- and `A₄`, with the primes exchanged
      Nat.card (Sylow 2 (alternatingGroup (Fin 4))) = 1 ∧
      Nat.card (Sylow 3 (alternatingGroup (Fin 4))) = 4 ∧
      ¬ Group.IsNilpotent (alternatingGroup (Fin 4))) ∧
    (-- (b) is true
      ∀ (G : Type*) [Group G] [Finite G] (q : ℕ), q.Prime →
        (∀ p, p.Prime → p ∣ Nat.card G → p ≠ q → Nat.card (Sylow p G) = 1) →
        ∃ N : Subgroup G, N.Normal ∧ Group.IsNilpotent N ∧
          ∀ Q : Sylow q G, N ⊓ (Q : Subgroup G) = ⊥ ∧
            ∀ g : G, ∃ n ∈ N, ∃ x ∈ (Q : Subgroup G), g = n * x) :=
  ⟨⟨s3_sylow3, s3_sylow2, s3_not_nilpotent⟩, ⟨a4_sylow2, a4_sylow3, a4_not_nilpotent⟩,
    fun G _ _ q hq h => split_off G q hq h⟩

/-! ### Exercise 4 -/

/-- x.grp.nilpotent.finite-characterisation.04.solution -/
theorem coprime_orders_product :
    (∀ (G : Type*) [Group G] [Finite G] [Group.IsNilpotent G] (x y : G),
      (orderOf x).Coprime (orderOf y) → orderOf (x * y) = orderOf x * orderOf y) ∧
    (∃ x y : Equiv.Perm (Fin 3), orderOf x = 2 ∧ orderOf y = 3 ∧ orderOf (x * y) = 2) ∧
    (∀ (G : Type*) [Group G] [Finite G] [Group.IsNilpotent G] (x y : G),
      (orderOf x).Coprime (orderOf y) → IsCyclic (closure ({x, y} : Set G))) := by
  refine ⟨fun G _ _ _ x y h => ?_, ?_, fun G _ _ _ x y h => ?_⟩
  · exact (centralCommutatorOfCoprimeOrder G x y (isOfFinOrder_of_finite x)
      (isOfFinOrder_of_finite y) h).orderOf_mul_eq_mul_orderOf_of_coprime h
  · exact ⟨Equiv.swap (0 : Fin 3) 1, Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2, s3_x, s3_y,
      orderOf_eq_prime (by decide) (by decide)⟩
  · have c : Commute x y := centralCommutatorOfCoprimeOrder G x y (isOfFinOrder_of_finite x)
      (isOfFinOrder_of_finite y) h
    have mem : ∀ a b : G, Commute a b → (orderOf a).Coprime (orderOf b) → a ∈ zpowers (a * b) := by
      intro a b cab hab
      have e : (a * b) ^ orderOf b = a ^ orderOf b := by
        rw [cab.mul_pow, pow_orderOf_eq_one, mul_one]
      obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hab.symm
      have k : (a ^ orderOf b) ^ m ∈ zpowers (a * b) := by
        rw [← e, ← pow_mul]
        exact pow_mem (mem_zpowers (a * b)) _
      rwa [hm] at k
    have : closure ({x, y} : Set G) = zpowers (x * y) := by
      apply le_antisymm
      · rw [closure_le]
        rintro a (rfl | ha)
        · exact mem _ _ c h
        · rw [Set.mem_singleton_iff] at ha
          subst ha
          rw [c.eq]
          exact mem _ _ c.symm h.symm
      · rw [zpowers_le]
        exact mul_mem (subset_closure (by simp)) (subset_closure (by simp))
    rw [this]
    infer_instance

/-! ### Exercise 5 -/

/-- Elements of distinct prime orders commute. -/
def PrimeCommute (G : Type*) [Group G] : Prop :=
  ∀ x y : G, (orderOf x).Prime → (orderOf y).Prime → orderOf x ≠ orderOf y → Commute x y

lemma small_nilpotent (G : Type*) [Group G] [Finite G] (hG : Nat.card G < 12)
    (h : PrimeCommute G) : Group.IsNilpotent G := by
  have pg : ∀ p k : ℕ, p.Prime → Nat.card G = p ^ k → Group.IsNilpotent G := fun p k hp e => by
    have : Fact p.Prime := ⟨hp⟩
    exact (IsPGroup.of_card e).isNilpotent
  have two : ∀ p : ℕ, p.Prime → p ≠ 2 → Nat.card G = 2 * p → Group.IsNilpotent G := by
    intro p hp hne e
    have : Fact p.Prime := ⟨hp⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (e ▸ dvd_mul_right 2 p)
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := G) p (e ▸ dvd_mul_left p 2)
    have c : Commute x y := h x y (hx ▸ Nat.prime_two) (hy ▸ hp) (by rw [hx, hy]; exact hne.symm)
    have o : orderOf (x * y) = Nat.card G := by
      rw [c.orderOf_mul_eq_mul_orderOf_of_coprime, hx, hy, e]
      rw [hx, hy]; exact (Nat.coprime_primes Nat.prime_two hp).2 hne.symm
    have : IsCyclic G := isCyclic_of_orderOf_eq_card _ o
    let : CommGroup G := IsCyclic.commGroup
    infer_instance
  have pos : 0 < Nat.card G := Nat.card_pos
  interval_cases hn : Nat.card G
  · exact pg 2 0 Nat.prime_two (by omega)
  · exact pg 2 1 Nat.prime_two (by omega)
  · exact pg 3 1 Nat.prime_three (by omega)
  · exact pg 2 2 Nat.prime_two (by omega)
  · exact pg 5 1 Nat.prime_five (by omega)
  · exact two 3 Nat.prime_three (by norm_num) (by omega)
  · exact pg 7 1 (by norm_num) (by omega)
  · exact pg 2 3 Nat.prime_two (by omega)
  · exact pg 3 2 Nat.prime_three (by omega)
  · exact two 5 Nat.prime_five (by norm_num) (by omega)
  · exact pg 11 1 (by norm_num) (by omega)

lemma small_orders (G : Type*) [Group G] [Finite G] (hG : Nat.card G < 12)
    (h : ¬ Group.IsNilpotent G) : Nat.card G = 6 ∨ Nat.card G = 10 := by
  have pg : ∀ p k : ℕ, p.Prime → Nat.card G = p ^ k → False := fun p k hp e => by
    have : Fact p.Prime := ⟨hp⟩
    exact h (IsPGroup.of_card e).isNilpotent
  have pos : 0 < Nat.card G := Nat.card_pos
  interval_cases hn : Nat.card G
  · exact (pg 2 0 Nat.prime_two (by omega)).elim
  · exact (pg 2 1 Nat.prime_two (by omega)).elim
  · exact (pg 3 1 Nat.prime_three (by omega)).elim
  · exact (pg 2 2 Nat.prime_two (by omega)).elim
  · exact (pg 5 1 Nat.prime_five (by omega)).elim
  · exact .inl rfl
  · exact (pg 7 1 (by norm_num) (by omega)).elim
  · exact (pg 2 3 Nat.prime_two (by omega)).elim
  · exact (pg 3 2 Nat.prime_three (by omega)).elim
  · exact .inr rfl
  · exact (pg 11 1 (by norm_num) (by omega)).elim

lemma twice_prime_dihedral (G : Type*) [Group G] [Finite G] (p : ℕ) (hp : p = 3 ∨ p = 5)
    (hG : Nat.card G = 2 * p) (h : ¬ Group.IsNilpotent G) : Nonempty (G ≃* DihedralGroup p) := by
  have pp : p.Prime := by rcases hp with rfl | rfl <;> norm_num
  have p2 : p ≠ 2 := by omega
  have : Fact p.Prime := ⟨pp⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (hG ▸ dvd_mul_right 2 p)
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := G) p (hG ▸ dvd_mul_left p 2)
  have idx : (zpowers y).index = 2 := by
    have := (zpowers y).card_mul_index
    rw [Nat.card_zpowers, hy, hG, mul_comm 2] at this
    exact Nat.eq_of_mul_eq_mul_left pp.pos this
  have := normal_of_index_eq_two idx
  have mem : x * y * x⁻¹ ∈ zpowers y := this.conj_mem y (mem_zpowers y) x
  rw [← mem_powers_iff_mem_zpowers] at mem
  obtain ⟨k, hk⟩ := mem
  change y ^ k = x * y * x⁻¹ at hk
  have x2 : x * x = 1 := by rw [← sq, ← hx]; exact pow_orderOf_eq_one x
  have xi : x⁻¹ = x := inv_eq_of_mul_eq_one_right x2
  have kk : y ^ (k % p * (k % p)) = y ^ 1 := by
    have e : y ^ (k * k) = y := by
      rw [pow_mul, hk, _root_.conj_pow, hk, xi]
      calc x * (x * y * x) * x = (x * x) * y * (x * x) := by simp only [mul_assoc]
        _ = y := by rw [x2, one_mul, mul_one]
    rw [pow_one]
    conv_rhs => rw [← e]
    rw [← pow_mod_orderOf y (k * k), hy, Nat.mul_mod]
    rw [← hy, pow_mod_orderOf]
  have m := pow_eq_pow_iff_modEq.1 kk
  rw [hy] at m
  have lt : k % p < p := Nat.mod_lt _ pp.pos
  have val : k % p = 1 ∨ k % p = p - 1 := by
    unfold Nat.ModEq at m
    generalize k % p = t at m lt ⊢
    rcases hp with rfl | rfl <;> interval_cases t <;> simp at m ⊢
  have conj : x * y * x⁻¹ = y ^ (k % p) := by rw [← hk, ← hy, pow_mod_orderOf]
  have inv : x * y * x⁻¹ = y⁻¹ := by
    rcases val with v | v
    · exfalso
      rw [v, pow_one] at conj
      have c : Commute x y := mul_inv_eq_iff_eq_mul.1 conj
      have o : orderOf (x * y) = Nat.card G := by
        rw [c.orderOf_mul_eq_mul_orderOf_of_coprime, hx, hy, hG]
        rw [hx, hy]; exact (Nat.coprime_primes Nat.prime_two pp).2 p2.symm
      have : IsCyclic G := isCyclic_of_orderOf_eq_card _ o
      let : CommGroup G := IsCyclic.commGroup
      exact h inferInstance
    · rw [conj, v]
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← pow_succ, Nat.sub_add_cancel pp.one_le, ← hy]
      exact pow_orderOf_eq_one y
  obtain ⟨_, f, _⟩ := Arche.Lessons.Astra.ClassificationOrderCompleteness1.Dihedral.recognise
    (by omega : 3 ≤ p) hG hy hx inv
  exact ⟨f⟩

lemma dihedral3_s3 : Nonempty (DihedralGroup 3 ≃* Equiv.Perm (Fin 3)) := by
  have hr : orderOf (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = 3 := s3_y
  obtain ⟨_, f, _⟩ := Arche.Lessons.Astra.ClassificationOrderCompleteness1.Dihedral.recognise
    (le_refl 3) s3_card hr s3_x (by decide)
  exact ⟨f.symm⟩

lemma dihedral_reflection (p : ℕ) (hp : p = 3 ∨ p = 5) :
    orderOf (DihedralGroup.sr 0 : DihedralGroup p) = 2 ∧
    orderOf (DihedralGroup.r 1 : DihedralGroup p) = p ∧
    ¬ Commute (DihedralGroup.sr 0 : DihedralGroup p) (DihedralGroup.r 1) := by
  refine ⟨DihedralGroup.orderOf_sr 0, DihedralGroup.orderOf_r_one, ?_⟩
  unfold Commute SemiconjBy
  rcases hp with rfl | rfl <;> decide

open QuaternionGroup in
/-- x.grp.nilpotent.finite-characterisation.05.solution -/
theorem dicyclic_smallest :
    (-- the presentation: `a = a 2`, `b = xa 0` in `QuaternionGroup 3`
      Nat.card (QuaternionGroup 3) = 12 ∧
      (a 2 : QuaternionGroup 3) ^ 3 = 1 ∧ (xa 0 : QuaternionGroup 3) ^ 4 = 1 ∧
      (xa 0 : QuaternionGroup 3) * a 2 * (xa 0)⁻¹ = (a 2)⁻¹ ∧
      closure ({a 2, xa 0} : Set (QuaternionGroup 3)) = ⊤) ∧
    (-- orders, and the two properties
      orderOf (a 2 : QuaternionGroup 3) = 3 ∧ orderOf (xa 0 : QuaternionGroup 3) = 4 ∧
      (∀ g : QuaternionGroup 3, orderOf g = 2 ↔ g = (xa 0) ^ 2) ∧
      (xa 0 : QuaternionGroup 3) ^ 2 ∈ center (QuaternionGroup 3) ∧
      ¬ Commute (xa 0 : QuaternionGroup 3) (a 2) ∧
      PrimeCommute (QuaternionGroup 3) ∧ ¬ Group.IsNilpotent (QuaternionGroup 3)) ∧
    (-- no smaller group works
      ∀ (G : Type*) [Group G] [Finite G], Nat.card G < 12 → PrimeCommute G →
        Group.IsNilpotent G) ∧
    (-- the elements of `QuaternionGroup 3` and their orders
      (∀ i : Fin 3, orderOf ((a 2 : QuaternionGroup 3) ^ (i : ℕ) * xa 0) = 4 ∧
        orderOf ((a 2 : QuaternionGroup 3) ^ (i : ℕ) * xa 0 ^ 3) = 4 ∧
        (i ≠ 0 → orderOf ((a 2 : QuaternionGroup 3) ^ (i : ℕ) * xa 0 ^ 2) = 6)) ∧
      orderOf ((xa 0 : QuaternionGroup 3) ^ 2) = 2 ∧
      orderOf ((a 2 : QuaternionGroup 3) ^ 2) = 3) ∧
    (-- the non-nilpotent groups of order less than 12
      (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 12 → ¬ Group.IsNilpotent G →
        Nonempty (G ≃* Equiv.Perm (Fin 3)) ∨ Nonempty (G ≃* DihedralGroup 5)) ∧
      ∀ p : ℕ, p = 3 ∨ p = 5 →
        orderOf (DihedralGroup.sr 0 : DihedralGroup p) = 2 ∧
        orderOf (DihedralGroup.r 1 : DihedralGroup p) = p ∧
        ¬ Commute (DihedralGroup.sr 0 : DihedralGroup p) (DihedralGroup.r 1)) ∧
    (-- the other non-nilpotent groups of order 12
      (∀ (G : Type*) [Group G], Nat.card G = 12 → ¬ Group.IsNilpotent G →
        Nonempty (G ≃* DihedralGroup 6) ∨ Nonempty (G ≃* QuaternionGroup 3) ∨
          Nonempty (G ≃* alternatingGroup (Fin 4))) ∧
      ¬ PrimeCommute (alternatingGroup (Fin 4)) ∧ ¬ PrimeCommute (DihedralGroup 6)) := by
  have o3 : orderOf (a 2 : QuaternionGroup 3) = 3 := orderOf_eq_prime (by decide) (by decide)
  have o4 : orderOf (xa 0 : QuaternionGroup 3) = 4 :=
    orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
  have nc : ¬ Commute (xa 0 : QuaternionGroup 3) (a 2) := by unfold Commute SemiconjBy; decide
  have cq : Nat.card (QuaternionGroup 3) = 12 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have invol : ∀ g : QuaternionGroup 3, orderOf g = 2 ↔ g = (xa 0) ^ 2 := by
    intro g
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [orderOf_eq_prime_iff]
    revert g; decide
  have pc : PrimeCommute (QuaternionGroup 3) := by
    have key : ∀ x y : QuaternionGroup 3, x ^ 2 = 1 → Commute x y := by
      unfold Commute SemiconjBy; decide
    have key3 : ∀ x y : QuaternionGroup 3, x ^ 3 = 1 → y ^ 3 = 1 → Commute x y := by
      unfold Commute SemiconjBy; decide
    have cases : ∀ g : QuaternionGroup 3, (orderOf g).Prime → orderOf g = 2 ∨ orderOf g = 3 := by
      intro g hg
      have d : orderOf g ∣ 2 ^ 2 * 3 := by
        have := orderOf_dvd_natCard g
        rwa [cq] at this
      rcases (Nat.Prime.dvd_mul hg).1 d with d | d
      · exact .inl ((Nat.prime_dvd_prime_iff_eq hg Nat.prime_two).1 (hg.dvd_of_dvd_pow d))
      · exact .inr ((Nat.prime_dvd_prime_iff_eq hg Nat.prime_three).1 d)
    intro x y hx hy hne
    rcases cases x hx with ex | ex
    · exact key x y (ex ▸ pow_orderOf_eq_one x)
    rcases cases y hy with ey | ey
    · exact (key y x (ey ▸ pow_orderOf_eq_one y)).symm
    · exact absurd (ex.trans ey.symm) hne
  have nn : ¬ Group.IsNilpotent (QuaternionGroup 3) :=
    not_nilpotent_of_pair (xa 0 : QuaternionGroup 3) (a 2) (by rw [o3, o4]; decide) nc
  refine ⟨⟨cq, by decide, by decide, by decide, ?_⟩,
    ⟨o3, o4, invol, ?_, nc, pc, nn⟩, fun G _ _ => small_nilpotent G, ⟨?_, ?_, ?_⟩,
    ⟨?_, dihedral_reflection⟩, ?_, ?_, ?_⟩
  · have gen : ∀ g : QuaternionGroup 3, ∃ i : Fin 3, ∃ j : Fin 4, g = (a 2) ^ (i : ℕ) * (xa 0) ^ (j : ℕ) := by
      decide
    rw [eq_top_iff]
    intro g _
    obtain ⟨i, j, rfl⟩ := gen g
    exact mul_mem (pow_mem (subset_closure (by simp)) _) (pow_mem (subset_closure (by simp)) _)
  · rw [mem_center_iff]; decide
  · have e := orderOf_eq_ord (G := QuaternionGroup 3) 13 (by decide +kernel)
    simp only [e]
    decide +kernel
  · exact (invol _).2 rfl
  · exact orderOf_eq_prime (by decide) (by decide)
  · intro G _ _ hG hn
    rcases small_orders G hG hn with c | c
    · obtain ⟨f⟩ := twice_prime_dihedral G 3 (.inl rfl) c hn
      obtain ⟨g⟩ := dihedral3_s3
      exact .inl ⟨f.trans g⟩
    · exact .inr (twice_prime_dihedral G 5 (.inr rfl) c hn)
  · intro G _ hG hn
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    rcases Arche.Lessons.Astra.ClassificationOrderCompleteness1.Six.completeness hG with
      ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | h | h | ⟨⟨e⟩⟩
    · refine absurd ?_ hn
      let : CommGroup G :=
        { ‹Group G› with mul_comm := fun x y => e.injective (by rw [map_mul, map_mul, mul_comm]) }
      infer_instance
    · refine absurd ?_ hn
      let : CommGroup G :=
        { ‹Group G› with mul_comm := fun x y => e.injective (by rw [map_mul, map_mul, mul_comm]) }
      infer_instance
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨e⟩)
  · intro h
    exact a4_nc (h a4x a4y (a4_x ▸ Nat.prime_two) (a4_y ▸ Nat.prime_three)
      (by rw [a4_x, a4_y]; decide))
  · intro h
    have ox : orderOf (DihedralGroup.sr 0 : DihedralGroup 6) = 2 := DihedralGroup.orderOf_sr 0
    have oy : orderOf (DihedralGroup.r 2 : DihedralGroup 6) = 3 :=
      orderOf_eq_prime (by decide) (by decide)
    have c := h (DihedralGroup.sr 0) (DihedralGroup.r 2) (ox ▸ Nat.prime_two)
      (oy ▸ Nat.prime_three) (by rw [ox, oy]; decide)
    exact (show ¬ Commute (DihedralGroup.sr 0 : DihedralGroup 6) (DihedralGroup.r 2) by
      unfold Commute SemiconjBy; decide) c

/-! ### Exercise 6 -/

/-- x.grp.nilpotent.finite-characterisation.06.solution -/
theorem two_generator (G : Type*) [Group G] [Finite G] :
    Group.IsNilpotent G ↔ ∀ x y : G, Group.IsNilpotent (closure ({x, y} : Set G)) := by
  constructor
  · intro _ x y
    infer_instance
  · intro h
    refine (sylowSubgroupsCentraliseEachOther G).2 fun x y hxy => ?_
    have := h x y
    let a : closure ({x, y} : Set G) := ⟨x, subset_closure (by simp)⟩
    let b : closure ({x, y} : Set G) := ⟨y, subset_closure (by simp)⟩
    have c : Commute a b := (sylowSubgroupsCentraliseEachOther _).1 this a b
      (by simpa only [a, b, Subgroup.orderOf_mk] using hxy)
    exact congrArg Subtype.val c.eq

/-! ### Exercise 7 -/

lemma through_equiv {A B : Type*} [Group A] [Group B] [Finite B] (e : A ≃* B) (p : ℕ)
    [Fact p.Prime] (x : A) (h : ∀ S : Sylow p A, x ∈ S) (T : Sylow p B) : e x ∈ T := by
  have := h (T.mapSurjective (f := e.symm.toMonoidHom) e.symm.surjective)
  change x ∈ (T : Subgroup B).map e.symm.toMonoidHom at this
  obtain ⟨t, ht, rfl⟩ := this
  simpa using ht

lemma up_normal {K : Type*} [Group K] [Finite K] (N : Subgroup K) [N.Normal] (p : ℕ)
    [Fact p.Prime] (x : N) (h : ∀ Q : Sylow p N, x ∈ Q) (S : Sylow p K) : (x : K) ∈ S := by
  obtain ⟨Q⟩ := Sylow.nonempty (p := p) (G := N)
  obtain ⟨T, hT⟩ := (Q.isPGroup'.map N.subtype).exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq K T S
  have := through_equiv (MulAut.conjNormal (H := N) g⁻¹) p x h Q
  have mem : ((MulAut.conjNormal (H := N) g⁻¹ x : N) : K) ∈ (T : Subgroup K) :=
    hT ⟨_, this, rfl⟩
  rw [MulAut.conjNormal_apply, inv_inv] at mem
  rw [← hg]
  change (x : K) ∈ MulAut.conj g • (T : Subgroup K)
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  simpa [MulAut.smul_def, MulAut.conj_inv_apply] using mem

lemma mem_every_sylow {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (x : G)
    (hx : IsPGroup p (zpowers x)) (hs : (zpowers x).IsSubnormal) (S : Sylow p G) : x ∈ S := by
  obtain ⟨n, f, mono, norm, f0, fn⟩ := hs.exists_chain
  have mem : ∀ i, x ∈ f i := fun i =>
    mono (Nat.zero_le i) (f0 ▸ mem_zpowers x)
  have key : ∀ i, ∀ T : Sylow p (f i), (⟨x, mem i⟩ : f i) ∈ T := by
    intro i
    induction i with
    | zero =>
      intro T
      have P0 : IsPGroup p (f 0) := f0.symm ▸ hx
      have top : (T : Subgroup (f 0)) = ⊤ :=
        T.is_maximal'.eq_of_le (P0.to_subgroup ⊤) le_top
      change _ ∈ (T : Subgroup (f 0))
      rw [top]; trivial
    | succ i ih =>
      intro T
      have le : f i ≤ f (i + 1) := mono (Nat.le_succ i)
      have := norm i
      let e := (Subgroup.subgroupOfEquivOfLe le).symm
      have h := through_equiv e p _ ih
      exact up_normal ((f i).subgroupOf (f (i + 1))) p _ h T
  have top : f n = ⊤ := fn
  have e : f n ≃* G := (MulEquiv.subgroupCongr top).trans Subgroup.topEquiv
  have := through_equiv ((MulEquiv.subgroupCongr top).trans Subgroup.topEquiv) p _ (key n) S
  exact this

/-- x.grp.nilpotent.finite-characterisation.07.solution -/
theorem cyclic_subnormal (G : Type*) [Group G] [Finite G]
    (h : ∀ x : G, (∃ p k : ℕ, p.Prime ∧ orderOf x = p ^ k) → (zpowers x).IsSubnormal) :
    Group.IsNilpotent G := by
  refine Group.isNilpotent_of_product_of_sylow_group (Sylow.directProductOfNormal fun {p _} P => ?_)
  have hp : p.Prime := Fact.out
  have : Subsingleton (Sylow p G) := by
    refine ⟨fun S T => ?_⟩
    have le : (T : Subgroup G) ≤ S := by
      intro x hx
      obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.1 T.isPGroup' ⟨x, hx⟩
      rw [Subgroup.orderOf_mk] at hk
      exact mem_every_sylow p x (IsPGroup.of_card (n := k) (by rw [Nat.card_zpowers, hk]))
        (h x ⟨p, k, hp, hk⟩) S
    exact Sylow.ext (T.is_maximal'.eq_of_le S.isPGroup' le).symm
  exact P.normal_of_subsingleton

/-! ### Exercise 8 -/

abbrev G8 := Multiplicative (ZMod 3) × DihedralGroup 4

def c8 : G8 := (Multiplicative.ofAdd 1, 1)
def r8 : G8 := (1, .r 1)
def s8 : G8 := (1, .sr 0)
def z8 : G8 := (1, .r 2)

lemma coatom_of_prime_index {G : Type*} [Group G] (H : Subgroup G) (hp : H.index.Prime) :
    IsCoatom H := by
  refine ⟨fun h => ?_, fun K hK => ?_⟩
  · rw [h, index_top] at hp; exact Nat.not_prime_one hp
  · have d := Subgroup.relIndex_mul_index hK.le
    rcases (Nat.dvd_prime hp).1 (Dvd.intro_left _ d) with e | e
    · exact index_eq_one.1 e
    · rw [e] at d
      have : H.relIndex K = 1 := Nat.eq_of_mul_eq_mul_right hp.pos (d.trans (one_mul _).symm)
      exact absurd (relIndex_eq_one.1 this) hK.not_ge

/-- The image of `r^i` or `s r^i`, for the automorphism given by `(u, j)`. -/
def dmap (u : Bool) (j : ZMod 4) : DihedralGroup 4 → DihedralGroup 4
  | .r i => .r (if u then -i else i)
  | .sr i => .sr (j + if u then -i else i)

def cmap (a : Bool) (t : Multiplicative (ZMod 3)) : Multiplicative (ZMod 3) := if a then t⁻¹ else t

def gmap (a u : Bool) (j : ZMod 4) (g : G8) : G8 := (cmap a g.1, dmap u j g.2)

lemma cmap_mul (a : Bool) (x y : Multiplicative (ZMod 3)) : cmap a (x * y) = cmap a x * cmap a y := by
  cases a <;> simp [cmap, mul_comm]

lemma dmap_mul : ∀ (u : Bool) (j : ZMod 4) (x y : DihedralGroup 4),
    dmap u j (x * y) = dmap u j x * dmap u j y := by decide +kernel

lemma gmap_bij : ∀ (a u : Bool) (j : ZMod 4), Function.Injective (gmap a u j) := by
  have h : ∀ (u : Bool) (j : ZMod 4), Function.Injective (dmap u j) := by
    unfold Function.Injective; decide +kernel
  intro a u j x y e
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  refine Prod.ext ?_ (h u j e2)
  cases a <;> simpa [gmap, cmap] using e1

noncomputable def aut (t : Bool × Bool × ZMod 4) : MulAut G8 :=
  MulEquiv.ofBijective (MonoidHom.mk' (gmap t.1 t.2.1 t.2.2) fun x y =>
      Prod.ext (cmap_mul _ _ _) (dmap_mul _ _ _ _))
    ⟨gmap_bij _ _ _, Finite.surjective_of_injective (gmap_bij _ _ _)⟩

lemma aut_apply (t : Bool × Bool × ZMod 4) (g : G8) : aut t g = gmap t.1 t.2.1 t.2.2 g := rfl

lemma card_aut : Nat.card (MulAut G8) = 16 := by
  have inj : Function.Injective aut := by
    intro t t' e
    have h : ∀ g, gmap t.1 t.2.1 t.2.2 g = gmap t'.1 t'.2.1 t'.2.2 g := fun g => by
      rw [← aut_apply, ← aut_apply, e]
    have key : ∀ t t' : Bool × Bool × ZMod 4,
        gmap t.1 t.2.1 t.2.2 c8 = gmap t'.1 t'.2.1 t'.2.2 c8 →
        gmap t.1 t.2.1 t.2.2 r8 = gmap t'.1 t'.2.1 t'.2.2 r8 →
        gmap t.1 t.2.1 t.2.2 s8 = gmap t'.1 t'.2.1 t'.2.2 s8 → t = t' := by decide +kernel
    exact key t t' (h _) (h _) (h _)
  have sur : Function.Surjective aut := by
    intro α
    have kc : ∀ y : G8, y ^ 3 = 1 → y ≠ 1 → y = gmap false false 0 c8 ∨ y = gmap true false 0 c8 := by
      decide +kernel
    set_option synthInstance.maxSize 4000 in
    have krs : ∀ y w : G8, y ^ 4 = 1 → y ^ 2 ≠ 1 → w ^ 2 = 1 → w * y ≠ y * w →
        ∃ u : Bool, ∃ j : ZMod 4, y = (1, dmap u j (.r 1)) ∧ w = (1, dmap u j (.sr 0)) := by
      decide +kernel
    have ne : ∀ (g : G8) (n : ℕ), g ^ n ≠ 1 → (α g) ^ n ≠ 1 := fun g n h e =>
      h (α.injective (by rw [map_pow, map_one]; exact e))
    have eq : ∀ (g : G8) (n : ℕ), g ^ n = 1 → (α g) ^ n = 1 := fun g n h => by
      rw [← map_pow, h, map_one]
    have hc := kc (α c8) (eq _ _ (by decide)) (by
      intro e
      exact (by decide : c8 ≠ 1) (α.injective (by rw [e, map_one])))
    have ncom : α s8 * α r8 ≠ α r8 * α s8 := by
      rw [← map_mul, ← map_mul]
      exact fun e => (by decide : s8 * r8 ≠ r8 * s8) (α.injective e)
    obtain ⟨u, j, hr, hs⟩ := krs (α r8) (α s8) (eq _ _ (by decide)) (ne _ _ (by decide))
      (eq _ _ (by decide)) ncom
    have dense : closure ({c8, r8, s8} : Set G8) = ⊤ := by
      have gen : ∀ g : G8, ∃ k : Fin 3, ∃ i : Fin 4, ∃ e : Fin 2,
          g = c8 ^ (k : ℕ) * r8 ^ (i : ℕ) * s8 ^ (e : ℕ) := by decide +kernel
      rw [eq_top_iff]
      intro g _
      obtain ⟨k, i, e, rfl⟩ := gen g
      exact mul_mem (mul_mem (pow_mem (subset_closure (by simp)) _)
        (pow_mem (subset_closure (by simp)) _)) (pow_mem (subset_closure (by simp)) _)
    have fin : ∀ a : Bool, α c8 = gmap a false 0 c8 → ∃ t, aut t = α := by
      intro a ha
      refine ⟨(a, u, j), ?_⟩
      have : (aut (a, u, j)).toMonoidHom = α.toMonoidHom := by
        refine MonoidHom.eq_of_eqOn_dense dense ?_
        have h1 : ∀ (a u : Bool) (j : ZMod 4), gmap a u j c8 = gmap a false 0 c8 := by
          decide +kernel
        have h2 : ∀ (a u : Bool) (j : ZMod 4), gmap a u j r8 = (1, dmap u j (.r 1)) := by
          decide +kernel
        have h3 : ∀ (a u : Bool) (j : ZMod 4), gmap a u j s8 = (1, dmap u j (.sr 0)) := by
          decide +kernel
        rintro g (rfl | rfl | hg)
        · change gmap a u j c8 = α c8
          rw [h1, ha]
        · change gmap a u j r8 = α r8
          rw [h2, hr]
        · rw [Set.mem_singleton_iff] at hg
          subst hg
          change gmap a u j s8 = α s8
          rw [h3, hs]
      exact MulEquiv.ext fun g => DFunLike.congr_fun this g
    rcases hc with hc | hc
    · exact fin false hc
    · exact fin true hc
  rw [← Nat.card_congr (Equiv.ofBijective aut ⟨inj, sur⟩), Nat.card_eq_fintype_card]
  rfl

lemma mem_z (g : G8) : g ∈ zpowers z8 ↔ g = 1 ∨ g = z8 := by
  have z2 : z8 ^ 2 = 1 := by decide
  constructor
  · rintro ⟨k, rfl⟩
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left
      change z8 ^ (m + m) = 1
      rw [← two_mul, zpow_mul, show z8 ^ (2 : ℤ) = 1 from z2, one_zpow]
    · right
      change z8 ^ (2 * m + 1) = z8
      rw [zpow_add_one, zpow_mul, show z8 ^ (2 : ℤ) = 1 from z2, one_zpow, one_mul]
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact mem_zpowers _

lemma card_z : Nat.card (zpowers z8) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.card_zpowers]
  exact orderOf_eq_prime (by decide) (by decide)

lemma derived8 : commutator G8 = zpowers z8 := by
  apply le_antisymm
  · rw [_root_.commutator_def, Subgroup.commutator_le]
    intro x _ y _
    rw [mem_z]
    have k : ∀ x y : G8, x * y * x⁻¹ * y⁻¹ = 1 ∨ x * y * x⁻¹ * y⁻¹ = z8 := by decide +kernel
    exact k x y
  · rw [zpowers_le]
    have : z8 = ⁅r8, s8⁆ := by rw [commutatorElement_def]; decide
    rw [this, _root_.commutator_def]
    exact Subgroup.commutator_mem_commutator (mem_top _) (mem_top _)

/-- A character of `D₄` onto the group of order two. -/
def char1 : DihedralGroup 4 →* Multiplicative (ZMod 2) :=
  MonoidHom.mk' (fun d => match d with
    | .r _ => 1
    | .sr _ => Multiplicative.ofAdd 1) (by decide +kernel)

def char2 : DihedralGroup 4 →* Multiplicative (ZMod 2) :=
  MonoidHom.mk' (fun d => match d with
    | .r i => Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) i)
    | .sr i => Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) i)) (by decide +kernel)

lemma ker_coatom {H : Type*} [Group H] (f : G8 →* H) (hf : Function.Surjective f)
    (hp : (Nat.card H).Prime) : IsCoatom f.ker := by
  apply coatom_of_prime_index
  rwa [Subgroup.index_ker, MonoidHom.range_eq_top.2 hf, Subgroup.card_top]

lemma frattini8 : frattini G8 = zpowers z8 := by
  apply le_antisymm
  · intro g hg
    have c2 : (Nat.card (Multiplicative (ZMod 2))).Prime := by
      rw [show Nat.card (Multiplicative (ZMod 2)) = 2 from Nat.card_zmod 2]; exact Nat.prime_two
    have c3 : (Nat.card (Multiplicative (ZMod 3))).Prime := by
      rw [show Nat.card (Multiplicative (ZMod 3)) = 3 from Nat.card_zmod 3]; exact Nat.prime_three
    have s1 : Function.Surjective (char1.comp (MonoidHom.snd (Multiplicative (ZMod 3)) _)) := by
      unfold Function.Surjective; decide +kernel
    have s2 : Function.Surjective (char2.comp (MonoidHom.snd (Multiplicative (ZMod 3)) _)) := by
      unfold Function.Surjective; decide +kernel
    have h1 := frattini_le_coatom (ker_coatom (MonoidHom.fst _ (DihedralGroup 4))
      Prod.fst_surjective c3) hg
    have h2 := frattini_le_coatom (ker_coatom _ s1 c2) hg
    have h3 := frattini_le_coatom (ker_coatom _ s2 c2) hg
    rw [mem_z]
    have key : ∀ g : G8, g.1 = 1 → char1 g.2 = 1 → char2 g.2 = 1 → g = 1 ∨ g = z8 := by
      decide +kernel
    exact key g h1 h2 h3
  · rw [zpowers_le, frattini, Order.radical]
    simp only [Subgroup.mem_iInf]
    intro M (hM : IsCoatom M)
    by_contra hz
    have top : M ⊔ zpowers z8 = ⊤ := hM.2 _ (lt_of_le_of_ne le_sup_left fun e =>
      hz (e ▸ Subgroup.mem_sup_right (mem_zpowers z8)))
    have : (zpowers z8).Normal := by
      refine ⟨fun a ha g => ?_⟩
      rw [mem_z] at ha ⊢
      rcases ha with rfl | rfl
      · left; group
      · right
        have : ∀ g : G8, g * z8 * g⁻¹ = z8 := by decide +kernel
        exact this g
    have : r8 ∈ M ⊔ zpowers z8 := top ▸ mem_top _
    obtain ⟨m, hm, w, hw, e⟩ := mem_sup_of_normal_right.1 this
    rw [mem_z] at hw
    have sq : m ^ 2 = z8 := by
      have k : ∀ m : G8, (m * 1 = r8 ∨ m * z8 = r8) → m ^ 2 = z8 := by decide +kernel
      apply k
      rcases hw with rfl | rfl
      · exact .inl e
      · exact .inr e
    exact hz (sq ▸ pow_mem hm 2)

/-- x.grp.nilpotent.finite-characterisation.08.solution -/
theorem invariants_c3_d4 :
    Nat.card (center G8) = 6 ∧ Nat.card (commutator G8) = 2 ∧ Nat.card (frattini G8) = 2 ∧
    Nat.card (MulAut G8) = 16 ∧
    (∀ g : G8, g ∈ center G8 ↔ g.2 = 1 ∨ g.2 = .r 2) ∧
    commutator G8 = zpowers z8 ∧ frattini G8 = zpowers z8 := by
  have hc : ∀ g : G8, g ∈ center G8 ↔ g.2 = 1 ∨ g.2 = .r 2 := by
    intro g
    rw [mem_center_iff]
    revert g
    decide +kernel
  refine ⟨?_, derived8 ▸ card_z, frattini8 ▸ card_z, card_aut, hc, derived8, frattini8⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight hc), Nat.card_eq_fintype_card]
  decide +kernel

/-! ### Exercise 9 -/

open QuaternionGroup in
/-- x.grp.nilpotent.finite-characterisation.09.solution -/
theorem flaw_in_step_four :
    (-- steps (1) to (3)
      ∀ (G : Type*) [Group G] (H K : Subgroup G), H.Normal → K.Normal → ∀ h ∈ H, ∀ k ∈ K,
        h⁻¹ * k⁻¹ * h * k ∈ H ⊓ K) ∧
    (-- step (5), with the hypothesis that replaces step (4)
      ∀ (G : Type*) [Group G] (H K : Subgroup G), H.Normal → K.Normal → H ⊓ K = ⊥ →
        ∀ h ∈ H, ∀ k ∈ K, h * k = k * h) ∧
    (-- Sylow subgroups for different primes meet trivially
      ∀ (G : Type*) [Group G] (p q : ℕ), p.Prime → q.Prime → p ≠ q → ∀ (P : Sylow p G)
        (Q : Sylow q G), (P : Subgroup G) ⊓ (Q : Subgroup G) = ⊥) ∧
    (-- the counterexample in `Q₈`, with `i = a 1`, `j = xa 0`
      (zpowers (a 1 : QuaternionGroup 2)).Normal ∧ (zpowers (xa 0 : QuaternionGroup 2)).Normal ∧
      (zpowers (a 1 : QuaternionGroup 2)).index = 2 ∧
      (zpowers (xa 0 : QuaternionGroup 2)).index = 2 ∧
      (∀ g, g ∈ zpowers (a 1 : QuaternionGroup 2) ⊓ zpowers (xa 0) ↔ g = 1 ∨ g = a 2) ∧
      (a 2 : QuaternionGroup 2) ≠ 1 ∧
      (a 1 : QuaternionGroup 2)⁻¹ * (xa 0)⁻¹ * a 1 * xa 0 = a 2) ∧
    (-- and in `S₃` with `H = K = G`
      Equiv.swap (0 : Fin 3) 1 * (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ≠
        (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) * Equiv.swap (0 : Fin 3) 1) := by
  have mem : ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (x g : G) (n : ℕ), 0 < n →
      x ^ n = 1 → (g ∈ zpowers x ↔ ∃ k : Fin n, x ^ (k : ℕ) = g) := by
    intro G _ _ _ x g n hn hx
    constructor
    · rintro ⟨k, rfl⟩
      have h0 : 0 ≤ k % (n : ℤ) := Int.emod_nonneg _ (by omega)
      have h1 : k % (n : ℤ) < n := Int.emod_lt_of_pos _ (by omega)
      refine ⟨⟨(k % (n : ℤ)).toNat, by omega⟩, ?_⟩
      change x ^ (k % (n : ℤ)).toNat = x ^ k
      rw [← zpow_natCast, Int.toNat_of_nonneg h0, zpow_eq_zpow_emod' k hx]
    · rintro ⟨k, rfl⟩
      exact pow_mem (mem_zpowers x) _
  have ma : ∀ g : QuaternionGroup 2, g ∈ zpowers (a 1 : QuaternionGroup 2) ↔
      ∃ k : Fin 4, (a 1 : QuaternionGroup 2) ^ (k : ℕ) = g :=
    fun g => mem _ _ g 4 (by norm_num) (by decide)
  have mx : ∀ g : QuaternionGroup 2, g ∈ zpowers (xa 0 : QuaternionGroup 2) ↔
      ∃ k : Fin 4, (xa 0 : QuaternionGroup 2) ^ (k : ℕ) = g :=
    fun g => mem _ _ g 4 (by norm_num) (by decide)
  have c8' : Nat.card (QuaternionGroup 2) = 8 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have idx : ∀ x : QuaternionGroup 2, orderOf x = 4 → (zpowers x).index = 2 := by
    intro x hx
    have := (zpowers x).card_mul_index
    rw [Nat.card_zpowers, hx, c8'] at this
    omega
  have ia := idx (a 1) (orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide))
  have ix := idx (xa 0) (orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide))
  refine ⟨?_, ?_, ?_, ⟨normal_of_index_eq_two ia, normal_of_index_eq_two ix, ia, ix, ?_,
    by decide, by decide⟩, by decide⟩
  · intro G _ H K hH hK h hh k hk
    refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
    · have := hH.conj_mem h hh k⁻¹
      rw [inv_inv] at this
      simpa only [mul_assoc] using mul_mem (inv_mem hh) this
    · have := hK.conj_mem k⁻¹ (inv_mem hk) h⁻¹
      rw [inv_inv] at this
      exact mul_mem this hk
  · intro G _ H K hH hK e h hh k hk
    exact (Subgroup.commute_of_normal_of_disjoint H K hH hK (disjoint_iff.2 e) h k hh hk).eq
  · intro G _ p q hp hq hne P Q
    have : Fact p.Prime := ⟨hp⟩
    have : Fact q.Prime := ⟨hq⟩
    exact disjoint_iff.1 (IsPGroup.disjoint_of_ne p q hne _ _ P.isPGroup' Q.isPGroup')
  · intro g
    rw [mem_inf, ma, mx]
    revert g
    decide

end Arche.Lessons.Sol.L6.B22
