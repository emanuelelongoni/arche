import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic
import Arche.Lessons.GroupProofs.Order.OreDistributive

/-! # One maximal subgroup, and groups whose subgroups form a chain

Two proofs of the order cluster. A non-trivial finite group has exactly one maximal subgroup when it is
cyclic of prime power order. An arbitrary group has its subgroups in a chain exactly when it is cyclic
of prime power order or a Prüfer group. -/

namespace Arche.Lessons.GroupProofs.Order.ChainsOfSubgroups

open Subgroup
open Arche.Lessons.GroupProofs.Order.OreDistributive (exists_index)

universe u

/-! ## One maximal subgroup -/

/-- In a finite cyclic group the maximal subgroups are those of prime index: subgroups are compared
through the divisors of the order. -/
theorem maximal_iff_index_prime {C : Type u} [Group C] [Finite C] [IsCyclic C] (M : Subgroup C) :
    IsCoatom M ↔ M.index.Prime := by
  constructor
  · intro hM
    have h1 : M.index ≠ 1 := fun h => hM.1 (index_eq_one.mp h)
    by_contra hp
    have h2 : 2 ≤ M.index := by
      have := M.index_ne_zero_of_finite
      omega
    obtain ⟨a, ha, ha1, han⟩ := Nat.exists_dvd_of_not_prime h2 hp
    obtain ⟨K, hK⟩ := exists_index (ha.trans M.index_dvd_card)
    have hMK : M ≤ K := IsCyclic.subgroup_le_iff_index_dvd.mpr (hK ▸ ha)
    rcases hM.le_iff.mp hMK with e | e
    · exact ha1 (by rw [← hK, e, index_top])
    · exact han (by rw [← hK, e])
  · intro hp
    refine ⟨fun h => hp.ne_one (by rw [h, index_top]), fun K hK => ?_⟩
    rcases (Nat.dvd_prime hp).mp (IsCyclic.subgroup_le_iff_index_dvd.mp hK.le) with h | h
    · exact index_eq_one.mp h
    · exact absurd (IsCyclic.subgroup_eq_iff_index_eq.mpr h.symm) hK.ne

/-- The number of maximal subgroups of a finite cyclic group is the number of primes dividing the
order: the index is a bijection from the first set onto the second. -/
theorem count_maximal (C : Type u) [Group C] [Finite C] [IsCyclic C] :
    {M : Subgroup C | IsCoatom M}.ncard = (Nat.card C).primeFactors.card := by
  have im : (fun M : Subgroup C => M.index) '' {M | IsCoatom M} = (Nat.card C).primeFactors := by
    ext p
    simp only [Set.mem_image, Set.mem_ofPred_eq, maximal_iff_index_prime, Finset.mem_coe,
      Nat.mem_primeFactors]
    constructor
    · rintro ⟨M, hM, rfl⟩
      exact ⟨hM, M.index_dvd_card, Nat.card_pos.ne'⟩
    · rintro ⟨hp, hd, -⟩
      obtain ⟨M, hM⟩ := exists_index hd
      exact ⟨M, hM ▸ hp, hM⟩
  have inj : Set.InjOn (fun M : Subgroup C => M.index) {M | IsCoatom M} :=
    fun M _ N _ h => IsCyclic.subgroup_eq_iff_index_eq.mpr h
  rw [← Set.ncard_coe_finset, ← im, inj.ncard_image]

/-- The subgroups of a cyclic group of prime power order are comparable, because the powers of `p`
are comparable for divisibility. -/
theorem cyclic_chain {G : Type u} [Group G] [IsCyclic G] {p k : ℕ} (hp : p.Prime)
    (hc : Nat.card G = p ^ k) (H K : Subgroup G) : H ≤ K ∨ K ≤ H := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hc]; exact pow_ne_zero _ hp.ne_zero)
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).mp (hc ▸ H.card_subgroup_dvd_card)
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp (hc ▸ K.card_subgroup_dvd_card)
  rw [IsCyclic.subgroup_le_iff_card_dvd, IsCyclic.subgroup_le_iff_card_dvd, hi, hj]
  exact (le_total i j).imp (pow_dvd_pow p) (pow_dvd_pow p)

/-- `grp.order.one-maximal-subgroup.proof-an-element-outside-generates`. The four statements are
proved in the round 4, 3, 2, 1, 4. In the last step an element outside the only maximal subgroup
generates the group, and the maximal subgroups of a cyclic group are counted. -/
theorem an_element_outside_generates (G : Type u) [Group G] [Finite G] [Nontrivial G] :
    [∃! M : Subgroup G, IsCoatom M,
      ∃ M : Subgroup G, M ≠ ⊤ ∧ ∀ H : Subgroup G, H ≠ ⊤ → H ≤ M,
      ∀ H K : Subgroup G, H ≤ K ∨ K ≤ H,
      ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ IsCyclic G ∧ Nat.card G = p ^ k].TFAE ∧
    (∀ p k : ℕ, p.Prime → 1 ≤ k → IsCyclic G → Nat.card G = p ^ k →
      ∀ M : Subgroup G, IsCoatom M → M.index = p) ∧
    ∀ (C : Type u) [Group C] [Finite C] [IsCyclic C],
      {M : Subgroup C | IsCoatom M}.ncard = (Nat.card C).primeFactors.card := by
  refine ⟨?_, fun p k hp _ _ hc M hM => ?_, fun C _ _ _ => count_maximal C⟩
  · tfae_have 4 → 3 := by
      rintro ⟨p, k, hp, -, _, hc⟩
      exact cyclic_chain hp hc
    tfae_have 3 → 2 := by
      intro chain
      -- a maximal element of the finite non-empty poset of proper subgroups
      obtain ⟨M, hM⟩ := (Set.toFinite {H : Subgroup G | H ≠ ⊤}).exists_maximal ⟨⊥, bot_ne_top⟩
      exact ⟨M, hM.prop, fun H hH => (chain H M).elim id fun h => hM.le_of_ge hH h⟩
    tfae_have 2 → 1 := by
      rintro ⟨M, hM, great⟩
      refine ⟨M, ⟨hM, fun K hK => ?_⟩, fun N hN => ?_⟩
      · by_contra hne
        exact hK.not_ge (great K hne)
      · exact ((hN.le_iff.mp (great N hN.1)).resolve_left hM).symm
    tfae_have 1 → 4 := by
      rintro ⟨M, hM, uniq⟩
      obtain ⟨x, hx⟩ : ∃ x, x ∉ M := by
        by_contra! hall
        exact hM.1 (eq_top_iff.mpr fun x _ => hall x)
      have gen : zpowers x = ⊤ := by
        by_contra hne
        obtain ⟨N, hN, hxN⟩ := (eq_top_or_exists_le_coatom (zpowers x)).resolve_left hne
        exact hx (uniq N hN ▸ hxN (mem_zpowers x))
      have cyc : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, gen⟩
      have one : (Nat.card G).primeFactors.card = 1 := by
        rw [← count_maximal G, Set.ncard_eq_one]
        exact ⟨M, Set.ext fun N => ⟨fun h => uniq N h, fun h => h ▸ hM⟩⟩
      obtain ⟨p, k, hp, hk, hc⟩ :=
        (isPrimePow_nat_iff _).mp (isPrimePow_iff_card_primeFactors_eq_one.mpr one)
      exact ⟨p, k, hp, hk, cyc, hc.symm⟩
    tfae_finish
  · have hq := (maximal_iff_index_prime M).mp hM
    exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow (hc ▸ M.index_dvd_card))

/-! ## The Prüfer groups -/

section Prufer

variable (p : Nat.Primes)

/-- The group `ℚ/ℤ`. -/
abbrev QmodZ : Type := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

theorem cast_ne : ((p : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero

/-- The Prüfer group: the classes `a / p^m + ℤ` in `ℚ/ℤ`. -/
def prufer : AddSubgroup QmodZ where
  carrier := {x | ∃ (a : ℤ) (m : ℕ), x = (((a : ℚ) / (p : ℕ) ^ m : ℚ) : QmodZ)}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, m, rfl⟩ ⟨b, l, rfl⟩
    refine ⟨a * (p : ℕ) ^ l + b * (p : ℕ) ^ m, m + l, ?_⟩
    rw [← QuotientAddGroup.mk_add]
    congr 1
    have := cast_ne p
    push_cast
    field_simp
    ring
  neg_mem' := by
    rintro _ ⟨a, m, rfl⟩
    refine ⟨-a, m, ?_⟩
    rw [← QuotientAddGroup.mk_neg]
    congr 1
    push_cast
    ring

/-- The class of `a / p^m`. -/
def frac (a : ℤ) (m : ℕ) : prufer p := ⟨(((a : ℚ) / (p : ℕ) ^ m : ℚ) : QmodZ), a, m, rfl⟩

/-- The subgroup `P_m` generated by the class of `1 / p^m`. -/
def P (m : ℕ) : AddSubgroup (prufer p) := AddSubgroup.zmultiples (frac p 1 m)

variable {p}

theorem exists_frac (x : prufer p) : ∃ a m, x = frac p a m := by
  obtain ⟨_, a, m, rfl⟩ := x
  exact ⟨a, m, rfl⟩

/-- Two fractions are compared over a common denominator. -/
theorem frac_eq_iff (a b : ℤ) (k l : ℕ) :
    frac p a k = frac p b l ↔
      (((p : ℕ) ^ (k + l) : ℕ) : ℤ) ∣ b * (p : ℕ) ^ k - a * (p : ℕ) ^ l := by
  have h0 := cast_ne p
  have key : -((a : ℚ) / (p : ℕ) ^ k) + (b : ℚ) / (p : ℕ) ^ l =
      ((b * (p : ℕ) ^ k - a * (p : ℕ) ^ l : ℤ) : ℚ) / (p : ℕ) ^ (k + l) := by
    push_cast
    field_simp
    ring
  rw [Subtype.ext_iff]
  change (((a : ℚ) / (p : ℕ) ^ k : ℚ) : QmodZ) = (((b : ℚ) / (p : ℕ) ^ l : ℚ) : QmodZ) ↔ _
  rw [QuotientAddGroup.eq, key, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [eq_div_iff (pow_ne_zero _ h0), zsmul_one] at hz
    have : ((b * (p : ℕ) ^ k - a * (p : ℕ) ^ l : ℤ) : ℚ) =
        ((((p : ℕ) ^ (k + l) : ℕ) : ℤ) * z : ℤ) := by
      rw [← hz]
      push_cast
      ring
    exact_mod_cast this
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [eq_div_iff (pow_ne_zero _ h0), zsmul_one, hz]
    push_cast
    ring

theorem frac_zero (a : ℤ) : frac p a 0 = 0 := by
  have : (0 : prufer p) = frac p 0 0 := Subtype.ext (by simp [frac])
  rw [this, frac_eq_iff]
  simp

theorem zsmul_frac (n a : ℤ) (m : ℕ) : n • frac p a m = frac p (n * a) m := by
  apply Subtype.ext
  change n • (((a : ℚ) / (p : ℕ) ^ m : ℚ) : QmodZ) = _
  rw [← QuotientAddGroup.mk_zsmul]
  simp only [frac]
  congr 1
  rw [zsmul_eq_mul]
  push_cast
  ring

theorem frac_add (a b : ℤ) (k l : ℕ) :
    frac p a k + frac p b l = frac p (a * (p : ℕ) ^ l + b * (p : ℕ) ^ k) (k + l) := by
  apply Subtype.ext
  change (((a : ℚ) / (p : ℕ) ^ k : ℚ) : QmodZ) + (((b : ℚ) / (p : ℕ) ^ l : ℚ) : QmodZ) = _
  rw [← QuotientAddGroup.mk_add]
  simp only [frac]
  congr 1
  have := cast_ne p
  push_cast
  field_simp
  ring

theorem frac_cancel (c : ℤ) (m : ℕ) : frac p ((p : ℕ) * c) (m + 1) = frac p c m := by
  apply Subtype.ext
  simp only [frac]
  congr 1
  have := cast_ne p
  push_cast
  field_simp
  ring

theorem order_frac (m : ℕ) : addOrderOf (frac p 1 m) = (p : ℕ) ^ m := by
  refine Nat.dvd_antisymm (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ?_) ?_
  · rw [← natCast_zsmul, zsmul_frac, ← frac_zero 0, frac_eq_iff]
    simp
  · have h := addOrderOf_nsmul_eq_zero (frac p 1 m)
    rw [← natCast_zsmul, zsmul_frac, ← frac_zero 0, frac_eq_iff] at h
    rwa [add_zero, zero_mul, pow_zero, mul_one, mul_one, zero_sub, dvd_neg,
      Int.natCast_dvd_natCast] at h

/-- Every cyclic subgroup of the Prüfer group is one of the `P_m`: a numerator prime to `p` can be
inverted modulo `p^m`. -/
theorem zmultiples_eq (m : ℕ) : ∀ a : ℤ, ∃ j, AddSubgroup.zmultiples (frac p a m) = P p j := by
  induction m with
  | zero => exact fun a => ⟨0, by rw [P, frac_zero, frac_zero]⟩
  | succ m ih =>
    intro a
    by_cases hd : ((p : ℕ) : ℤ) ∣ a
    · obtain ⟨c, rfl⟩ := hd
      rw [frac_cancel]
      exact ih c
    · refine ⟨m + 1, le_antisymm ?_ ?_⟩
      · rw [AddSubgroup.zmultiples_le]
        exact ⟨a, by simp only [zsmul_frac, mul_one]⟩
      · have co : IsCoprime a (((p : ℕ) : ℤ) ^ (m + 1)) :=
          (((Nat.prime_iff_prime_int.mp p.2).coprime_iff_not_dvd.mpr hd).symm).pow_right
        obtain ⟨x, y, hxy⟩ := co
        rw [P, AddSubgroup.zmultiples_le]
        refine ⟨x, ?_⟩
        simp only [zsmul_frac]
        rw [frac_eq_iff]
        refine ⟨y, ?_⟩
        rw [eq_sub_of_add_eq hxy]
        push_cast
        ring

theorem P_mono : Monotone (P p) := by
  refine monotone_nat_of_le_succ fun m => ?_
  rw [P, AddSubgroup.zmultiples_le]
  refine ⟨((p : ℕ) : ℤ), ?_⟩
  simp only [zsmul_frac]
  exact frac_cancel 1 m

theorem card_P (m : ℕ) : Nat.card (P p m) = (p : ℕ) ^ m := by
  rw [P, Nat.card_zmultiples, order_frac]

theorem P_strictMono : StrictMono (P p) := P_mono.strictMono_of_injective fun m n h => by
  have := congrArg (fun H : AddSubgroup (prufer p) => Nat.card H) h
  simp only [card_P] at this
  exact Nat.pow_right_injective p.2.two_le this

theorem exists_mem_P (x : prufer p) : ∃ m, x ∈ P p m := by
  obtain ⟨a, m, rfl⟩ := exists_frac x
  exact ⟨m, a, by simp only [zsmul_frac, mul_one]⟩

/-- Every proper subgroup of the Prüfer group is one of the `P_m`. -/
theorem proper_eq_P (H : AddSubgroup (prufer p)) (hH : H ≠ ⊤) : ∃ m, H = P p m := by
  classical
  have ex : ∃ m, ¬ P p m ≤ H := by
    by_contra! hall
    refine hH (eq_top_iff.mpr fun x _ => ?_)
    obtain ⟨m, hm⟩ := exists_mem_P x
    exact hall m hm
  obtain ⟨n, hn⟩ : ∃ n, Nat.find ex = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
    refine Nat.find_spec ex ?_
    rw [h, P, frac_zero, AddSubgroup.zmultiples_zero_eq_bot]
    exact bot_le
  refine ⟨n, le_antisymm (fun x hx => ?_) (not_not.mp (Nat.find_min ex (by omega)))⟩
  obtain ⟨a, m, rfl⟩ := exists_frac x
  obtain ⟨j, hj⟩ := zmultiples_eq (p := p) m a
  have hjH : P p j ≤ H := by rwa [← hj, AddSubgroup.zmultiples_le]
  have hjn : j ≤ n := by
    by_contra hlt
    exact Nat.find_spec ex ((P_mono (by omega)).trans hjH)
  exact P_mono hjn (hj ▸ AddSubgroup.mem_zmultiples _)

theorem prufer_chain (H K : AddSubgroup (prufer p)) : H ≤ K ∨ K ≤ H := by
  by_cases hH : H = ⊤
  · exact Or.inr (hH ▸ le_top)
  by_cases hK : K = ⊤
  · exact Or.inl (hK ▸ le_top)
  obtain ⟨m, rfl⟩ := proper_eq_P H hH
  obtain ⟨n, rfl⟩ := proper_eq_P K hK
  exact (le_total m n).imp (fun h => P_mono h) fun h => P_mono h

end Prufer

/-! ## Groups whose subgroups form a chain -/

section Chain

variable {G : Type u} [Group G]

/-- Any two subgroups are comparable. -/
def Chain (G : Type u) [Group G] : Prop := ∀ H K : Subgroup G, H ≤ K ∨ K ≤ H

/-- Step 1. Every finite set lies in one cyclic subgroup, the largest of those of its elements. -/
theorem finite_generation (h : Chain G) (s : Finset G) :
    ∃ t, closure (s : Set G) = zpowers t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert a s _ ih =>
    obtain ⟨t, ht⟩ := ih
    rw [Finset.coe_insert, Set.insert_eq, Subgroup.closure_union, ht, ← zpowers_eq_closure]
    rcases h (zpowers a) (zpowers t) with hle | hle
    · exact ⟨t, sup_eq_right.mpr hle⟩
    · exact ⟨a, sup_eq_left.mpr hle⟩

/-- Step 2. `⟨g²⟩` and `⟨g³⟩` are incomparable when `g` has infinite order. -/
theorem finite_order (h : Chain G) (g : G) : IsOfFinOrder g := by
  by_contra hg
  have inj := injective_zpow_iff_not_isOfFinOrder.mpr hg
  rcases h (zpowers (g ^ (2 : ℤ))) (zpowers (g ^ (3 : ℤ))) with hle | hle
  · obtain ⟨t, ht⟩ := mem_zpowers_iff.mp (hle (mem_zpowers _))
    rw [← zpow_mul] at ht
    have : 3 * t = 2 := inj ht
    omega
  · obtain ⟨t, ht⟩ := mem_zpowers_iff.mp (hle (mem_zpowers _))
    rw [← zpow_mul] at ht
    have : 2 * t = 3 := inj ht
    omega

/-- Step 3. Two primes dividing orders of elements are equal: suitable powers would generate
incomparable subgroups of prime orders. -/
theorem same_prime (h : Chain G) {x y : G} {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hx : q ∣ orderOf x) (hy : r ∣ orderOf y) : q = r := by
  have ord : ∀ {z : G} {s : ℕ}, s ∣ orderOf z → Nat.card (zpowers (z ^ (orderOf z / s))) = s := by
    intro z s hs
    rw [Nat.card_zpowers]
    exact orderOf_pow_orderOf_div (finite_order h z).orderOf_pos.ne' hs
  rcases h (zpowers (x ^ (orderOf x / q))) (zpowers (y ^ (orderOf y / r))) with hle | hle
  · have := card_dvd_of_le hle
    rw [ord hx, ord hy] at this
    exact (Nat.prime_dvd_prime_iff_eq hq hr).mp this
  · have := card_dvd_of_le hle
    rw [ord hx, ord hy] at this
    exact ((Nat.prime_dvd_prime_iff_eq hr hq).mp this).symm

/-- Step 3, conclusion: one prime serves for all elements. -/
theorem one_prime (h : Chain G) : ∃ p : ℕ, p.Prime ∧ ∀ g : G, ∃ k, orderOf g = p ^ k := by
  rcases subsingleton_or_nontrivial G with hs | hs
  · exact ⟨2, Nat.prime_two, fun g => ⟨0, by rw [Subsingleton.elim g 1, orderOf_one, pow_zero]⟩⟩
  · obtain ⟨x, hx⟩ := exists_ne (1 : G)
    obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd (fun e => hx (orderOf_eq_one_iff.mp e))
    exact ⟨p, hp, fun g => ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd
      (finite_order h g).orderOf_pos.ne' fun hr hrg => same_prime h hr hp hrg hpx⟩⟩

/-- Step 4. Elements of the same order generate the same subgroup. -/
theorem same_subgroup (h : Chain G) {x y : G} (e : orderOf x = orderOf y) :
    zpowers x = zpowers y := by
  have fx : Finite (zpowers x) := (finite_order h x).finite_zpowers
  have fy : Finite (zpowers y) := (finite_order h y).finite_zpowers
  have ec : Nat.card (zpowers x) = Nat.card (zpowers y) := by
    rw [Nat.card_zpowers, Nat.card_zpowers, e]
  rcases h (zpowers x) (zpowers y) with hle | hle
  · exact eq_of_le_of_card_ge hle ec.ge
  · exact (eq_of_le_of_card_ge hle ec.le).symm

/-- In the infinite case there are elements of every order `p^k`. -/
theorem every_order [Infinite G] (h : Chain G) {p : ℕ}
    (hord : ∀ g : G, ∃ k, orderOf g = p ^ k) (hp : p.Prime) (k : ℕ) :
    ∃ g : G, orderOf g = p ^ k := by
  -- the orders are unbounded, or `G` would be a finite union of finite subgroups
  obtain ⟨g, m, hg, hkm⟩ : ∃ (g : G) (m : ℕ), orderOf g = p ^ m ∧ k ≤ m := by
    by_contra! small
    have fin : ∀ m, {g : G | orderOf g = p ^ m}.Finite := by
      intro m
      rcases Set.eq_empty_or_nonempty {g : G | orderOf g = p ^ m} with e | ⟨g₀, h₀⟩
      · rw [e]
        exact Set.finite_empty
      · have : Finite (zpowers g₀) := (finite_order h g₀).finite_zpowers
        refine (Set.toFinite (zpowers g₀ : Set G)).subset fun g hg => ?_
        have e : orderOf g = orderOf g₀ := Eq.trans hg (Eq.symm h₀)
        exact same_subgroup h e ▸ mem_zpowers g
    refine Set.infinite_univ (α := G) (((Set.finite_lt_nat k).biUnion fun m _ => fin m).subset ?_)
    intro g _
    obtain ⟨m, hm⟩ := hord g
    exact Set.mem_biUnion (small g m hm) hm
  refine ⟨g ^ p ^ (m - k), ?_⟩
  rw [orderOf_pow_of_dvd (pow_ne_zero _ hp.ne_zero) (hg ▸ pow_dvd_pow p (Nat.sub_le m k)), hg,
    Nat.pow_div (Nat.sub_le m k) hp.pos, Nat.sub_sub_self hkm]

/-- One step of the choice of generators: a generator `c` of the subgroup of order `p^k` is the
`p`-th power of a generator of the subgroup of order `p^(k+1)`. -/
theorem lift_generator [Infinite G] (h : Chain G) {p : ℕ}
    (hord : ∀ g : G, ∃ k, orderOf g = p ^ k) (hp : p.Prime) (k : ℕ) (c : G)
    (hc : orderOf c = p ^ k) : ∃ d : G, orderOf d = p ^ (k + 1) ∧ d ^ p = c := by
  obtain ⟨w, hw⟩ := every_order h hord hp (k + 1)
  have hwp : orderOf (w ^ p) = p ^ k := by
    rw [orderOf_pow_of_dvd hp.ne_zero (hw ▸ dvd_pow_self p k.succ_ne_zero), hw, pow_succ,
      Nat.mul_div_cancel _ hp.pos]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨w, hw, ?_⟩
    rw [pow_zero, orderOf_eq_one_iff] at hc hwp
    rw [hc, hwp]
  · have hmem : c ∈ zpowers (w ^ p) := same_subgroup h (hc.trans hwp.symm) ▸ mem_zpowers c
    obtain ⟨n, hn⟩ := (finite_order h (w ^ p)).mem_powers_iff_mem_zpowers.mpr hmem
    have hn' : (w ^ p) ^ n = c := hn
    -- `n` is prime to `p`, since `c` also generates
    have co : (orderOf w).Coprime n := by
      rw [hw]
      refine Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr ?_)
      rintro ⟨t, rfl⟩
      have : c ^ p ^ (k - 1) = 1 := by
        rw [← hn', ← pow_mul, mul_right_comm, ← pow_succ', Nat.sub_add_cancel hk, pow_mul, ← hwp,
          pow_orderOf_eq_one, one_pow]
      have := orderOf_dvd_of_pow_eq_one this
      rw [hc, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at this
      omega
    exact ⟨w ^ n, by rw [co.orderOf_pow, hw], by rw [← hn', ← pow_mul, ← pow_mul, mul_comm]⟩

/-- A sequence of generators `c_k` of order `p^k` with `c_{k+1}^p = c_k` that exhausts `G` gives an
isomorphism of the Prüfer group with `G`, `a / p^k ↦ c_k^a`. -/
theorem prufer_iso (p : Nat.Primes) (c : ℕ → G) (ord : ∀ k, orderOf (c k) = (p : ℕ) ^ k)
    (step : ∀ k, c (k + 1) ^ (p : ℕ) = c k) (onto : ∀ g : G, ∃ k, g ∈ zpowers (c k)) :
    Nonempty (G ≃* Multiplicative (prufer p)) := by
  have climb : ∀ k j, c (k + j) ^ (p : ℕ) ^ j = c k := by
    intro k j
    induction j with
    | zero => simp
    | succ j ih => rw [← ih, ← step (k + j), ← pow_mul, ← pow_succ', add_assoc]
  -- both powers over the common denominator
  have common : ∀ (a : ℤ) (k l : ℕ), c k ^ a = c (k + l) ^ (a * (p : ℕ) ^ l) := by
    intro a k l
    rw [← climb k l, ← zpow_natCast, ← zpow_mul, mul_comm]
    push_cast
    rfl
  have key : ∀ (a b : ℤ) (k l : ℕ), c k ^ a = c l ^ b ↔ frac p a k = frac p b l := by
    intro a b k l
    rw [common a k l, common b l k, add_comm l k, zpow_eq_zpow_iff_modEq, ord, Int.modEq_iff_dvd,
      frac_eq_iff]
  choose num den hrep using fun x : prufer p => exists_frac x
  let φ : Multiplicative (prufer p) → G := fun x =>
    c (den (Multiplicative.toAdd x)) ^ num (Multiplicative.toAdd x)
  have hφ : ∀ a k, φ (Multiplicative.ofAdd (frac p a k)) = c k ^ a := fun a k =>
    (key _ _ _ _).mpr (hrep (frac p a k)).symm
  have hom : ∀ x y, φ (x * y) = φ x * φ y := by
    intro x y
    obtain ⟨a, k, hx⟩ := exists_frac (Multiplicative.toAdd x)
    obtain ⟨b, l, hy⟩ := exists_frac (Multiplicative.toAdd y)
    obtain rfl : x = Multiplicative.ofAdd (frac p a k) := hx
    obtain rfl : y = Multiplicative.ofAdd (frac p b l) := hy
    rw [← ofAdd_add, frac_add, hφ, hφ, hφ, common a k l, common b l k, add_comm l k, ← zpow_add]
  have inj : Function.Injective φ := by
    intro x y hxy
    obtain ⟨a, k, hx⟩ := exists_frac (Multiplicative.toAdd x)
    obtain ⟨b, l, hy⟩ := exists_frac (Multiplicative.toAdd y)
    obtain rfl : x = Multiplicative.ofAdd (frac p a k) := hx
    obtain rfl : y = Multiplicative.ofAdd (frac p b l) := hy
    rw [hφ, hφ, key] at hxy
    rw [hxy]
  have surj : Function.Surjective φ := by
    intro g
    obtain ⟨k, a, ha⟩ := onto g
    exact ⟨Multiplicative.ofAdd (frac p a k), (hφ a k).trans ha⟩
  exact ⟨(MulEquiv.ofBijective (MonoidHom.mk' φ hom) ⟨inj, surj⟩).symm⟩

/-- `grp.order.subgroups-form-a-chain.proof-any-two-elements-lie-in-one-cyclic-subgroup`. The first
conjunct collects what the statement recalls about the Prüfer groups and their subgroups `P_m`. The
second is the theorem, for an arbitrary group. -/
theorem any_two_elements_lie_in_one_cyclic_subgroup :
    (∀ p : Nat.Primes,
      (∀ m, IsAddCyclic (P p m) ∧ Nat.card (P p m) = (p : ℕ) ^ m) ∧ StrictMono (P p) ∧
      (∀ x : prufer p, ∃ m, x ∈ P p m) ∧
      ∀ H : AddSubgroup (prufer p), H ≠ ⊤ → ∃ m, H = P p m) ∧
    ∀ (G : Type u) [Group G],
      (∀ H K : Subgroup G, H ≤ K ∨ K ≤ H) ↔
        (∃ p k : ℕ, p.Prime ∧ IsCyclic G ∧ Nat.card G = p ^ k) ∨
        ∃ p : Nat.Primes, Nonempty (G ≃* Multiplicative (prufer p)) := by
  refine ⟨fun p => ⟨fun m => ⟨inferInstanceAs (IsAddCyclic (AddSubgroup.zmultiples (frac p 1 m))),
    card_P m⟩, P_strictMono, exists_mem_P, proper_eq_P⟩, fun G _ => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨p, hp, hord⟩ := one_prime h
    rcases finite_or_infinite G with hf | hf
    · left
      have := Fintype.ofFinite G
      obtain ⟨t, ht⟩ := finite_generation h (Finset.univ : Finset G)
      rw [Finset.coe_univ, Subgroup.closure_univ] at ht
      obtain ⟨k, hk⟩ := hord t
      exact ⟨p, k, hp, isCyclic_iff_exists_zpowers_eq_top.mpr ⟨t, ht.symm⟩, by
        rw [← hk, ← Nat.card_zpowers, ← ht, card_top]⟩
    · right
      -- dependent choice of the generators
      choose next hnext using fun (k : ℕ) (c : {c : G // orderOf c = p ^ k}) =>
        lift_generator h hord hp k c.1 c.2
      let c : (k : ℕ) → {c : G // orderOf c = p ^ k} := fun k =>
        Nat.rec ⟨1, by rw [orderOf_one, pow_zero]⟩ (fun k c => ⟨next k c, (hnext k c).1⟩) k
      refine ⟨⟨p, hp⟩, prufer_iso ⟨p, hp⟩ (fun k => (c k).1) (fun k => (c k).2)
        (fun k => (hnext k (c k)).2) fun g => ?_⟩
      obtain ⟨k, hk⟩ := hord g
      exact ⟨k, same_subgroup h (hk.trans (c k).2.symm) ▸ mem_zpowers g⟩
  · rintro (⟨p, k, hp, _, hc⟩ | ⟨p, ⟨e⟩⟩) H K
    · exact cyclic_chain hp hc H K
    · -- transport along the isomorphism
      have back : ∀ {A B : Subgroup G},
          AddSubgroup.toSubgroup.symm (A.comap e.symm.toMonoidHom) ≤
            AddSubgroup.toSubgroup.symm (B.comap e.symm.toMonoidHom) → A ≤ B := fun hle =>
        (comap_le_comap_of_surjective e.symm.surjective).mp
          (AddSubgroup.toSubgroup.symm.le_iff_le.mp hle)
      exact (prufer_chain _ _).imp back back

end Chain

end Arche.Lessons.GroupProofs.Order.ChainsOfSubgroups
