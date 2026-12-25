import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.EightShuffles

/-!
Certificates for the drills of
`library/drills/dev.grp.permutations.cycle-decomposition.eight-shuffles.yaml`.

Products of permutations are read from the right to the left. The points `1, …, n` of a drill are
the elements `0, …, n - 1` of `Fin n` here, so every number in a cycle is one smaller than in the
drill. `[a, b, c].formPerm` is the cycle that sends `a` to `b`, `b` to `c` and `c` to `a`.
A cycle of length `k` is a permutation `c` with `c.IsCycle` that moves exactly `k` points.
-/

open Equiv Equiv.Perm

/-- `overlapping-product`: `(1 2 3)(3 4) = (1 2 3 4)`, and the other three options are different
permutations. The product in the other order, `(3 4)(1 2 3)`, is `(1 2 4 3)`.
Point `i` of the drill is `i - 1` here. -/
theorem overlapping_product :
    ([0, 1, 2].formPerm * [2, 3].formPerm : Perm (Fin 4)) = [0, 1, 2, 3].formPerm ∧
    ([0, 1, 2].formPerm * [2, 3].formPerm : Perm (Fin 4)) ≠ [0, 1, 3, 2].formPerm ∧
    ([0, 1, 2].formPerm * [2, 3].formPerm : Perm (Fin 4)) ≠
      [0, 1].formPerm * [2, 3].formPerm ∧
    ([0, 1, 2].formPerm * [2, 3].formPerm : Perm (Fin 4)) ≠ [0, 1, 3].formPerm ∧
    ([2, 3].formPerm * [0, 1, 2].formPerm : Perm (Fin 4)) = [0, 1, 3, 2].formPerm := by
  decide

/-- `three-factors`: `σ = (1 4)(2 4 5)(1 3 2)` sends `1, 2, 3, 4, 5` to `3, 4, 1, 5, 2`, and
`σ = (1 3)(2 4 5)`. Point `i` of the drill is `i - 1` here. -/
theorem three_factors (σ : Perm (Fin 5))
    (hσ : σ = [0, 3].formPerm * [1, 3, 4].formPerm * [0, 2, 1].formPerm) :
    σ 0 = 2 ∧ σ 1 = 3 ∧ σ 2 = 0 ∧ σ 3 = 4 ∧ σ 4 = 1 ∧
    σ = [0, 2].formPerm * [1, 3, 4].formPerm := by
  subst hσ
  decide

/-- `names-of-the-inverse`: `(4 2 1)(5 6 3)`, `(1 4 2)(3 5 6)` and `(6 3 5)(2 1 4)` are the inverse
of `(1 2 4)(3 6 5)`. The options `(3 6 5)(1 2 4)`, which is the permutation itself, and
`(1 4 2)(3 6 5)` are not. Point `i` of the drill is `i - 1` here. In general the inverse of a cycle
is the cycle of the reversed list, and the inverse of a product of two disjoint permutations is the
product of the inverses, in either order. -/
theorem names_of_the_inverse :
    (∀ σ : Perm (Fin 6), σ = [0, 1, 3].formPerm * [2, 5, 4].formPerm →
      [3, 1, 0].formPerm * [4, 5, 2].formPerm = σ⁻¹ ∧
      ([2, 5, 4].formPerm * [0, 1, 3].formPerm ≠ σ⁻¹ ∧
        [2, 5, 4].formPerm * [0, 1, 3].formPerm = σ) ∧
      [0, 3, 1].formPerm * [2, 4, 5].formPerm = σ⁻¹ ∧
      [5, 2, 4].formPerm * [1, 0, 3].formPerm = σ⁻¹ ∧
      [0, 3, 1].formPerm * [2, 5, 4].formPerm ≠ σ⁻¹) ∧
    (∀ (X : Type*) [DecidableEq X] (l : List X), l.reverse.formPerm = l.formPerm⁻¹) ∧
    (∀ (X : Type*) (σ τ : Perm X), σ.Disjoint τ →
      (σ * τ)⁻¹ = σ⁻¹ * τ⁻¹ ∧ (σ * τ)⁻¹ = τ⁻¹ * σ⁻¹) := by
  refine ⟨?_, fun X _ l => List.formPerm_reverse l, fun X σ τ h => ⟨?_, mul_inv_rev σ τ⟩⟩
  · rintro σ rfl
    decide
  · rw [h.commute.eq, mul_inv_rev]

/-- `read-off-orders`: the orders of `(1 2 3 4)(5 6 7)`, `(1 2 3 4)(5 6)` and `(1 2 3 4)(4 5 6)` are
`12`, `4` and `6`. The first two are products of disjoint cycles, the third is not, and it equals
`(1 2 3 4 5 6)`. All three are taken as permutations of seven points; point `i` of the drill is
`i - 1` here. -/
theorem read_off_orders :
    orderOf ([0, 1, 2, 3].formPerm * [4, 5, 6].formPerm : Perm (Fin 7)) = 12 ∧
    orderOf ([0, 1, 2, 3].formPerm * [4, 5].formPerm : Perm (Fin 7)) = 4 ∧
    orderOf ([0, 1, 2, 3].formPerm * [3, 4, 5].formPerm : Perm (Fin 7)) = 6 ∧
    ([0, 1, 2, 3].formPerm : Perm (Fin 7)).Disjoint [4, 5, 6].formPerm ∧
    ([0, 1, 2, 3].formPerm : Perm (Fin 7)).Disjoint [4, 5].formPerm ∧
    ¬ ([0, 1, 2, 3].formPerm : Perm (Fin 7)).Disjoint [3, 4, 5].formPerm ∧
    ([0, 1, 2, 3].formPerm * [3, 4, 5].formPerm : Perm (Fin 7)) =
      [0, 1, 2, 3, 4, 5].formPerm := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by decide⟩
  · rw [orderOf_eq_iff (by norm_num)]; decide +kernel
  · rw [orderOf_eq_iff (by norm_num)]; decide +kernel
  · rw [orderOf_eq_iff (by norm_num)]; decide +kernel
  all_goals unfold Equiv.Perm.Disjoint; decide

/-- If a power of a prime divides the least common multiple of some numbers, it divides one of
them. -/
theorem prime_pow_dvd_lcm {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (s : Multiset ℕ)
    (h : p ^ a ∣ s.lcm) : ∃ n ∈ s, p ^ a ∣ n := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.lcm_zero, Nat.dvd_one] at h
    exact absurd h (Nat.one_lt_pow ha.ne' hp.one_lt).ne'
  | cons b s ih =>
    rw [Multiset.lcm_cons] at h
    have h' : p ^ a ∣ b ∨ p ^ a ∣ s.lcm := by
      rcases eq_or_ne b 0 with rfl | hb
      · exact Or.inl (dvd_zero _)
      rcases eq_or_ne s.lcm 0 with hs | hs
      · exact Or.inr (hs ▸ dvd_zero _)
      have hl : Nat.lcm b s.lcm ≠ 0 := Nat.lcm_ne_zero hb hs
      have h2 : p ^ a ∣ Nat.lcm b s.lcm := h
      rw [hp.pow_dvd_iff_le_factorization hl, Nat.factorization_lcm hb hs] at h2
      rw [hp.pow_dvd_iff_le_factorization hb, hp.pow_dvd_iff_le_factorization hs]
      simpa using h2
    rcases h' with h' | h'
    · exact ⟨b, Multiset.mem_cons_self b s, h'⟩
    · obtain ⟨n, hn, hd⟩ := ih h'
      exact ⟨n, Multiset.mem_cons_of_mem hn, hd⟩

/-- If a power of a prime divides the order of a permutation of a finite set, it divides the length
of one of its cycles. -/
theorem prime_pow_dvd_length {X : Type*} [Fintype X] [DecidableEq X] (σ : Perm X) {p a : ℕ}
    (hp : p.Prime) (ha : 0 < a) (h : p ^ a ∣ orderOf σ) : ∃ n ∈ σ.cycleType, p ^ a ∣ n :=
  prime_pow_dvd_lcm hp ha _ (by rwa [lcm_cycleType])

/-- Naming the points anew does not change which orders occur. -/
theorem orders_transfer {X Y : Type*} (e : X ≃ Y) (n : ℕ) :
    (∃ σ : Perm X, orderOf σ = n) ↔ ∃ σ : Perm Y, orderOf σ = n := by
  let f : Perm X ≃* Perm Y :=
    { e.permCongr with map_mul' := fun a b => by ext y; simp [Equiv.permCongr_apply] }
  constructor
  · rintro ⟨σ, h⟩
    exact ⟨f σ, (MulEquiv.orderOf_eq f σ).trans h⟩
  · rintro ⟨σ, h⟩
    exact ⟨f.symm σ, (MulEquiv.orderOf_eq f.symm σ).trans h⟩

/-- `orders-on-five-points`: the orders of the permutations of a set with five points are exactly
`1, 2, 3, 4, 5, 6`. So of the options `2, 3, 4, 5, 6` occur, and `8` and `10` do not. The reasons of
the explanation: the lengths of the cycles, fixed points not counted, add up to at most the number
of points; if `8` divides the order of a permutation of a finite set, it divides the length of a
cycle; if `10` divides it, then `5` divides the length of a cycle and `2` divides the length of
a cycle; and in both cases the set has more than five points. -/
theorem orders_on_five_points :
    (∀ (X : Type*) [Fintype X], Fintype.card X = 5 →
      (∀ n : ℕ, (∃ σ : Perm X, orderOf σ = n) ↔ n ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ)) ∧
      (∃ σ : Perm X, orderOf σ = 2) ∧ (∃ σ : Perm X, orderOf σ = 3) ∧
      (∃ σ : Perm X, orderOf σ = 4) ∧ (∃ σ : Perm X, orderOf σ = 5) ∧
      (∃ σ : Perm X, orderOf σ = 6) ∧ (¬ ∃ σ : Perm X, orderOf σ = 8) ∧
      (¬ ∃ σ : Perm X, orderOf σ = 10)) ∧
    (∀ (X : Type*) [Fintype X] [DecidableEq X] (σ : Perm X),
      σ.cycleType.sum ≤ Fintype.card X ∧
      (8 ∣ orderOf σ → (∃ n ∈ σ.cycleType, 8 ∣ n) ∧ 5 < Fintype.card X) ∧
      (10 ∣ orderOf σ → (∃ n ∈ σ.cycleType, 5 ∣ n) ∧ (∃ n ∈ σ.cycleType, 2 ∣ n) ∧
        5 < Fintype.card X)) := by
  constructor
  · intro X _ hX
    have key : ∀ n : ℕ,
        (∃ σ : Perm X, orderOf σ = n) ↔ n ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ) := by
      intro n
      rw [orders_transfer (Fintype.equivFinOfCardEq hX) n]
      constructor
      · rintro ⟨σ, rfl⟩
        have h : ∀ τ : Perm (Fin 5), τ ^ 4 = 1 ∨ τ ^ 5 = 1 ∨ τ ^ 6 = 1 := by decide +kernel
        have hpos := orderOf_pos σ
        rcases h σ with h | h | h
        all_goals
          have hd := orderOf_dvd_of_pow_eq_one h
          have hle := Nat.le_of_dvd (by norm_num) hd
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
      · intro hn
        simp only [Finset.mem_insert, Finset.mem_singleton] at hn
        rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, orderOf_one⟩
        · exact ⟨[0, 1].formPerm, by rw [orderOf_eq_iff (by norm_num)]; decide⟩
        · exact ⟨[0, 1, 2].formPerm, by rw [orderOf_eq_iff (by norm_num)]; decide⟩
        · exact ⟨[0, 1, 2, 3].formPerm, by rw [orderOf_eq_iff (by norm_num)]; decide⟩
        · exact ⟨[0, 1, 2, 3, 4].formPerm, by rw [orderOf_eq_iff (by norm_num)]; decide⟩
        · exact ⟨[0, 1, 2].formPerm * [3, 4].formPerm,
            by rw [orderOf_eq_iff (by norm_num)]; decide⟩
    refine ⟨key, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [key] <;> decide
  · intro X _ _ σ
    have hs := sum_cycleType_le σ
    refine ⟨hs, fun h => ?_, fun h => ?_⟩
    · obtain ⟨n, hn, hd⟩ := prime_pow_dvd_length σ (p := 2) (a := 3) (by norm_num) (by norm_num) h
      have h1 := two_le_of_mem_cycleType hn
      have h2 := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) n hn
      exact ⟨⟨n, hn, hd⟩, by omega⟩
    · obtain ⟨n, hn, hd⟩ := prime_pow_dvd_length σ (p := 5) (a := 1) (by norm_num) (by norm_num)
        (dvd_trans (by norm_num) h)
      obtain ⟨m, hm, hd'⟩ := prime_pow_dvd_length σ (p := 2) (a := 1) (by norm_num) (by norm_num)
        (dvd_trans (by norm_num) h)
      rw [pow_one] at hd hd'
      refine ⟨⟨n, hn, hd⟩, ⟨m, hm, hd'⟩, ?_⟩
      have h1 := two_le_of_mem_cycleType hn
      have h1' := two_le_of_mem_cycleType hm
      have h2 := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) n hn
      by_cases e : m = n
      · subst e; omega
      · obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hn
        rw [ht, Multiset.mem_cons] at hm
        have h3 := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) m (hm.resolve_left e)
        rw [ht, Multiset.sum_cons] at hs
        omega

/-- `order-six-on-four-points`: a set with four points has `24` permutations, `6` divides `24`, and
none of them has order `6`. The orders that occur are exactly `1, 2, 3, 4`. The reasons of the
explanation, for every permutation of a finite set whose order is divisible by `6`: `3` divides the
length of a cycle, `2` divides the length of a cycle, and the set has at least five points. -/
theorem order_six_on_four_points :
    (∀ (X : Type*) [Fintype X] [DecidableEq X], Fintype.card X = 4 →
      Fintype.card (Perm X) = 24 ∧ 6 ∣ Fintype.card (Perm X) ∧
      (¬ ∃ σ : Perm X, orderOf σ = 6) ∧
      ∀ n : ℕ, (∃ σ : Perm X, orderOf σ = n) ↔ n ∈ ({1, 2, 3, 4} : Finset ℕ)) ∧
    (∀ (X : Type*) [Fintype X] [DecidableEq X] (σ : Perm X), 6 ∣ orderOf σ →
      (∃ n ∈ σ.cycleType, 3 ∣ n) ∧ (∃ n ∈ σ.cycleType, 2 ∣ n) ∧ 5 ≤ Fintype.card X) := by
  constructor
  · intro X _ _ hX
    have hc : Fintype.card (Perm X) = 24 := by rw [Fintype.card_perm, hX]; rfl
    have key : ∀ n : ℕ,
        (∃ σ : Perm X, orderOf σ = n) ↔ n ∈ ({1, 2, 3, 4} : Finset ℕ) := by
      intro n
      rw [orders_transfer (Fintype.equivFinOfCardEq hX) n]
      constructor
      · rintro ⟨σ, rfl⟩
        have h : ∀ τ : Perm (Fin 4), τ ^ 4 = 1 ∨ τ ^ 3 = 1 := by decide +kernel
        have hpos := orderOf_pos σ
        rcases h σ with h | h
        all_goals
          have hd := orderOf_dvd_of_pow_eq_one h
          have hle := Nat.le_of_dvd (by norm_num) hd
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
      · intro hn
        simp only [Finset.mem_insert, Finset.mem_singleton] at hn
        rcases hn with rfl | rfl | rfl | rfl
        · exact ⟨1, orderOf_one⟩
        · exact ⟨[0, 1].formPerm, by rw [orderOf_eq_iff (by norm_num)]; decide⟩
        · exact ⟨[0, 1, 2].formPerm, by rw [orderOf_eq_iff (by norm_num)]; decide⟩
        · exact ⟨[0, 1, 2, 3].formPerm, by rw [orderOf_eq_iff (by norm_num)]; decide⟩
    exact ⟨hc, by rw [hc]; norm_num, by rw [key]; decide, key⟩
  · intro X _ _ σ h
    have hs := sum_cycleType_le σ
    obtain ⟨n, hn, hd⟩ := prime_pow_dvd_length σ (p := 3) (a := 1) (by norm_num) (by norm_num)
      (dvd_trans (by norm_num) h)
    obtain ⟨m, hm, hd'⟩ := prime_pow_dvd_length σ (p := 2) (a := 1) (by norm_num) (by norm_num)
      (dvd_trans (by norm_num) h)
    rw [pow_one] at hd hd'
    refine ⟨⟨n, hn, hd⟩, ⟨m, hm, hd'⟩, ?_⟩
    have h1 := two_le_of_mem_cycleType hn
    have h1' := two_le_of_mem_cycleType hm
    have h2 := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) n hn
    by_cases e : m = n
    · subst e; omega
    · obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hn
      rw [ht, Multiset.mem_cons] at hm
      have h3 := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) m (hm.resolve_left e)
      rw [ht, Multiset.sum_cons] at hs
      omega

/-- Let `c` be a cycle of length `k` and let `k` not divide `m`. Then `c ^ m` moves the same points
as `c`, and it is a product of `gcd k m` disjoint cycles, each of length `k / gcd k m`. -/
theorem cycle_pow {X : Type*} [Fintype X] [DecidableEq X] {c : Perm X} (hc : c.IsCycle)
    {k m : ℕ} (hk : c.supportFinset.card = k) (hm : ¬ k ∣ m) :
    (c ^ m).supportFinset = c.supportFinset ∧
    (c ^ m).cycleType = Multiset.replicate (k.gcd m) (k / k.gcd m) := by
  have ho : orderOf c = k := hc.orderOf.trans hk
  have hsupp : (c ^ m).supportFinset = c.supportFinset :=
    hc.supportFinset_pow_eq_iff.2 (by rwa [ho])
  have hkpos : 0 < k := ho ▸ orderOf_pos c
  have hg : 0 < k.gcd m := Nat.gcd_pos_of_pos_left m hkpos
  have hq : 0 < k / k.gcd m := Nat.div_pos (Nat.gcd_le_left m hkpos) hg
  have hord : orderOf (c ^ m) = k / k.gcd m := by rw [orderOf_pow, ho]
  have hall : ∀ n ∈ (c ^ m).cycleType, n = k / k.gcd m := by
    intro n hn
    rw [← hord]
    apply Nat.dvd_antisymm (dvd_of_mem_cycleType hn)
    rw [cycleType_def, Multiset.mem_map] at hn
    obtain ⟨d, hd, rfl⟩ := hn
    have hd' := mem_cycleFactorsFinset_iff.1 hd
    obtain ⟨x, hx, -⟩ := id hd'.1
    have hxd : x ∈ d.supportFinset := mem_supportFinset_iff.2 hx
    have hxc : c x ≠ x := by
      rw [← mem_supportFinset_iff, ← hsupp]
      exact mem_cycleFactorsFinset_supportFinset_le hd hxd
    have hpow : ∀ j : ℕ, ((c ^ m) ^ j) x = (d ^ j) x := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]
        exact (hd'.2 _ (pow_apply_mem_supportFinset.2 hxd)).symm
    apply orderOf_dvd_of_pow_eq_one
    have h1 := hpow d.supportFinset.card
    simp only [Function.comp_apply]
    rw [← hd'.1.orderOf, pow_orderOf_eq_one, Perm.one_apply, ← pow_mul] at h1
    rw [← hd'.1.orderOf, ← pow_mul]
    exact (hc.pow_eq_one_iff' hxc).2 h1
  refine ⟨hsupp, ?_⟩
  have hrep := Multiset.eq_replicate_card.2 hall
  have hsum := sum_cycleType (c ^ m)
  rw [hrep, Multiset.sum_replicate, hsupp, hk, smul_eq_mul] at hsum
  have hcard : Multiset.card (c ^ m).cycleType = k.gcd m := by
    apply Nat.eq_of_mul_eq_mul_right hq
    rw [hsum, Nat.mul_div_cancel' (Nat.gcd_dvd_left k m)]
  rw [hcard] at hrep
  exact hrep

/-- `eighth-power`: let `c` be any cycle of length `12` on any finite set. Then `c ^ 8` moves the
same `12` points and has exactly `4` cycles, each of length `3`; they are disjoint and their product
is `c ^ 8`. Moreover `24` is the least positive multiple of `8` that `12` divides, and `4` is the
greatest common divisor of `12` and `8`. Such a `c` exists. -/
theorem eighth_power :
    (∀ (X : Type*) [Fintype X] [DecidableEq X] (c : Perm X), c.IsCycle →
      c.supportFinset.card = 12 →
      (c ^ 8).supportFinset = c.supportFinset ∧
      (c ^ 8).cycleFactorsFinset.card = 4 ∧
      (∀ d ∈ (c ^ 8).cycleFactorsFinset, d.IsCycle ∧ d.supportFinset.card = 3) ∧
      ((c ^ 8).cycleFactorsFinset : Set (Perm X)).Pairwise Perm.Disjoint ∧
      (c ^ 8).cycleFactorsFinset.noncommProd id (cycleFactorsFinset_mem_commute (c ^ 8)) =
        c ^ 8) ∧
    IsLeast {n : ℕ | 0 < n ∧ 8 ∣ n ∧ 12 ∣ n} 24 ∧ Nat.gcd 12 8 = 4 ∧
    (∃ c : Perm (Fin 12), c.IsCycle ∧ c.supportFinset.card = 12) := by
  refine ⟨?_, ⟨by simp, ?_⟩, by norm_num, finRotate 12, isCycle_finRotate, ?_⟩
  · intro X _ _ c hc h12
    obtain ⟨hs, ht⟩ := cycle_pow hc h12 (m := 8) (by norm_num)
    have ht' : (c ^ 8).cycleType = Multiset.replicate 4 3 := ht
    refine ⟨hs, ?_, ?_, cycleFactorsFinset_pairwise_disjoint _, cycleFactorsFinset_noncommProd _⟩
    · have := congrArg Multiset.card ht'
      rw [cycleType_def, Multiset.card_map, Multiset.card_replicate] at this
      exact this
    · intro d hd
      refine ⟨(mem_cycleFactorsFinset_iff.1 hd).1, ?_⟩
      have hm : d.supportFinset.card ∈ (c ^ 8).cycleType := by
        rw [cycleType_def]
        exact Multiset.mem_map.2 ⟨d, hd, rfl⟩
      rw [ht'] at hm
      exact Multiset.eq_of_mem_replicate hm
  · rintro n ⟨h0, h8, h12⟩
    omega
  · rw [supportFinset_finRotate, Finset.card_univ, Fintype.card_fin]

/-- `which-powers-stay-whole`: let `c` be any cycle of length `10` on any finite set. Then `c ^ m`
is a cycle of length `10` exactly when `m` and `10` have no common divisor except `1`. So `c ^ 3`,
`c ^ 7` and `c ^ 9` are, and `c ^ 2` and `c ^ 5` are not. Moreover `c ^ 9` is the inverse of `c`,
`c ^ 2` consists of two cycles of length `5` and `c ^ 5` of five cycles of length `2`. Such a `c`
exists. -/
theorem which_powers_stay_whole :
    (∀ (X : Type*) [Fintype X] [DecidableEq X] (c : Perm X), c.IsCycle →
      c.supportFinset.card = 10 →
      (∀ m : ℕ, ((c ^ m).IsCycle ∧ (c ^ m).supportFinset.card = 10) ↔ m.Coprime 10) ∧
      ¬ ((c ^ 2).IsCycle ∧ (c ^ 2).supportFinset.card = 10) ∧
      ((c ^ 3).IsCycle ∧ (c ^ 3).supportFinset.card = 10) ∧
      ¬ ((c ^ 5).IsCycle ∧ (c ^ 5).supportFinset.card = 10) ∧
      ((c ^ 7).IsCycle ∧ (c ^ 7).supportFinset.card = 10) ∧
      ((c ^ 9).IsCycle ∧ (c ^ 9).supportFinset.card = 10) ∧
      c ^ 9 = c⁻¹ ∧
      (c ^ 2).cycleType = {5, 5} ∧ (c ^ 5).cycleType = {2, 2, 2, 2, 2}) ∧
    (∃ c : Perm (Fin 10), c.IsCycle ∧ c.supportFinset.card = 10) := by
  refine ⟨?_, finRotate 10, isCycle_finRotate, ?_⟩
  · intro X _ _ c hc h10
    have ho : orderOf c = 10 := hc.orderOf.trans h10
    have key : ∀ m : ℕ,
        ((c ^ m).IsCycle ∧ (c ^ m).supportFinset.card = 10) ↔ m.Coprime 10 := by
      intro m
      rw [hc.pow_iff, ho]
      refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
      have hm : ¬ 10 ∣ m := fun hd => by
        have := Nat.eq_one_of_dvd_coprimes h hd dvd_rfl
        omega
      rw [(cycle_pow hc h10 hm).1, h10]
    refine ⟨key, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [key]; decide
    · rw [key]; decide
    · rw [key]; decide
    · rw [key]; decide
    · rw [key]; decide
    · rw [eq_inv_iff_mul_eq_one, ← pow_succ]
      exact orderOf_dvd_iff_pow_eq_one.1 (by rw [ho])
    · exact (cycle_pow hc h10 (m := 2) (by norm_num)).2
    · exact (cycle_pow hc h10 (m := 5) (by norm_num)).2
  · rw [supportFinset_finRotate, Finset.card_univ, Fintype.card_fin]

/-- The number of points on the journey of `x` under `σ`: the length of the cycle of `σ` that
contains `x`, and `1` if `σ` fixes `x`. -/
noncomputable def journeyLength {X : Type*} (σ : Perm X) (x : X) : ℕ :=
  Nat.card {y : X // σ.SameCycle x y}

/-- On a finite set the journey of `x` has as many points as the least positive number of steps
after which `x` is back. -/
theorem journeyLength_eq {X : Type*} [Finite X] (σ : Perm X) (x : X) :
    journeyLength σ x = Function.minimalPeriod σ x := by
  classical
  have := Fintype.ofFinite X
  have h := MulAction.minimalPeriod_eq_card (a := σ) (b := x)
  change Function.minimalPeriod σ x = _ at h
  rw [h, ← Nat.card_eq_fintype_card, journeyLength]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun y => ?_)
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨⟨σ ^ i, i, rfl⟩, hi⟩
  · rintro ⟨⟨_, i, rfl⟩, hi⟩
    exact ⟨i, hi⟩

/-- The journey of `x` has one point exactly when `σ` fixes `x`. -/
theorem journeyLength_eq_one {X : Type*} [Finite X] (σ : Perm X) (x : X) :
    journeyLength σ x = 1 ↔ σ x = x := by
  rw [journeyLength_eq, Function.minimalPeriod_eq_one_iff_isFixedPt]
  rfl

/-- If `σ ^ 7` fixes `x`, the length of the cycle through `x` divides `7`, so it is `1` or `7`. -/
theorem journeyLength_of_seven {X : Type*} [Finite X] (σ : Perm X) (x : X)
    (h : (σ ^ 7) x = x) :
    journeyLength σ x ∣ 7 ∧ (journeyLength σ x = 1 ∨ journeyLength σ x = 7) := by
  have hd : journeyLength σ x ∣ 7 := by
    rw [journeyLength_eq, ← Function.isPeriodicPt_iff_minimalPeriod_dvd]
    change σ^[7] x = x
    rwa [Perm.iterate_eq_pow]
  exact ⟨hd, (Nat.dvd_prime (by norm_num)).1 hd⟩

/-- `one-step-from-seven`: let `σ` be a permutation of a finite set such that `σ ^ 7` fixes `x`, and
let `m` be the length of the cycle through `x`. Then `m` divides `7`, so the second line follows.
So `m` is `1` or `7`, and `σ` fixes `x` exactly when `m = 1`, so the last line follows from the
third. The third line does not follow: for a cycle `c` of length `7` on any finite set, `c ^ 7`
fixes every point, `c` moves each of its seven points `x`, and `m = 7` there. Such a cycle exists,
so the conclusion is false in general as well. -/
theorem one_step_from_seven :
    (∀ (X : Type*) [Finite X] (σ : Perm X) (x : X),
      (journeyLength σ x = 1 ↔ σ x = x) ∧
      ((σ ^ 7) x = x → journeyLength σ x ∣ 7 ∧
        (journeyLength σ x = 1 ∨ journeyLength σ x = 7))) ∧
    (∀ (X : Type*) [Fintype X] [DecidableEq X] (c : Perm X), c.IsCycle →
      c.supportFinset.card = 7 → c ^ 7 = 1 ∧
        ∀ x ∈ c.supportFinset, c x ≠ x ∧ journeyLength c x = 7) ∧
    (∃ c : Perm (Fin 7), c.IsCycle ∧ c.supportFinset.card = 7) ∧
    (¬ ∀ (X : Type) [Finite X] (σ : Perm X) (x : X), (σ ^ 7) x = x →
      journeyLength σ x = 1) ∧
    (¬ ∀ (X : Type) [Finite X] (σ : Perm X) (x : X), (σ ^ 7) x = x → σ x = x) := by
  refine ⟨fun X _ σ x => ⟨journeyLength_eq_one σ x, journeyLength_of_seven σ x⟩, ?_,
    ⟨finRotate 7, isCycle_finRotate, ?_⟩, ?_, ?_⟩
  · intro X _ _ c hc h7
    have hp : c ^ 7 = 1 := by rw [← h7, ← hc.orderOf, pow_orderOf_eq_one]
    refine ⟨hp, fun x hx => ?_⟩
    have hx' : c x ≠ x := mem_supportFinset_iff.1 hx
    exact ⟨hx', (journeyLength_of_seven c x (by rw [hp]; rfl)).2.resolve_left
      fun h => hx' ((journeyLength_eq_one c x).1 h)⟩
  · rw [supportFinset_finRotate, Finset.card_univ, Fintype.card_fin]
  · intro H
    have := (journeyLength_eq_one _ _).1 (H (Fin 7) (finRotate 7) 0 (by decide))
    revert this
    decide
  · intro H
    have := H (Fin 7) (finRotate 7) 0 (by decide)
    revert this
    decide

end Arche.Drills.Items.EightShuffles
