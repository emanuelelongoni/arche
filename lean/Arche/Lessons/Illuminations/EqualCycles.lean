import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Ring

/-! Permutations made of equally long cycles (grp.permutations.cycles-of-equal-length).

`C m k n` is the set of products of `k` disjoint `m`-cycles in `Perm (Fin n)`. Part (a) is proved by
counting the pairs of a cycle and a permutation that contains it, as in the atom, and Step 2 by the
products that leave out one of `m * j + 1` chosen points.

One departure: the recursion of Step 3 is not proved by following one point round its cycle. It is
read from part (a), with Mathlib's number `(m - 1)! * n.choose m` of `m`-cycles. -/

open Equiv Equiv.Perm Finset
open scoped Nat

namespace Arche.Lessons.Illuminations.EqualCycles

/-- Source: grp.permutations.cycles-of-equal-length. The products of `k` disjoint `m`-cycles
in `Perm (Fin n)`. Mathlib leaves fixed points out of the cycle type. -/
def C (m k n : ℕ) : Finset (Perm (Fin n)) :=
  univ.filter fun g => g.cycleType = Multiset.replicate k m

lemma mem_C {m k n : ℕ} {g : Perm (Fin n)} :
    g ∈ C m k n ↔ g.cycleType = Multiset.replicate k m := by simp [C]

/-! ### Step 1: the pairs -/

/-- Each element of `C m k n` has exactly `k` cycles. -/
lemma card_cycles {m k n : ℕ} {g : Perm (Fin n)} (hg : g ∈ C m k n) :
    g.cycleFactorsFinset.card = k := by
  have h := congrArg Multiset.card (mem_C.1 hg)
  rwa [cycleType_def, Multiset.card_map, Multiset.card_replicate] at h

/-- Each of the cycles is an `m`-cycle. -/
lemma cycle_mem {m k n : ℕ} {g c : Perm (Fin n)} (hg : g ∈ C m k n)
    (hc : c ∈ g.cycleFactorsFinset) : c ∈ C m 1 n := by
  have cyc := (mem_cycleFactorsFinset_iff.1 hc).1
  have le := cycleType_le_of_mem_cycleFactorsFinset hc
  rw [cyc.cycleType, mem_C.1 hg, Multiset.singleton_le] at le
  rw [mem_C, cyc.cycleType, Multiset.eq_of_mem_replicate le, Multiset.replicate_one]

/-- An `m`-cycle `c` is completed to an element of `C m (j + 1) n` by the products of `j` disjoint
`m`-cycles on the `n - m` points that `c` fixes. -/
lemma card_completions {m j n : ℕ} {c : Perm (Fin n)} (hc : c ∈ C m 1 n) :
    ((C m (j + 1) n).filter fun g => c ∈ g.cycleFactorsFinset).card = (C m j (n - m)).card := by
  have type : c.cycleType = {m} := by rw [mem_C.1 hc, Multiset.replicate_one]
  have cyc : c.IsCycle := card_cycleType_eq_one.1 (by rw [type, Multiset.card_singleton])
  have size : Fintype.card {x // c x = x} = n - m := by
    have h := c.sum_cycleType
    rw [type, Multiset.sum_singleton] at h
    have e : (univ.filter fun x => c x = x) = c.supportFinsetᶜ := by ext x; simp
    rw [Fintype.card_subtype, e, card_compl, ← h, Fintype.card_fin]
  let f : Fin (n - m) ≃ {x // c x = x} := (Fintype.equivFinOfCardEq size).symm
  have dis (h : Perm (Fin (n - m))) : Disjoint c (h.extendDomain f) := by
    intro x
    by_cases hx : c x = x
    · exact Or.inl hx
    · exact Or.inr (extendDomain_apply_not_subtype _ _ hx)
  symm
  refine card_bij (fun h _ => c * h.extendDomain f) ?_ ?_ ?_
  · intro h hh
    rw [mem_filter, mem_C, (dis h).cycleType_mul, cycleType_extendDomain, mem_C.1 hh, type,
      (dis h).cycleFactorsFinset_mul_eq_union, cyc.cycleFactorsFinset_eq_singleton]
    exact ⟨by rw [Multiset.singleton_add, Multiset.replicate_succ], by simp⟩
  · intro h _ h' _ e
    exact extendDomainHom_injective f (mul_left_cancel e)
  · intro g hg
    obtain ⟨hg, hcg⟩ := mem_filter.1 hg
    have d := disjoint_mul_inv_of_mem_cycleFactorsFinset hcg
    set r := g * c⁻¹ with hr
    have moved (x) (hx : r x ≠ x) : c x = x := (d x).resolve_left hx
    have stable (x) : c (r x) = r x ↔ c x = x := by
      have comm : c (r x) = r (c x) := (DFunLike.congr_fun d.commute.eq x).symm
      rw [comm, r.injective.eq_iff]
    have ext : (f.symm.permCongr (r.subtypePerm stable)).extendDomain f = r := by
      refine Equiv.ext fun x => ?_
      by_cases hx : c x = x
      · refine (extendDomain_apply_subtype _ f hx).trans ?_
        simp [Equiv.permCongr_apply]
      · refine (extendDomain_apply_not_subtype _ f hx).trans ?_
        by_contra h
        exact hx (moved x fun e => h (by rw [e]))
    refine ⟨f.symm.permCongr (r.subtypePerm stable), ?_, ?_⟩
    · rw [mem_C, ← cycleType_extendDomain f, ext, hr,
        cycleType_mul_inv_mem_cycleFactorsFinset_eq_sub hcg, mem_C.1 hg, type,
        Multiset.replicate_succ, Multiset.sub_singleton, Multiset.erase_cons_head]
    · rw [ext, ← d.commute.eq, hr, inv_mul_cancel_right]

/-- Source: grp.permutations.cycles-of-equal-length, part (a), and Step 1 of its proof
grp.permutations.cycles-of-equal-length.proof: the pairs of an `m`-cycle and an element of `C m k n`
that contains it are counted in two ways. It holds for every `m` and `n`, and for `k ≥ 1`. -/
theorem count_pairs (m n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    k * (C m k n).card = (C m (k - 1) (n - m)).card * (C m 1 n).card := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have pairs := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := C m (j + 1) n)
    (t := C m 1 n) fun g c => c ∈ g.cycleFactorsFinset
  have left : ∀ g ∈ C m (j + 1) n,
      ((C m 1 n).bipartiteAbove (fun g c => c ∈ g.cycleFactorsFinset) g).card = j + 1 := by
    intro g hg
    rw [← card_cycles hg]
    congr 1
    ext c
    rw [mem_bipartiteAbove]
    exact ⟨fun h => h.2, fun h => ⟨cycle_mem hg h, h⟩⟩
  have right : ∀ c ∈ C m 1 n,
      ((C m (j + 1) n).bipartiteBelow (fun g c => c ∈ g.cycleFactorsFinset) c).card =
        (C m j (n - m)).card := fun c hc => card_completions hc
  rw [sum_congr rfl left, sum_congr rfl right] at pairs
  simp only [sum_const, smul_eq_mul] at pairs
  rw [Nat.add_sub_cancel, mul_comm, pairs, mul_comm]

/-- There are `m`-cycles as soon as there are `m` points. -/
lemma cycles_pos {m n : ℕ} (hm : 2 ≤ m) (hn : m ≤ n) : 0 < (C m 1 n).card := by
  obtain ⟨g, hg⟩ := (exists_with_cycleType_iff (Fin n) (m := {m})).2 (by simpa using ⟨hn, hm⟩)
  exact card_pos.2 ⟨g, by rw [mem_C, hg, Multiset.replicate_one]⟩

/-- The number of `m`-cycles, from Mathlib. -/
lemma card_cycles_eq {m n : ℕ} (hm : 2 ≤ m) (hn : m ≤ n) :
    (C m 1 n).card = (m - 1)! * n.choose m := by
  have h := card_of_cycleType_singleton (α := Fin n) hm (by simpa using hn)
  rw [Fintype.card_fin] at h
  rw [← h, C, Multiset.replicate_one]

/-! ### Step 2: points left over -/

/-- For each of `m * j + 1` chosen points there is a product of `j` disjoint `m`-cycles that moves
exactly the other chosen points. -/
lemma leave_one_out {m j p : ℕ} (hm : 2 ≤ m) (hp : m * j + 1 ≤ p) :
    m * j + 1 ≤ (C m j p).card := by
  obtain ⟨T, hT⟩ := exists_subset_card_eq (s := (univ : Finset (Fin p))) (n := m * j + 1)
    (by simpa using hp)
  have ex : ∀ x ∈ T, ∃ g ∈ C m j p, g.supportFinset = T.erase x := by
    intro x hx
    have size : Fintype.card {y // y ∈ T.erase x} = m * j := by
      rw [Fintype.card_coe, card_erase_of_mem hx, hT.2, Nat.add_sub_cancel]
    obtain ⟨h, hh⟩ := (exists_with_cycleType_iff {y // y ∈ T.erase x}
      (m := Multiset.replicate j m)).2 ⟨by
        rw [size, Multiset.sum_replicate, smul_eq_mul, mul_comm], fun a ha => by
        rwa [Multiset.eq_of_mem_replicate ha]⟩
    have type : (ofSubtype h).cycleType = Multiset.replicate j m := by
      rw [cycleType_ofSubtype, hh]
    refine ⟨ofSubtype h, mem_C.2 type, eq_of_subset_of_card_le ?_ ?_⟩
    · intro y hy
      by_contra hn
      exact mem_supportFinset_iff.1 hy (ofSubtype_apply_of_not_mem h hn)
    · rw [← sum_cycleType, type, Multiset.sum_replicate, smul_eq_mul, mul_comm j,
        ← Fintype.card_coe, size]
  choose! g mem supp using ex
  rw [← hT.2]
  refine card_le_card_of_injOn g mem fun x hx y hy e => ?_
  have h : T.erase x = T.erase y := by rw [← supp x hx, ← supp y hy, e]
  by_contra ne
  exact notMem_erase x T (h ▸ mem_erase.2 ⟨ne, hx⟩)

/-! ### Step 3: no points left over -/

lemma none (m n : ℕ) : (C m 0 n).card = 1 := by
  have : C m 0 n = {1} := by ext g; simp [mem_C]
  rw [this, card_singleton]

/-- The product in Step 3 is `(m * j - 1).descFactorial (m - 1)`. -/
lemma recursion {m j : ℕ} (hm : 2 ≤ m) (hj : 1 ≤ j) :
    (C m j (m * j)).card =
      (m * j - 1).descFactorial (m - 1) * (C m (j - 1) (m * (j - 1))).card := by
  have fit : m ≤ m * j := Nat.le_mul_of_pos_right m hj
  have pairs := count_pairs m (m * j) hj
  have cycles : m * (C m 1 (m * j)).card = m * (j * (m * j - 1).descFactorial (m - 1)) := by
    rw [card_cycles_eq hm fit, ← mul_assoc, Nat.mul_factorial_pred (by omega),
      ← Nat.descFactorial_eq_factorial_mul_choose]
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ (a + 1) * j)
    rw [hb, Nat.succ_descFactorial_succ, ← hb, Nat.add_sub_cancel, hb, Nat.add_sub_cancel, ← hb,
      mul_assoc]
  have cycles := Nat.eq_of_mul_eq_mul_left (by omega) cycles
  have e : m * j - m = m * (j - 1) := by rw [Nat.mul_sub, mul_one]
  rw [cycles, e] at pairs
  refine Nat.eq_of_mul_eq_mul_left hj (pairs.trans ?_)
  ring

/-! ### Step 4: two equalities -/

lemma full_pos {m : ℕ} (hm : 2 ≤ m) (j : ℕ) : 1 ≤ (C m j (m * j)).card := by
  obtain ⟨g, hg⟩ := (exists_with_cycleType_iff (Fin (m * j)) (m := Multiset.replicate j m)).2
    ⟨by simp [mul_comm], fun a ha => by rwa [Multiset.eq_of_mem_replicate ha]⟩
  exact card_pos.2 ⟨g, mem_C.2 hg⟩

lemma two_step {j : ℕ} (hj : 1 ≤ j) :
    (C 2 j (2 * j)).card = (2 * j - 1) * (C 2 (j - 1) (2 * (j - 1))).card := by
  simpa using recursion le_rfl hj

lemma two_one : (C 2 1 (2 * 1)).card = 1 := by
  rw [two_step le_rfl, none]

lemma two_two : (C 2 2 (2 * 2)).card = 3 := by
  rw [two_step (by omega), two_one]

lemma two_large {j : ℕ} (hj : 3 ≤ j) : j + 1 < (C 2 j (2 * j)).card := by
  have three : ∀ i, 2 ≤ i → 3 ≤ (C 2 i (2 * i)).card := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact two_two.ge
    | succ i hi ih =>
      rw [two_step (by omega), Nat.add_sub_cancel]
      exact ih.trans (Nat.le_mul_of_pos_left _ (by omega))
  rw [two_step (by omega)]
  have := Nat.mul_le_mul_left (2 * j - 1) (three (j - 1) (by omega))
  omega

lemma three_one : (C 3 1 (3 * 1)).card = 2 := by
  rw [recursion (by omega) le_rfl, none]
  rfl

/-- For `m ≥ 3` the product contains the factors `m * j - 1` and `m * j - 2`. -/
lemma two_factors {m j : ℕ} (hm : 3 ≤ m) (hj : 1 ≤ j) :
    (m * j - 1) * (m * j - 2) ≤ (C m j (m * j)).card := by
  have fit : m ≤ m * j := Nat.le_mul_of_pos_right m hj
  rw [recursion (by omega) hj]
  refine le_trans ?_ (Nat.le_mul_of_pos_right _ (full_pos (by omega) (j - 1)))
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ (a + 3) * j)
  rw [hb, show b + 3 - 1 = b + 1 + 1 by omega, show a + 3 - 1 = a + 1 + 1 by omega,
    show b + 3 - 2 = b + 1 by omega, Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ,
    ← mul_assoc]
  exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun h => by
    rw [Nat.descFactorial_eq_zero_iff_lt] at h; omega)

lemma large {m j : ℕ} (hm : 3 ≤ m) (hj : 1 ≤ j) (h : ¬(m = 3 ∧ j = 1)) :
    j + 1 < (C m j (m * j)).card := by
  refine lt_of_lt_of_le ?_ (two_factors hm hj)
  rcases hj.eq_or_lt with rfl | hj
  · have : 3 * 2 ≤ (m * 1 - 1) * (m * 1 - 2) := Nat.mul_le_mul (by omega) (by omega)
    omega
  · have low : 3 * j ≤ m * j := Nat.mul_le_mul_right j hm
    have : (j + 2) * 1 ≤ (m * j - 1) * (m * j - 2) := Nat.mul_le_mul (by omega) (by omega)
    omega

/-- Source: grp.permutations.cycles-of-equal-length.proof, Steps 2 and 4: the number `N` of ways to
complete an `m`-cycle, compared with `k`. -/
theorem completions_compare {m k n : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) (hn : m * k ≤ n) :
    ((C m (k - 1) (n - m)).card = k ↔ n = 6 ∧ ((m = 2 ∧ k = 3) ∨ (m = 3 ∧ k = 2))) ∧
    ((C m (k - 1) (n - m)).card < k ↔ m = 2 ∧ k = 2 ∧ n = 4) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
  have split : m * (j + 1) = m * j + m := by ring
  rw [Nat.add_sub_cancel]
  rcases hn.eq_or_lt with rfl | hn
  · rw [split, Nat.add_sub_cancel]
    rcases hm.eq_or_lt with rfl | hm
    · obtain rfl | rfl | hj : j = 1 ∨ j = 2 ∨ 3 ≤ j := by omega
      · rw [two_one]; omega
      · rw [two_two]; omega
      · have := two_large hj
        omega
    · by_cases h : m = 3 ∧ j = 1
      · obtain ⟨rfl, rfl⟩ := h
        rw [three_one]; omega
      · have := large hm (by omega) h
        omega
  · have big := leave_one_out (j := j) (p := n - m) hm (by omega)
    have low : 2 * j ≤ m * j := Nat.mul_le_mul_right j hm
    constructor
    · refine iff_of_false (by omega) ?_
      rintro ⟨rfl, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ <;> omega
    · refine iff_of_false (by omega) ?_
      rintro ⟨rfl, h, rfl⟩
      omega

/-! ### Step 5: the conclusion -/

/-- Source: grp.permutations.cycles-of-equal-length, the second sentence of part (a). -/
theorem compare_iff {m k n : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) (hn : m * k ≤ n) :
    ((C m k n).card = (C m 1 n).card ↔ (C m (k - 1) (n - m)).card = k) ∧
    ((C m k n).card < (C m 1 n).card ↔ (C m (k - 1) (n - m)).card < k) := by
  have fit : m ≤ n := (Nat.le_mul_of_pos_right m (by omega)).trans hn
  have pos := cycles_pos hm fit
  have pairs := count_pairs m n (by omega : 1 ≤ k)
  constructor
  · rw [← Nat.mul_right_inj (by omega : k ≠ 0), pairs, Nat.mul_left_inj pos.ne']
  · rw [← Nat.mul_lt_mul_left (by omega : 0 < k), pairs, Nat.mul_lt_mul_right pos]

/-- Source: grp.permutations.cycles-of-equal-length, part (b). -/
theorem card_eq_iff {m k n : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) (hn : m * k ≤ n) :
    (C m k n).card = (C m 1 n).card ↔ n = 6 ∧ ((m = 2 ∧ k = 3) ∨ (m = 3 ∧ k = 2)) :=
  (compare_iff hm hk hn).1.trans (completions_compare hm hk hn).1

/-- Source: grp.permutations.cycles-of-equal-length, part (c). -/
theorem card_lt_iff {m k n : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) (hn : m * k ≤ n) :
    (C m k n).card < (C m 1 n).card ↔ m = 2 ∧ k = 2 ∧ n = 4 :=
  (compare_iff hm hk hn).2.trans (completions_compare hm hk hn).2

/-- Source: grp.permutations.cycles-of-equal-length.proof. Parts (a), (b) and (c) together. -/
theorem cycles_of_equal_length {m k n : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) (hn : m * k ≤ n) :
    k * (C m k n).card = (C m (k - 1) (n - m)).card * (C m 1 n).card ∧
    ((C m k n).card = (C m 1 n).card ↔ n = 6 ∧ ((m = 2 ∧ k = 3) ∨ (m = 3 ∧ k = 2))) ∧
    ((C m k n).card < (C m 1 n).card ↔ m = 2 ∧ k = 2 ∧ n = 4) ∧
    (¬(n = 6 ∧ ((m = 2 ∧ k = 3) ∨ (m = 3 ∧ k = 2))) → ¬(m = 2 ∧ k = 2 ∧ n = 4) →
      (C m 1 n).card < (C m k n).card) := by
  have eq := card_eq_iff hm hk hn
  have lt := card_lt_iff hm hk hn
  refine ⟨count_pairs m n (by omega), eq, lt, fun h h' => ?_⟩
  rw [← eq] at h
  rw [← lt] at h'
  omega

/-- Source: grp.permutations.involution-class-sizes.proof-count-the-pairs, Step 3: part 3 of
grp.permutations.involution-class-sizes, with the values in degrees 6 and 4. -/
theorem involutions {k n : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n) :
    ((C 2 k n).card = (C 2 1 n).card ↔ n = 6 ∧ k = 3) ∧
    ((C 2 k n).card < (C 2 1 n).card ↔ n = 4 ∧ k = 2) ∧
    (¬(n = 6 ∧ k = 3) → ¬(n = 4 ∧ k = 2) → (C 2 1 n).card < (C 2 k n).card) ∧
    ((C 2 3 6).card = 15 ∧ (C 2 1 6).card = 15) ∧ ((C 2 2 4).card = 3 ∧ (C 2 1 4).card = 6) := by
  have eq : (C 2 k n).card = (C 2 1 n).card ↔ n = 6 ∧ k = 3 :=
    (card_eq_iff le_rfl hk hn).trans (by omega)
  have lt : (C 2 k n).card < (C 2 1 n).card ↔ n = 4 ∧ k = 2 :=
    (card_lt_iff le_rfl hk hn).trans (by omega)
  have six : (C 2 1 6).card = 15 := by rw [card_cycles_eq le_rfl (by omega)]; decide
  have four : (C 2 1 4).card = 6 := by rw [card_cycles_eq le_rfl (by omega)]; decide
  refine ⟨eq, lt, fun h h' => ?_, ⟨?_, six⟩, two_two, four⟩
  · rw [← eq] at h
    rw [← lt] at h'
    omega
  · rw [← six]
    exact (card_eq_iff le_rfl (by omega) (by omega)).2 (by omega)

/-- Source: grp.permutations.order-three-class-sizes.proof-count-the-pairs, Step 3: part 3 of
grp.permutations.order-three-class-sizes, with the values in degree 6. -/
theorem order_three {k n : ℕ} (hk : 2 ≤ k) (hn : 3 * k ≤ n) :
    ((C 3 k n).card = (C 3 1 n).card ↔ n = 6 ∧ k = 2) ∧
    (¬(n = 6 ∧ k = 2) → (C 3 1 n).card < (C 3 k n).card) ∧
    ((C 3 2 6).card = 40 ∧ (C 3 1 6).card = 40) := by
  have eq : (C 3 k n).card = (C 3 1 n).card ↔ n = 6 ∧ k = 2 :=
    (card_eq_iff (by omega) hk hn).trans (by omega)
  have six : (C 3 1 6).card = 40 := by rw [card_cycles_eq (by omega) (by omega)]; decide
  refine ⟨eq, fun h => ?_, ?_, six⟩
  · have lt := card_lt_iff (by omega : 2 ≤ 3) hk hn
    rw [← eq] at h
    omega
  · rw [← six]
    exact (card_eq_iff (by omega) (by omega) (by omega)).2 (by omega)

end Arche.Lessons.Illuminations.EqualCycles
