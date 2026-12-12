import Mathlib

namespace Arche.Lessons.Permutations.AutOfSn

open Equiv Equiv.Perm
open scoped Nat

/-- Sources: grp.permutations.involution-class-sizes and grp.permutations.order-three-class-sizes.
The prime-order classification in part 1, using Mathlib's cycle type without fixed points. -/
theorem primeOrderCycleType (n p : ℕ) (hp : p.Prime) (g : Perm (Fin n)) :
    orderOf g = p ↔ ∃ k, 1 ≤ k ∧ p * k ≤ n ∧ g.cycleType = Multiset.replicate k p := by
  constructor
  · intro order
    obtain ⟨k, hk⟩ := cycleType_prime_order (σ := g) (order.symm ▸ hp)
    rw [order] at hk
    have size := g.sum_cycleType_le
    rw [hk, Multiset.sum_replicate, nsmul_eq_mul, Fintype.card_fin, mul_comm] at size
    exact ⟨k + 1, by omega, size, hk⟩
  · rintro ⟨k, hk, hfit, shape⟩
    rw [← g.lcm_cycleType, shape]
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    clear hk shape hfit
    induction q with
    | zero => simp
    | succ q ih => rw [Multiset.replicate_succ, Multiset.lcm_cons, ih, lcm_eq_nat_lcm, Nat.lcm_self]

/-- Sources: grp.permutations.involution-class-sizes and grp.permutations.order-three-class-sizes.
Part 1: a feasible type with positive multiplicity names one nonempty conjugacy class. -/
theorem repeatedCycleTypeClass (n p k : ℕ) (hp : 2 ≤ p) (_hk : 1 ≤ k) (hfit : p * k ≤ n) :
    ∃ g : Perm (Fin n), ∀ h : Perm (Fin n),
      IsConj g h ↔ h.cycleType = Multiset.replicate k p := by
  have fit : (Multiset.replicate k p).sum ≤ Fintype.card (Fin n) := by
    simpa [Multiset.sum_replicate, nsmul_eq_mul, mul_comm] using hfit
  have parts : ∀ a ∈ Multiset.replicate k p, 2 ≤ a := by
    intro a ha
    rwa [Multiset.eq_of_mem_replicate ha]
  obtain ⟨g, hg⟩ := (exists_with_cycleType_iff (Fin n)).mpr ⟨fit, parts⟩
  exact ⟨g, fun h => by rw [isConj_iff_cycleType_eq, hg, eq_comm]⟩

/-- Sources: grp.permutations.involution-class-sizes and grp.permutations.order-three-class-sizes.
Part 2: the class cardinality times its counting denominator is n factorial. -/
private theorem repeatedCycleTypeCardMul (n p k : ℕ) (hp : 2 ≤ p) (hk : 1 ≤ k) (hfit : p * k ≤ n) :
    (Finset.univ.filter fun g : Perm (Fin n) =>
      g.cycleType = Multiset.replicate k p).card *
      (p ^ k * k.factorial * (n - p * k).factorial) = n.factorial := by
  have nonzero : k ≠ 0 := by omega
  have fit : (Multiset.replicate k p).sum ≤ n := by
    simpa [Multiset.sum_replicate, nsmul_eq_mul, mul_comm] using hfit
  have parts : ∀ a ∈ Multiset.replicate k p, 2 ≤ a := by
    intro a ha
    rwa [Multiset.eq_of_mem_replicate ha]
  have support : (Multiset.replicate k p).toFinset = {p} := by
    ext a
    simp [nonzero]
  have count := card_of_cycleType_mul_eq (Fin n) (Multiset.replicate k p)
  rw [Fintype.card_fin, ite_eq_left ⟨fit, parts⟩, support] at count
  simp only [Multiset.sum_replicate, nsmul_eq_mul, Multiset.prod_replicate,
    Finset.prod_singleton, Multiset.count_replicate_self] at count
  change (Finset.univ.filter fun g : Perm (Fin n) =>
    g.cycleType = Multiset.replicate k p).card *
      ((n - k * p).factorial * p ^ k * k.factorial) = n.factorial at count
  rw [mul_comm k p, show (n - p * k).factorial * p ^ k * k.factorial =
    p ^ k * k.factorial * (n - p * k).factorial by ring] at count
  exact count

/-- Sources: grp.permutations.involution-class-sizes and grp.permutations.order-three-class-sizes.
Part 2: cardinality of the class of permutations with exactly k nontrivial p-cycles. -/
theorem repeatedCycleTypeCard (n p k : ℕ) (hp : 2 ≤ p) (hk : 1 ≤ k) (hfit : p * k ≤ n) :
    (Finset.univ.filter fun g : Perm (Fin n) =>
      g.cycleType = Multiset.replicate k p).card =
      n.factorial / (p ^ k * k.factorial * (n - p * k).factorial) := by
  symm
  apply Nat.div_eq_of_eq_mul_left (by positivity)
  exact (repeatedCycleTypeCardMul n p k hp hk hfit).symm

/-- Source: grp.permutations.order-three-class-sizes, part 1.
An order-three permutation is even since the sign homomorphism has codomain of order two. -/
theorem orderThreeMemAlternating {n : ℕ} (g : Perm (Fin n)) (hg : orderOf g = 3) :
    g ∈ alternatingGroup (Fin n) := by
  rw [mem_alternatingGroup]
  have h3 : orderOf (sign g) ∣ 3 := hg ▸ orderOf_map_dvd sign g
  have h2 : orderOf (sign g) ∣ 2 := by simpa using orderOf_dvd_card (x := sign g)
  exact orderOf_eq_one_iff.mp (by simpa using Nat.dvd_gcd h2 h3)

/-- Sources: grp.permutations.involution-class-sizes and grp.permutations.order-three-class-sizes.
The part 3 comparison grows with the number m of fixed points. -/
private theorem growFixedPoints (p k : ℕ) (h : 2 ≤ p * (k - 1)) (m : ℕ)
    (base : p ^ (k - 1) * k.factorial * m.factorial ≤ (p * (k - 1) + m).factorial) :
    p ^ (k - 1) * k.factorial * (m + 1).factorial < (p * (k - 1) + (m + 1)).factorial := by
  rw [Nat.factorial_succ, ← Nat.add_assoc, Nat.factorial_succ]
  calc
    _ = (m + 1) * (p ^ (k - 1) * k.factorial * m.factorial) := by ac_rfl
    _ ≤ (m + 1) * (p * (k - 1) + m).factorial := Nat.mul_le_mul_left _ base
    _ < _ := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.factorial_pos _)

/-- Sources: grp.permutations.involution-class-sizes and grp.permutations.order-three-class-sizes.
With no fixed points the part 3 comparison grows with k. The formal proof bounds the
factorial growth by a power of its smallest new factor. -/
private theorem growCycleCount (p k : ℕ) (hp : p = 2 ∨ p = 3) (hk : 2 ≤ k)
    (base : p ^ (k - 1) * k.factorial ≤ (p * (k - 1)).factorial) :
    p ^ k * (k + 1).factorial < (p * k).factorial := by
  have hlead : p * (k - 1) + 1 ≥ k + 1 := by rcases hp with rfl | rfl <;> omega
  have hp' : p < p * (k - 1) + 1 := by rcases hp with rfl | rfl <;> omega
  have bound : p * (k + 1) < (p * (k - 1) + 1) ^ p := by
    calc
      _ < (p * (k - 1) + 1) * (k + 1) := Nat.mul_lt_mul_of_pos_right hp' (by omega)
      _ ≤ (p * (k - 1) + 1) * (p * (k - 1) + 1) := Nat.mul_le_mul_left _ hlead
      _ ≤ _ := by
        rw [← pow_two]
        exact Nat.pow_le_pow_right (by omega) (by omega)
  calc
    _ = (p ^ (k - 1) * k.factorial) * (p * (k + 1)) := by
      conv_lhs => rw [show k = k - 1 + 1 by omega, pow_succ]
      rw [show k - 1 + 1 = k by omega, Nat.factorial_succ]
      ring
    _ ≤ (p * (k - 1)).factorial * (p * (k + 1)) := Nat.mul_le_mul_right _ base
    _ < (p * (k - 1)).factorial * (p * (k - 1) + 1) ^ p :=
      Nat.mul_lt_mul_of_pos_left bound (Nat.factorial_pos _)
    _ ≤ _ := by
      rw [show p * k = p * (k - 1) + p by rcases hp with rfl | rfl <;> omega]
      exact Nat.factorial_mul_pow_le_factorial

/-- Sources: grp.permutations.involution-class-sizes and grp.permutations.order-three-class-sizes.
Once the zero-fixed-point comparison is strict, it stays strict at that k. -/
private theorem growFromZero (p k : ℕ) (h : 2 ≤ p * (k - 1))
    (base : p ^ (k - 1) * k.factorial < (p * (k - 1)).factorial) (m : ℕ) :
    p ^ (k - 1) * k.factorial * m.factorial < (p * (k - 1) + m).factorial := by
  induction m with
  | zero => simpa
  | succ m ih => exact growFixedPoints p k h m ih.le

/-- Source: grp.permutations.involution-class-sizes, part 3.
The class-size comparison after cancelling the common numerator and cross-multiplying. -/
theorem involutionClassSizeComparison (n k : ℕ) (hk : 2 ≤ k) (hfit : 2 * k ≤ n) :
    compare (n - 2).factorial (2 ^ (k - 1) * k.factorial * (n - 2 * k).factorial) =
      if n = 6 ∧ k = 3 then .eq else if n = 4 ∧ k = 2 then .lt else .gt := by
  let m := n - 2 * k
  have hn : n - 2 = 2 * (k - 1) + m := by dsimp [m]; omega
  change compare _ (_ * m.factorial) = _
  rw [hn]
  have hbound : ∀ k ≥ 4, 2 ^ (k - 1) * k.factorial < (2 * (k - 1)).factorial := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      simpa only [Nat.add_sub_cancel] using growCycleCount 2 j (Or.inl rfl) (by omega) ih.le
  rcases (by omega : k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | h4
  · have hs : ∀ t, 2 ^ (2 - 1) * (2 : ℕ).factorial * (t + 1).factorial < (2 * (2 - 1) + (t + 1)).factorial := by
      intro t
      induction t with
      | zero => decide
      | succ t ih => exact growFixedPoints 2 2 (by decide) (t + 1) ih.le
    cases hm : m with
    | zero =>
      have : n = 4 := by dsimp [m] at hm; omega
      subst n
      decide
    | succ t =>
      have : n ≠ 4 := by dsimp [m] at hm; omega
      simpa [this] using Nat.compare_eq_gt.mpr (hs t)
  · have hs : ∀ t, 2 ^ (3 - 1) * (3 : ℕ).factorial * (t + 1).factorial < (2 * (3 - 1) + (t + 1)).factorial := by
      intro t
      induction t with
      | zero => decide
      | succ t ih => exact growFixedPoints 2 3 (by decide) (t + 1) ih.le
    cases hm : m with
    | zero => have : n = 6 := by dsimp [m] at hm; omega
              subst n
              decide
    | succ t =>
      have : n ≠ 6 := by dsimp [m] at hm; omega
      simpa [this] using Nat.compare_eq_gt.mpr (hs t)
  · have strict := growFromZero 2 k (by omega) (hbound k h4) m
    simpa [show k ≠ 2 by omega, show k ≠ 3 by omega] using Nat.compare_eq_gt.mpr strict

/-- Source: grp.permutations.order-three-class-sizes, part 3.
The class-size comparison in the same cancelled, cross-multiplied form. -/
theorem orderThreeClassSizeComparison (n k : ℕ) (hk : 2 ≤ k) (hfit : 3 * k ≤ n) :
    compare (n - 3).factorial (3 ^ (k - 1) * k.factorial * (n - 3 * k).factorial) =
      if n = 6 ∧ k = 2 then .eq else .gt := by
  let m := n - 3 * k
  have hn : n - 3 = 3 * (k - 1) + m := by dsimp [m]; omega
  change compare _ (_ * m.factorial) = _
  rw [hn]
  have hbound : ∀ k ≥ 3, 3 ^ (k - 1) * k.factorial < (3 * (k - 1)).factorial := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      simpa only [Nat.add_sub_cancel] using growCycleCount 3 j (Or.inr rfl) (by omega) ih.le
  rcases eq_or_lt_of_le hk with rfl | h3
  · have hs : ∀ t, 3 ^ (2 - 1) * (2 : ℕ).factorial * (t + 1).factorial < (3 * (2 - 1) + (t + 1)).factorial := by
      intro t
      induction t with
      | zero => decide
      | succ t ih => exact growFixedPoints 3 2 (by decide) (t + 1) ih.le
    cases hm : m with
    | zero => have : n = 6 := by dsimp [m] at hm; omega
              subst n
              decide
    | succ t =>
      have : n ≠ 6 := by dsimp [m] at hm; omega
      simpa [this] using Nat.compare_eq_gt.mpr (hs t)
  · have strict := growFromZero 3 k (by omega) (hbound k h3) m
    simpa [show k ≠ 2 by omega] using Nat.compare_eq_gt.mpr strict

/-- Sources: grp.permutations.involution-class-sizes and grp.permutations.order-three-class-sizes.
Part 2 at k = 1, expressed using the descending factorial of length p. -/
theorem singleCycleTypeCard (n p : ℕ) (hp : 2 ≤ p) (hfit : p ≤ n) :
    (Finset.univ.filter fun g : Perm (Fin n) => g.cycleType = {p}).card =
      n.descFactorial p / p := by
  have count := repeatedCycleTypeCardMul n p 1 hp (by decide) (by simpa using hfit)
  simp only [Multiset.replicate_one, pow_one, Nat.factorial_one, mul_one] at count
  rw [← Nat.factorial_mul_descFactorial hfit, mul_comm (n - p).factorial] at count
  rw [← Nat.mul_assoc] at count
  have eq := Nat.mul_right_cancel (Nat.factorial_pos (n - p)) count
  exact (Nat.div_eq_of_eq_mul_left (by omega) eq.symm).symm

/-- Source: grp.permutations.involution-class-sizes.
Parts 1 and 2, and the comparisons of part 3 in cancelled, cross-multiplied form. -/
theorem involutionClassSizes (n : ℕ) (hn : 2 ≤ n) :
    (∀ g : Perm (Fin n), orderOf g = 2 ↔
      ∃ k, 1 ≤ k ∧ 2 * k ≤ n ∧ g.cycleType = Multiset.replicate k 2) ∧
    (∀ k, 1 ≤ k → 2 * k ≤ n →
      (∃ g : Perm (Fin n), ∀ h : Perm (Fin n),
        IsConj g h ↔ h.cycleType = Multiset.replicate k 2) ∧
      (Finset.univ.filter fun g : Perm (Fin n) =>
        g.cycleType = Multiset.replicate k 2).card =
        n.factorial / (2 ^ k * k.factorial * (n - 2 * k).factorial)) ∧
    (Finset.univ.filter fun g : Perm (Fin n) => g.cycleType = {2}).card =
      n * (n - 1) / 2 ∧
    (∀ k, 2 ≤ k → 2 * k ≤ n →
      compare (n - 2).factorial (2 ^ (k - 1) * k.factorial * (n - 2 * k).factorial) =
        if n = 6 ∧ k = 3 then .eq else if n = 4 ∧ k = 2 then .lt else .gt) := by
  refine ⟨primeOrderCycleType n 2 (by decide), fun k hk hfit => ?_, ?_,
    involutionClassSizeComparison n⟩
  · exact ⟨repeatedCycleTypeClass n 2 k (by decide) hk hfit,
      repeatedCycleTypeCard n 2 k (by decide) hk hfit⟩
  · simpa [Nat.descFactorial_succ, mul_comm] using singleCycleTypeCard n 2 (by decide) hn

/-- Source: grp.permutations.order-three-class-sizes.
Parts 1 and 2, and the comparisons of part 3 in cancelled, cross-multiplied form. -/
theorem orderThreeClassSizes (n : ℕ) (hn : 3 ≤ n) :
    (∀ g : Perm (Fin n), orderOf g = 3 ↔
      ∃ k, 1 ≤ k ∧ 3 * k ≤ n ∧ g.cycleType = Multiset.replicate k 3) ∧
    (∀ g : Perm (Fin n), orderOf g = 3 → g ∈ alternatingGroup (Fin n)) ∧
    (∀ k, 1 ≤ k → 3 * k ≤ n →
      (∃ g : Perm (Fin n), ∀ h : Perm (Fin n),
        IsConj g h ↔ h.cycleType = Multiset.replicate k 3) ∧
      (Finset.univ.filter fun g : Perm (Fin n) =>
        g.cycleType = Multiset.replicate k 3).card =
        n.factorial / (3 ^ k * k.factorial * (n - 3 * k).factorial)) ∧
    (Finset.univ.filter fun g : Perm (Fin n) => g.cycleType = {3}).card =
      n * (n - 1) * (n - 2) / 3 ∧
    (∀ k, 2 ≤ k → 3 * k ≤ n →
      compare (n - 3).factorial (3 ^ (k - 1) * k.factorial * (n - 3 * k).factorial) =
        if n = 6 ∧ k = 2 then .eq else .gt) := by
  refine ⟨primeOrderCycleType n 3 (by decide), orderThreeMemAlternating,
    fun k hk hfit => ?_, ?_, orderThreeClassSizeComparison n⟩
  · exact ⟨repeatedCycleTypeClass n 3 k (by decide) hk hfit,
      repeatedCycleTypeCard n 3 k (by decide) hk hfit⟩
  · rw [singleCycleTypeCard n 3 (by decide) hn]
    congr 1
    rw [show 3 = 2 + 1 by decide, Nat.descFactorial_succ, show 2 = 1 + 1 by decide,
      Nat.descFactorial_succ]
    simp only [Nat.descFactorial_one]
    ring

/-- Source: grp.permutations.centraliser-of-an-in-sn.
Choose a three-cycle fixing i but moving g(i), using two swaps with a common point. -/
theorem eqOneOfCommutesWithThreeCycles {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 4 ≤ Fintype.card α) (g : Perm α)
    (hcomm : ∀ x : Perm α, x.IsThreeCycle → Commute g x) : g = 1 := by
  ext i
  change g i = i
  by_contra hji
  have existsOutside (s : Finset α) (hs : s.card ≤ 3) : ∃ t, t ∉ s := by
    by_contra h
    simp only [not_exists, not_not] at h
    have : Fintype.card α ≤ s.card := by
      rw [← Finset.card_univ]
      exact Finset.card_le_card fun t _ => h t
    omega
  obtain ⟨k, hk⟩ := existsOutside {i, g i} (Finset.card_le_two.trans (by decide))
  obtain ⟨l, hl⟩ := existsOutside {i, g i, k} (by
    calc
      _ ≤ ({g i, k} : Finset α).card + 1 := Finset.card_insert_le _ _
      _ ≤ 3 := by have := Finset.card_le_two (a := g i) (b := k); omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk hl
  let x := swap (g i) k * swap (g i) l
  have three : x.IsThreeCycle := isThreeCycle_swap_mul_swap_same (Ne.symm hk.2) (Ne.symm hl.2.1) (Ne.symm hl.2.2)
  have fixed : x i = i := by
    simp only [x, Perm.mul_apply, swap_apply_of_ne_of_ne (Ne.symm hji) (Ne.symm hl.1),
      swap_apply_of_ne_of_ne (Ne.symm hji) (Ne.symm hk.1)]
  have moved : x (g i) = l := by
    simp only [x, Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hl.2.1 hl.2.2]
  have equality := congrArg (fun y : Perm α => y i) (hcomm x three).eq
  change g (x i) = x (g i) at equality
  rw [fixed, moved] at equality
  exact hl.2.1 equality.symm

/-- Source: grp.permutations.centraliser-of-an-in-sn.
For cardinality at least four the centraliser of the alternating subgroup is trivial. -/
theorem centralizerAlternatingEqBot {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 4 ≤ Fintype.card α) :
    Subgroup.centralizer (alternatingGroup α : Set (Perm α)) = ⊥ := by
  apply le_antisymm _ bot_le
  intro g hg
  rw [Subgroup.mem_bot]
  apply eqOneOfCommutesWithThreeCycles hcard
  intro x hx
  exact (Subgroup.mem_centralizer_iff.mp hg x hx.mem_alternatingGroup).symm

/-- Source: grp.permutations.centraliser-of-an-in-sn.
For cardinality at least four the alternating group has trivial centre. -/
theorem centerAlternatingEqBot {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 4 ≤ Fintype.card α) : Subgroup.center (alternatingGroup α) = ⊥ := by
  apply le_antisymm _ bot_le
  intro g hg
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  apply eqOneOfCommutesWithThreeCycles hcard
  intro x hx
  exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hg ⟨x, hx.mem_alternatingGroup⟩).symm

/-- Source: grp.permutations.automorphisms-preserving-transpositions.
Two noncommuting swaps share an endpoint. -/
private theorem swapOverlap {α : Type*} [DecidableEq α] {a b u v : α}
    (h : ¬ Commute (swap a b) (swap u v)) :
    a = u ∨ a = v ∨ b = u ∨ b = v := by
  by_contra hn
  simp only [not_or] at hn
  apply h
  change swap a b * swap u v = swap u v * swap a b
  rw [mul_swap_eq_swap_mul, swap_apply_of_ne_of_ne (Ne.symm hn.1) (Ne.symm hn.2.2.1),
    swap_apply_of_ne_of_ne (Ne.symm hn.2.1) (Ne.symm hn.2.2.2)]

/-- Source: grp.permutations.automorphisms-preserving-transpositions.
Distinct swaps in a star do not commute. -/
private theorem starNoncommute {α : Type*} [DecidableEq α] {o i j : α}
    (hoi : o ≠ i) (hoj : o ≠ j) (hij : i ≠ j) :
    ¬ Commute (swap o i) (swap o j) := by
  intro hc
  have h := congrArg (fun x : Perm α => x i) hc.eq
  simp only [Perm.mul_apply, swap_apply_of_ne_of_ne (Ne.symm hoi) hij,
    swap_apply_right, swap_apply_left] at h
  exact hoj h

/-- Source: grp.permutations.automorphisms-preserving-transpositions.
Two noncommuting swaps can be written with their common endpoint first. -/
private theorem commonEndpoint {α : Type*} [DecidableEq α] {s t : Perm α}
    (hs : s.IsSwap) (ht : t.IsSwap) (h : ¬ Commute s t) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ s = swap a b ∧ t = swap a c := by
  obtain ⟨a, b, hab, rfl⟩ := hs
  obtain ⟨u, v, huv, rfl⟩ := ht
  rcases swapOverlap h with rfl | rfl | rfl | rfl
  · exact ⟨a, b, v, hab, huv, rfl, rfl⟩
  · exact ⟨a, b, u, hab, huv.symm, rfl, swap_comm _ _⟩
  · exact ⟨b, a, v, hab.symm, huv, swap_comm _ _, rfl⟩
  · exact ⟨b, a, u, hab.symm, huv.symm, swap_comm _ _, swap_comm _ _⟩

/-- Source: grp.permutations.automorphisms-preserving-transpositions.
Agreement on swaps implies agreement on the entire group. -/
private theorem agreeOnSwaps {α : Type*} [Fintype α] [DecidableEq α]
    (phi psi : MulAut (Perm α))
    (h : ∀ a b : α, a ≠ b → phi (swap a b) = psi (swap a b)) :
    ∀ x, phi x = psi x := by
  intro x
  have hx : x ∈ Subgroup.closure {g : Perm α | g.IsSwap} := by rw [closure_isSwap]; trivial
  apply MonoidHom.eqOn_closure (f := phi.toMonoidHom) (g := psi.toMonoidHom) _ hx
  rintro _ ⟨a, b, hab, rfl⟩
  exact h a b hab

/-- Source: grp.permutations.automorphisms-preserving-transpositions.
Rebuild the permutation of the points from the images of one star. To rule out a triangle,
the formal proof uses injectivity on the relation expressing its third edge by conjugation. -/
theorem preservingTranspositionsIsInner (n : ℕ) (phi : MulAut (Perm (Fin n)))
    (hphi : ∀ τ, τ.IsSwap → (phi τ).IsSwap) :
    ∃ σ : Perm (Fin n), ∀ x, phi x = σ * x * σ⁻¹ := by
  classical
  by_cases hn : 3 ≤ n
  · let o : Fin n := ⟨0, by omega⟩
    let i : Fin n := ⟨1, by omega⟩
    let j : Fin n := ⟨2, by omega⟩
    have hoi : o ≠ i := by
      intro h; exact (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val h)
    have hoj : o ≠ j := by
      intro h; exact (by decide : (0 : ℕ) ≠ 2) (congrArg Fin.val h)
    have hij : i ≠ j := by
      intro h; exact (by decide : (1 : ℕ) ≠ 2) (congrArg Fin.val h)
    have hncomm {x y : Fin n} (hx : o ≠ x) (hy : o ≠ y) (hxy : x ≠ y) :
        ¬ Commute (phi (swap o x)) (phi (swap o y)) := by
      intro h
      apply starNoncommute hx hy hxy
      apply phi.injective
      simpa only [map_mul] using h.eq
    obtain ⟨a, b, c, hab, hac, hi, hj⟩ := commonEndpoint
      (hphi _ ⟨o, i, hoi, rfl⟩) (hphi _ ⟨o, j, hoj, rfl⟩) (hncomm hoi hoj hij)
    have hbc : b ≠ c := by
      intro h
      exact hncomm hoi hoj hij (by rw [hi, hj, h])
    have star (x : Fin n) : ∃ y, (y = a ↔ x = o) ∧ phi (swap o x) = swap a y := by
      by_cases hxo : x = o
      · subst x
        exact ⟨a, by simp, by
          rw [swap_eq_one_iff.mpr rfl, swap_eq_one_iff.mpr rfl, map_one]⟩
      by_cases hxi : x = i
      · subst x
        exact ⟨b, by simp [hab.symm, hoi.symm], hi⟩
      by_cases hxj : x = j
      · subst x
        exact ⟨c, by simp [hac.symm, hoj.symm], hj⟩
      obtain ⟨u, v, huv, hswap⟩ := hphi _ ⟨o, x, (Ne.symm hxo), rfl⟩
      by_cases hau : a = u
      · subst u
        exact ⟨v, by simp [huv.symm, hxo], hswap⟩
      by_cases hav : a = v
      · subst v
        exact ⟨u, by simp [huv, hxo], hswap.trans (swap_comm _ _)⟩
      have hb : a = u ∨ a = v ∨ b = u ∨ b = v := swapOverlap (by simpa only [hi, hswap] using hncomm hoi (Ne.symm hxo) (Ne.symm hxi))
      have hc : a = u ∨ a = v ∨ c = u ∨ c = v := swapOverlap (by simpa only [hj, hswap] using hncomm hoj (Ne.symm hxo) (Ne.symm hxj))
      simp only [hau, hav, false_or] at hb hc
      have triangle : swap u v = swap c b := by
        rcases hb with hb | hb <;> rcases hc with hc | hc
        · exact (hbc (hb.trans hc.symm)).elim
        · rw [← hb, ← hc, swap_comm]
        · rw [← hb, ← hc]
        · exact (hbc (hb.trans hc.symm)).elim
      have htriangle : phi (swap o x) = swap c b := hswap.trans triangle
      have hthird : phi (swap j i) = swap c b := by
        rw [← swap_mul_swap_mul_swap hoi.symm hij, swap_comm i o, map_mul, map_mul, hi, hj,
          swap_comm a b, swap_mul_swap_mul_swap hab.symm hbc]
      have h := congrArg (fun p : Perm (Fin n) => p o) (phi.injective (htriangle.trans hthird.symm))
      simp only [swap_apply_left, swap_apply_of_ne_of_ne hoj hoi] at h
      exact (hxo h).elim
    choose f hf hswap using star
    have hinj : Function.Injective f := by
      intro x y heq
      have h := congrArg (fun p : Perm (Fin n) => p o)
        (phi.injective ((hswap x).trans ((congrArg (swap a) heq).trans (hswap y).symm)))
      simpa only [swap_apply_left] using h
    let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
    have hσo : σ o = a := (hf o).mpr rfl
    have hstar (x : Fin n) : phi (swap o x) = MulAut.conj σ (swap o x) := by
      change phi (swap o x) = σ * swap o x * σ⁻¹
      rw [← swap_apply_apply, hσo]
      exact hswap x
    refine ⟨σ, agreeOnSwaps phi (MulAut.conj σ) ?_⟩
    intro x y hxy
    by_cases hox : o = x
    · subst x; exact hstar y
    by_cases hoy : o = y
    · subst y; rw [swap_comm x o]; exact hstar x
    rw [swap_comm x y, ← swap_mul_swap_mul_swap (Ne.symm hox) hxy, swap_comm x o,
      map_mul, map_mul, map_mul, map_mul, hstar x, hstar y]
  · refine ⟨1, fun x => ?_⟩
    suffices h : phi x = (MulAut.conj 1) x by exact h
    apply agreeOnSwaps phi (MulAut.conj 1) _ x
    intro a b hab
    obtain ⟨u, v, huv, h⟩ := hphi _ ⟨a, b, hab, rfl⟩
    change phi (swap a b) = 1 * swap a b * 1⁻¹
    rw [h, one_mul, inv_one, mul_one]
    have hpair (t : Fin n) : t = a ∨ t = b := by
      have ab : a.val ≠ b.val := fun h => hab (Fin.ext h)
      have ht : t.val = a.val ∨ t.val = b.val := by omega
      exact ht.imp Fin.ext Fin.ext
    rcases hpair u with rfl | rfl <;> rcases hpair v with rfl | rfl
    · exact (huv rfl).elim
    · rfl
    · exact swap_comm _ _
    · exact (huv rfl).elim

/-- Source: grp.permutations.automorphisms-preserving-transpositions.
On a type of size at least three, a permutation commuting with the swaps is the identity. -/
private theorem eqOneOfCommutesWithSwaps {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 3 ≤ Fintype.card α) (g : Perm α)
    (hcomm : ∀ i j : α, Commute g (swap i j)) : g = 1 := by
  ext i
  change g i = i
  by_contra hji
  have hex : ∃ k : α, k ∉ ({i, g i} : Finset α) := by
    by_contra h
    simp only [not_exists, not_not] at h
    have hc : Fintype.card α ≤ ({i, g i} : Finset α).card := by
      rw [← Finset.card_univ]
      exact Finset.card_le_card fun t _ => h t
    have := Finset.card_le_two (a := i) (b := g i)
    omega
  obtain ⟨k, hk⟩ := hex
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  have heq := congrArg (fun p : Perm α => p i) (hcomm i k).eq
  simp only [Perm.mul_apply, swap_apply_left,
    swap_apply_of_ne_of_ne hji (Ne.symm hk.2)] at heq
  exact hk.1 (g.injective heq)

/-- Source: grp.permutations.automorphisms-preserving-transpositions.
For n at least three, the permutation inducing the automorphism is unique. -/
theorem preservingTranspositionsIsUniquelyInner (n : ℕ) (hn : 3 ≤ n)
    (phi : MulAut (Perm (Fin n))) (hphi : ∀ τ, τ.IsSwap → (phi τ).IsSwap) :
    ∃! σ : Perm (Fin n), ∀ x, phi x = σ * x * σ⁻¹ := by
  obtain ⟨σ, hσ⟩ := preservingTranspositionsIsInner n phi hphi
  refine ⟨σ, hσ, fun τ hτ => ?_⟩
  have h : σ⁻¹ * τ = 1 := by
    apply eqOneOfCommutesWithSwaps (by simpa using hn)
    intro i j
    have eq := (hσ (swap i j)).symm.trans (hτ (swap i j))
    calc
      (σ⁻¹ * τ) * swap i j = σ⁻¹ * (τ * swap i j * τ⁻¹) * τ := by group
      _ = σ⁻¹ * (σ * swap i j * σ⁻¹) * τ := by rw [← eq]
      _ = swap i j * (σ⁻¹ * τ) := by group
  calc
    τ = σ * (σ⁻¹ * τ) := by group
    _ = σ := by rw [h, mul_one]

/-- Source: grp.permutations.centraliser-of-an-in-sn.
The moved-point argument and both consequences for cardinality at least four. -/
theorem alternatingCentralizer (α : Type*) [Fintype α] [DecidableEq α]
    (hcard : 4 ≤ Fintype.card α) :
    (∀ g : Perm α, (∀ x : Perm α, x.IsThreeCycle → Commute g x) → g = 1) ∧
    Subgroup.centralizer (alternatingGroup α : Set (Perm α)) = ⊥ ∧
    Subgroup.center (alternatingGroup α) = ⊥ :=
  ⟨fun g => eqOneOfCommutesWithThreeCycles hcard g, centralizerAlternatingEqBot hcard,
    centerAlternatingEqBot hcard⟩

/-- Source: grp.permutations.aut-of-sn, part 1.
The image of a conjugacy class has the same size, using Mathlib's description by cycle type. -/
private theorem automorphismPreservesCycleTypeClassCard {n : ℕ}
    (phi : MulAut (Perm (Fin n))) (g : Perm (Fin n)) :
    (Finset.univ.filter fun x : Perm (Fin n) => x.cycleType = g.cycleType).card =
    (Finset.univ.filter fun x : Perm (Fin n) => x.cycleType = (phi g).cycleType).card := by
  let source := Finset.univ.filter fun x : Perm (Fin n) => x.cycleType = g.cycleType
  let target := Finset.univ.filter fun x : Perm (Fin n) => x.cycleType = (phi g).cycleType
  change source.card = target.card
  rw [← Fintype.card_coe source, ← Fintype.card_coe target]
  apply Fintype.card_congr
  apply phi.toEquiv.subtypeEquiv
  intro x
  simp only [source, target, Finset.mem_filter, Finset.mem_univ, true_and,
    ← isConj_iff_cycleType_eq, MulEquiv.toEquiv_eq_coe]
  constructor
  · exact phi.toMonoidHom.map_isConj
  · intro h
    have pulled := phi.symm.toMonoidHom.map_isConj h
    change IsConj (phi.symm (phi x)) (phi.symm (phi g)) at pulled
    simpa only [MulEquiv.symm_apply_apply] using pulled

/-- Source: grp.permutations.aut-of-sn, part 1.
When n is different from 6 the class of transpositions is preserved, so all automorphisms
of the symmetric group are conjugations. This includes the empty permutation type. -/
theorem symmetricAutomorphismsInner (n : ℕ) (hn : n ≠ 6) (phi : MulAut (Perm (Fin n))) :
    ∃ σ : Perm (Fin n), ∀ g, phi g = σ * g * σ⁻¹ := by
  apply preservingTranspositionsIsInner n phi
  intro g hg
  have two : Nat.Prime 2 := by decide
  obtain ⟨k, hk, hfit, shape⟩ := (primeOrderCycleType n 2 two (phi g)).mp
    ((phi.orderOf_eq g).trans hg.orderOf)
  have oldShape : g.cycleType = Multiset.replicate 1 2 :=
    isSwap_iff_cycleType.mp hg
  have cardEq := automorphismPreservesCycleTypeClassCard phi g
  rw [oldShape, shape] at cardEq
  have oldCount := repeatedCycleTypeCardMul n 2 1 (by decide) (by decide) (by omega)
  have newCount := repeatedCycleTypeCardMul n 2 k (by decide) hk hfit
  rw [← cardEq, ← oldCount] at newCount
  have pos : 0 < (Finset.univ.filter fun x : Perm (Fin n) =>
      x.cycleType = Multiset.replicate 1 2).card :=
    Finset.card_pos.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, oldShape⟩⟩
  have denominator := Nat.mul_left_cancel pos newCount
  have one : k = 1 := by
    by_contra h
    have hexp : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = k - 1 + 1 by omega, pow_succ']
    have normalized : 2 * (2 ^ (k - 1) * k.factorial * (n - 2 * k).factorial) =
        2 * (n - 2).factorial := by
      simpa only [hexp, Nat.mul_assoc, pow_one, Nat.factorial_one, mul_one] using denominator
    have eq := Nat.mul_left_cancel (by decide : 0 < 2) normalized
    have comparison := involutionClassSizeComparison n k (by omega) hfit
    rw [Nat.compare_eq_eq.mpr eq.symm, ite_eq_right (by simp [hn])] at comparison
    split at comparison <;> contradiction
  subst k
  exact isSwap_iff_cycleType.mpr shape

/-- Source: grp.permutations.aut-of-an, part 1.
Conjugation on the alternating group defines an injective homomorphism in degrees at least four. -/
theorem alternatingConjugationInjective (n : ℕ) (hn : 4 ≤ n) :
    Function.Injective
      (MulAut.conjNormal (H := alternatingGroup (Fin n)) :
        Perm (Fin n) →* MulAut (alternatingGroup (Fin n))) := by
  intro s t hst
  have h : s⁻¹ * t = 1 := by
    apply eqOneOfCommutesWithThreeCycles (by simpa using hn)
    intro x hx
    let a : alternatingGroup (Fin n) := ⟨x, hx.mem_alternatingGroup⟩
    have eq := congrArg (fun f : MulAut (alternatingGroup (Fin n)) =>
      (f a : Perm (Fin n))) hst
    change s * x * s⁻¹ = t * x * t⁻¹ at eq
    calc
      (s⁻¹ * t) * x = s⁻¹ * (t * x * t⁻¹) * t := by group
      _ = s⁻¹ * (s * x * s⁻¹) * t := by rw [← eq]
      _ = x * (s⁻¹ * t) := by group
  calc
    s = s * (s⁻¹ * t) := by rw [h, mul_one]
    _ = t := by group

end Arche.Lessons.Permutations.AutOfSn
