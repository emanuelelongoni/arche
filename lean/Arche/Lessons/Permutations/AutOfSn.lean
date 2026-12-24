import Mathlib
import Arche.Lessons.Homomorphisms.Automorphisms
import Arche.Lessons.Permutations.Conjugacy

namespace Arche.Lessons.Permutations.AutOfSn

open Equiv Equiv.Perm
open scoped Nat

/-- Sources: grp.permutations.involution-class-sizes and grp.permutations.order-three-class-sizes.
The prime-order classification in part 1, using Mathlib's cycle type without fixed points. -/
theorem primeOrderCycleType (n p : ℕ) (hp : p.Prime) (g : Perm (Fin n)) :
    orderOf g = p ↔ ∃ k, 1 ≤ k ∧ p * k ≤ n ∧ g.cycleType = Multiset.replicate k p := by
  constructor
  · intro order
    have hlcm := g.lcm_cycleType.trans order
    have nonempty : 1 ≤ g.cycleType.card := by
      by_contra! h
      have empty := Multiset.card_eq_zero.mp (show g.cycleType.card = 0 by omega)
      rw [empty, Multiset.lcm_zero] at hlcm
      exact hp.ne_one hlcm.symm
    have hk : g.cycleType = Multiset.replicate g.cycleType.card p := by
      apply Multiset.eq_replicate_card.mpr
      intro a ha
      have dvd := Multiset.dvd_lcm ha
      rw [hlcm] at dvd
      exact (hp.eq_one_or_self_of_dvd a dvd).resolve_left (one_lt_of_mem_cycleType ha).ne'
    have size := g.sum_cycleType_le
    rw [hk, Multiset.sum_replicate, nsmul_eq_mul, Fintype.card_fin, mul_comm] at size
    exact ⟨_, nonempty, size, hk⟩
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
An order-three permutation is even because every cycle factor has sign +1. -/
theorem orderThreeMemAlternating {n : ℕ} (g : Perm (Fin n)) (hg : orderOf g = 3) :
    g ∈ alternatingGroup (Fin n) := by
  obtain ⟨k, _, _, shape⟩ := (primeOrderCycleType n 3 Nat.prime_three g).mp hg
  rw [mem_alternatingGroup, sign_of_cycleType', shape, Multiset.map_replicate,
    Multiset.prod_replicate, show -(-1 : ℤˣ) ^ 3 = 1 by decide, one_pow]

/-- Cardinality of the cycle type with k nontrivial cycles, all of length p. -/
def classSize (n p k : ℕ) :=
  (Finset.univ.filter fun g : Perm (Fin n) => g.cycleType = Multiset.replicate k p).card

private theorem scaleCompare (a b c : ℕ) (hc : 0 < c) :
    compare (a * c) (b * c) = compare a b := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [Nat.compare_eq_lt.mpr h, Nat.compare_eq_lt.mpr (Nat.mul_lt_mul_of_pos_right h hc)]
  · simp
  · rw [Nat.compare_eq_gt.mpr h, Nat.compare_eq_gt.mpr (Nat.mul_lt_mul_of_pos_right h hc)]

-- quotient: equate both products to n!, then cancel p and compare on a common scale.
private theorem classSizeQuotient (n p k : ℕ) (hp : 2 ≤ p) (hn : p ≤ n)
    (hk : 2 ≤ k) (fit : p * k ≤ n) :
    compare (classSize n p k) (classSize n p 1) =
      compare (n - p).factorial (p ^ (k - 1) * k.factorial * (n - p * k).factorial) := by
  let d := p ^ (k - 1) * k.factorial * (n - p * k).factorial
  have single : classSize n p 1 * (p * (n - p).factorial) = n.factorial := by
    simpa only [classSize, pow_one, Nat.factorial_one, mul_one] using
      repeatedCycleTypeCardMul n p 1 hp le_rfl (by simpa using hn)
  have pos : 0 < classSize n p 1 :=
    Nat.pos_of_mul_pos_right (single.symm ▸ Nat.factorial_pos n)
  have power : p ^ k = p * p ^ (k - 1) := by
    conv_lhs => rw [show k = k - 1 + 1 by omega, pow_succ']
  have cross : classSize n p k * d = classSize n p 1 * (n - p).factorial := by
    apply Nat.mul_left_cancel (show 0 < p by omega)
    have eq := (repeatedCycleTypeCardMul n p k hp (by omega) fit).trans single.symm
    rw [power] at eq
    unfold d
    unfold classSize at *
    convert eq using 1 <;> ring
  rw [← scaleCompare (classSize n p k) _ d (by unfold d; positivity), cross,
    mul_comm (classSize n p 1), mul_comm (classSize n p 1), scaleCompare _ _ _ pos]

-- Compare consecutive quotients by cross multiplication. If the numerator
-- grows by a larger factor than the denominator, the quotient strictly grows.
private theorem ratioGrowth {n d a b : ℕ} (hn : 0 < n) (hd : 0 < d) (lt : b < a) :
    n * (b * d) < a * n * d := by
  rw [mul_left_comm n b d, mul_assoc a n d]
  exact Nat.mul_lt_mul_of_pos_right lt (Nat.mul_pos hn hd)

private theorem nextAboveOne {n d n' d' : ℕ} (growth : n * d' < n' * d) (base : d ≤ n) :
    d' < n' := by
  by_contra! h
  exact growth.not_ge (by rw [mul_comm n' d]; exact Nat.mul_le_mul base h)

/-- Sources: grp.permutations.involution-class-sizes and grp.permutations.order-three-class-sizes.
more-fixed-points: strict growth in m, even when the starting quotient is below one. -/
private theorem fixedPointRatioGrowth (p k : ℕ) (h : 2 ≤ p * (k - 1)) (m : ℕ) :
    (p * (k - 1) + m).factorial * (p ^ (k - 1) * k.factorial * (m + 1).factorial) <
      (p * (k - 1) + (m + 1)).factorial * (p ^ (k - 1) * k.factorial * m.factorial) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (by intro e; rw [e, zero_mul] at h; omega)
  rw [Nat.factorial_succ, ← Nat.add_assoc, Nat.factorial_succ,
    mul_left_comm (p ^ (k - 1) * k.factorial) (m + 1)]
  exact ratioGrowth (Nat.factorial_pos _) (Nat.mul_pos
    (Nat.mul_pos (pow_pos hp _) (Nat.factorial_pos _)) (Nat.factorial_pos _)) (by omega)

private theorem growFixedPoints (p k : ℕ) (h : 2 ≤ p * (k - 1)) (m : ℕ)
    (base : p ^ (k - 1) * k.factorial * m.factorial ≤ (p * (k - 1) + m).factorial) :
    p ^ (k - 1) * k.factorial * (m + 1).factorial < (p * (k - 1) + (m + 1)).factorial :=
  nextAboveOne (fixedPointRatioGrowth p k h m) base

/-- Sources: grp.permutations.involution-class-sizes and grp.permutations.order-three-class-sizes.
more-cycles: strict growth in k at m = 0, including the first step from k = 2. -/
private theorem cycleCountRatioGrowth (p k : ℕ) (hp : p = 2 ∨ p = 3) (hk : 2 ≤ k) :
    (p * (k - 1)).factorial * (p ^ k * (k + 1).factorial) <
      (p * k).factorial * (p ^ (k - 1) * k.factorial) := by
  have factors : ∃ a, p * (k + 1) < a ∧
      (p * k).factorial = a * (p * (k - 1)).factorial := by
    rcases hp with rfl | rfl
    · refine ⟨2 * k * (2 * k - 1), ?_, ?_⟩
      · have gap : 4 ≤ 2 * k * (k - 1) :=
          Nat.mul_le_mul (show 4 ≤ 2 * k by omega) (show 1 ≤ k - 1 by omega)
        rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega]
        nlinarith
      · conv_lhs =>
          rw [show 2 * k = 2 * (k - 1) + 1 + 1 by omega,
            Nat.factorial_succ, Nat.factorial_succ]
        rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega,
          show 2 * (k - 1) + 1 + 1 = 2 * k by omega]
        ac_rfl
    · refine ⟨3 * k * (3 * k - 1) * (3 * k - 2), ?_, ?_⟩
      · have bound : 20 ≤ (3 * k - 1) * (3 * k - 2) :=
          Nat.mul_le_mul (show 5 ≤ 3 * k - 1 by omega) (show 4 ≤ 3 * k - 2 by omega)
        rw [mul_assoc (3 * k)]
        exact lt_of_lt_of_le (by omega : 3 * (k + 1) < 3 * k * 20)
          (Nat.mul_le_mul_left _ bound)
      · conv_lhs =>
          rw [show 3 * k = 3 * (k - 1) + 1 + 1 + 1 by omega,
            Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
        rw [show 3 * (k - 1) + 1 + 1 + 1 = 3 * k by omega,
          show 3 * (k - 1) + 1 + 1 = 3 * k - 1 by omega,
          show 3 * (k - 1) + 1 = 3 * k - 2 by omega]
        ac_rfl
  obtain ⟨a, larger, expansion⟩ := factors
  have denom : p ^ k * (k + 1).factorial = p * (k + 1) * (p ^ (k - 1) * k.factorial) := by
    rw [Nat.factorial_succ]
    conv_lhs => lhs; rw [show k = k - 1 + 1 by omega, pow_succ']
    ring
  rw [expansion, denom]
  exact ratioGrowth (Nat.factorial_pos _) (Nat.mul_pos
    (pow_pos (by omega : 0 < p) _) (Nat.factorial_pos _)) larger

private theorem growCycleCount (p k : ℕ) (hp : p = 2 ∨ p = 3) (hk : 2 ≤ k)
    (base : p ^ (k - 1) * k.factorial ≤ (p * (k - 1)).factorial) :
    p ^ k * (k + 1).factorial < (p * k).factorial :=
  nextAboveOne (cycleCountRatioGrowth p k hp hk) base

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
  -- more-cycles: R(2, 0) = 1/2 and R(3, 0) = 1.
  have half : (2 : ℕ).factorial * 2 = 2 * (2 : ℕ).factorial := by decide
  have below : (2 : ℕ).factorial < 2 * (2 : ℕ).factorial := by
    rw [← half]
    decide
  have tie : 2 ^ (3 - 1) * (3 : ℕ).factorial = (2 * (3 - 1) : ℕ).factorial := by decide
  have hbound : ∀ k ≥ 4, 2 ^ (k - 1) * k.factorial < (2 * (k - 1)).factorial := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact growCycleCount 2 3 (Or.inl rfl) (by decide) tie.le
    | succ j hj ih =>
      simpa only [Nat.add_sub_cancel] using growCycleCount 2 j (Or.inl rfl) (by omega) ih.le
  -- cases: k = 2, k = 3, k ≥ 4.
  rcases (by omega : k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | h4
  · have hs : ∀ t, 2 ^ (2 - 1) * (2 : ℕ).factorial * (t + 1).factorial < (2 * (2 - 1) + (t + 1)).factorial := by
      intro t
      induction t with
      | zero =>
        have ratio : 2 * (3 : ℕ).factorial = 3 * (2 * (2 : ℕ).factorial) := by decide
        change 2 * (2 : ℕ).factorial < (3 : ℕ).factorial
        omega
      | succ t ih => exact growFixedPoints 2 2 (by decide) (t + 1) ih.le
    cases hm : m with
    | zero =>
      have : n = 4 := by dsimp [m] at hm; omega
      subst n
      exact Nat.compare_eq_lt.mpr below
    | succ t =>
      have : n ≠ 4 := by dsimp [m] at hm; omega
      simpa [this] using Nat.compare_eq_gt.mpr (hs t)
  · have hs : ∀ t, 2 ^ (3 - 1) * (3 : ℕ).factorial * (t + 1).factorial < (2 * (3 - 1) + (t + 1)).factorial := by
      intro t
      induction t with
      | zero => exact growFixedPoints 2 3 (by decide) 0 (by simpa using tie.le)
      | succ t ih => exact growFixedPoints 2 3 (by decide) (t + 1) ih.le
    cases hm : m with
    | zero => have : n = 6 := by dsimp [m] at hm; omega
              subst n
              exact Nat.compare_eq_eq.mpr tie.symm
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
  -- more-cycles: Q(2, 0) = 1.
  have tie : 3 ^ (2 - 1) * (2 : ℕ).factorial = (3 * (2 - 1) : ℕ).factorial := by decide
  have hbound : ∀ k ≥ 3, 3 ^ (k - 1) * k.factorial < (3 * (k - 1)).factorial := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact growCycleCount 3 2 (Or.inr rfl) (by decide) tie.le
    | succ j hj ih =>
      simpa only [Nat.add_sub_cancel] using growCycleCount 3 j (Or.inr rfl) (by omega) ih.le
  -- cases: k = 2, k ≥ 3.
  rcases eq_or_lt_of_le hk with rfl | h3
  · have hs : ∀ t, 3 ^ (2 - 1) * (2 : ℕ).factorial * (t + 1).factorial < (3 * (2 - 1) + (t + 1)).factorial := by
      intro t
      induction t with
      | zero => exact growFixedPoints 3 2 (by decide) 0 (by simpa using tie.le)
      | succ t ih => exact growFixedPoints 3 2 (by decide) (t + 1) ih.le
    cases hm : m with
    | zero => have : n = 6 := by dsimp [m] at hm; omega
              subst n
              exact Nat.compare_eq_eq.mpr tie.symm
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
Proof by comparing the two counts, including the actual class sizes. -/
theorem involutionCompareCounts (n : ℕ) (hn : 2 ≤ n) :
    ((∀ g : Perm (Fin n), orderOf g = 2 ↔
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
        if n = 6 ∧ k = 3 then .eq else if n = 4 ∧ k = 2 then .lt else .gt)) ∧
    (∀ k, 2 ≤ k → 2 * k ≤ n →
      compare (classSize n 2 k) (classSize n 2 1) =
        if n = 6 ∧ k = 3 then .eq else if n = 4 ∧ k = 2 then .lt else .gt) ∧
    (classSize 6 2 3 = 15 ∧ classSize 6 2 1 = 15) ∧
    (classSize 4 2 2 = 3 ∧ classSize 4 2 1 = 6) := by
  -- order-two
  have orders := primeOrderCycleType n 2 Nat.prime_two
  -- one-class
  have classes := fun k => repeatedCycleTypeClass n 2 k (by decide)
  -- count
  have counts := fun k => repeatedCycleTypeCard n 2 k (by decide)
  have one : (Finset.univ.filter fun g : Perm (Fin n) => g.cycleType = {2}).card =
      n * (n - 1) / 2 := by
    simpa [Nat.descFactorial_succ, mul_comm] using singleCycleTypeCard n 2 (by decide) hn
  -- quotient
  have quotient := fun k => classSizeQuotient n 2 k (by decide) hn
  -- more-fixed-points: growFixedPoints propagates the comparison in m.
  -- more-cycles: growCycleCount uses the exact factorial factors at m = 0.
  -- cases: apply both steps in the cancelled comparison and transfer to counts.
  have cancelled := involutionClassSizeComparison n
  have actual := fun k hk fit => (quotient k hk fit).trans (cancelled k hk fit)
  refine ⟨⟨orders, fun k hk fit => ⟨classes k hk fit, counts k hk fit⟩,
    one, cancelled⟩, actual, ?_, ?_⟩
  · rw [show classSize 6 2 3 = _ from repeatedCycleTypeCard 6 2 3 (by decide) (by decide) (by decide),
      show classSize 6 2 1 = _ from repeatedCycleTypeCard 6 2 1 (by decide) (by decide) (by decide)]
    decide
  · rw [show classSize 4 2 2 = _ from repeatedCycleTypeCard 4 2 2 (by decide) (by decide) (by decide),
      show classSize 4 2 1 = _ from repeatedCycleTypeCard 4 2 1 (by decide) (by decide) (by decide)]
    decide

/-- Statement projection retaining the cancelled comparison. -/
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
        if n = 6 ∧ k = 3 then .eq else if n = 4 ∧ k = 2 then .lt else .gt) :=
  (involutionCompareCounts n hn).1

/-- Source: grp.permutations.order-three-class-sizes.
Proof by comparing the two counts, including the actual class sizes. -/
theorem orderThreeCompareCounts (n : ℕ) (hn : 3 ≤ n) :
    ((∀ g : Perm (Fin n), orderOf g = 3 ↔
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
        if n = 6 ∧ k = 2 then .eq else .gt)) ∧
    (∀ k, 2 ≤ k → 3 * k ≤ n →
      compare (classSize n 3 k) (classSize n 3 1) =
        if n = 6 ∧ k = 2 then .eq else .gt) ∧
    (classSize 6 3 2 = 40 ∧ classSize 6 3 1 = 40) ∧
    (n ≤ 5 → ∀ g : Perm (Fin n), orderOf g = 3 → g.cycleType = {3}) := by
  -- order-three
  have orders := primeOrderCycleType n 3 Nat.prime_three
  -- one-class
  have classes := fun k => repeatedCycleTypeClass n 3 k (by decide)
  -- even
  have parity := @orderThreeMemAlternating n
  -- count
  have counts := fun k => repeatedCycleTypeCard n 3 k (by decide)
  have one : (Finset.univ.filter fun g : Perm (Fin n) => g.cycleType = {3}).card =
      n * (n - 1) * (n - 2) / 3 := by
    rw [singleCycleTypeCard n 3 (by decide) hn]
    congr 1
    rw [show 3 = 2 + 1 by decide, Nat.descFactorial_succ, show 2 = 1 + 1 by decide,
      Nat.descFactorial_succ]
    simp only [Nat.descFactorial_one]
    ring
  -- quotient
  have quotient := fun k => classSizeQuotient n 3 k (by decide) hn
  -- more-fixed-points: growFixedPoints propagates the comparison in m.
  -- more-cycles: growCycleCount uses the exact factorial factors at m = 0.
  -- cases: apply both steps in the cancelled comparison and transfer to counts.
  have cancelled := orderThreeClassSizeComparison n
  have actual := fun k hk fit => (quotient k hk fit).trans (cancelled k hk fit)
  -- small-degrees
  have small : n ≤ 5 → ∀ g : Perm (Fin n), orderOf g = 3 → g.cycleType = {3} := by
    intro low g hg
    obtain ⟨j, hj, fit, shape⟩ := (orders g).mp hg
    rw [show j = 1 by omega, Multiset.replicate_one] at shape
    exact shape
  refine ⟨⟨orders, parity, fun k hk fit => ⟨classes k hk fit, counts k hk fit⟩,
    one, cancelled⟩, actual, ?_, small⟩
  · rw [show classSize 6 3 2 = _ from repeatedCycleTypeCard 6 3 2 (by decide) (by decide) (by decide),
      show classSize 6 3 1 = _ from repeatedCycleTypeCard 6 3 1 (by decide) (by decide) (by decide)]
    decide

/-- Statement projection retaining the cancelled comparison. -/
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
        if n = 6 ∧ k = 2 then .eq else .gt) :=
  (orderThreeCompareCounts n hn).1

/-- Source: grp.permutations.centraliser-of-an-in-sn.
four-points: take a moved point and two points outside it and its image. -/
private theorem fourPoints {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 4 ≤ Fintype.card α) (g : Perm α) (hg : g ≠ 1) :
    ∃ i j k l, g i = j ∧ j ≠ i ∧ k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧ l ≠ k := by
  obtain ⟨i, hi⟩ : ∃ i, g i ≠ i := by
    by_contra! h
    exact hg (Equiv.ext h)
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
  exact ⟨i, g i, k, l, rfl, hi, hk.1, hk.2, hl⟩

-- three-cycle (core): x = (j k l), so the two products disagree at i.
theorem eqOneOfCommutesWithThreeCycles {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 4 ≤ Fintype.card α) (g : Perm α)
    (hcomm : ∀ x : Perm α, x.IsThreeCycle → Commute g x) : g = 1 := by
  by_contra hg
  obtain ⟨i, j, k, l, hij, hji, hki, hkj, hli, hlj, hlk⟩ := fourPoints hcard g hg
  let x := swap j l * swap j k
  have three : x.IsThreeCycle :=
    isThreeCycle_swap_mul_swap_same hlj.symm hkj.symm hlk
  have action : x j = k ∧ x k = l ∧ x l = j ∧ x i = i := by
    simp only [x, Perm.mul_apply, swap_apply_left, swap_apply_right,
      swap_apply_of_ne_of_ne hkj hlk.symm, swap_apply_of_ne_of_ne hlj hlk,
      swap_apply_of_ne_of_ne hji.symm hki.symm, swap_apply_of_ne_of_ne hji.symm hli.symm,
      and_self]
  have gx : (g * x) i = j := by rw [Perm.mul_apply, action.2.2.2, hij]
  have xg : (x * g) i = k := by rw [Perm.mul_apply, hij, action.1]
  rw [(hcomm x three).eq, xg] at gx
  exact hkj gx

/-- Source: grp.permutations.centraliser-of-an-in-sn.
centraliser: the centraliser of the alternating subgroup is trivial. -/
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
centre: the alternating group has trivial centre. -/
theorem centerAlternatingEqBot {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 4 ≤ Fintype.card α) : Subgroup.center (alternatingGroup α) = ⊥ := by
  apply le_antisymm _ bot_le
  intro g hg
  rw [Subgroup.mem_bot]
  -- g already lies in A. Its underlying permutation also lies in C(A).
  have hc : (g : Perm α) ∈ Subgroup.centralizer (alternatingGroup α : Set (Perm α)) := by
    apply Subgroup.mem_centralizer_iff.mpr
    intro x hx
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hg ⟨x, hx⟩)
  rw [centralizerAlternatingEqBot hcard, Subgroup.mem_bot] at hc
  exact Subtype.ext hc

-- small-degrees: the identity is fixed, so the sole remaining element is fixed too.
theorem smallDegreeIdentity {n : ℕ} (hn : n < 3) (phi : MulAut (Perm (Fin n))) :
    phi = MulAut.conj 1 := by
  apply MulEquiv.ext
  intro g
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
  · exact Subsingleton.elim _ _
  · exact Subsingleton.elim _ _
  have cases₂ : ∀ x : Perm (Fin 2), x = 1 ∨ x = swap 0 1 := by decide
  rcases cases₂ g with rfl | rfl
  · simp
  rcases cases₂ (phi (swap 0 1)) with h | h
  · exact (swap_eq_one_iff.mp (phi.injective (h.trans (map_one phi).symm)) |>
      (by decide : (0 : Fin 2) ≠ 1)).elim
  · simpa using h

-- order-detects-overlap: (a b)(a c) = (a c b).
private theorem sharedOrder {α : Type*} [Fintype α] [DecidableEq α] {a b c : α}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    orderOf (swap a b * swap a c) = 3 :=
  (isThreeCycle_swap_mul_swap_same ab ac bc).orderOf

theorem disjointOrder {α : Type*} [Fintype α] [DecidableEq α] {a b u v : α}
    (ab : a ≠ b) (au : a ≠ u) (av : a ≠ v) (bu : b ≠ u) (bv : b ≠ v) :
    orderOf (swap a b * swap u v) = 2 := by
  have hc : Commute (swap a b) (swap u v) := by
    change swap a b * swap u v = swap u v * swap a b
    rw [mul_swap_eq_swap_mul, swap_apply_of_ne_of_ne au.symm bu.symm,
      swap_apply_of_ne_of_ne av.symm bv.symm]
  apply orderOf_eq_prime
  · rw [hc.mul_pow, sq, sq, swap_mul_self, swap_mul_self, one_mul]
  intro he
  have := congrArg (fun g : Perm α => g a) he
  simp only [Perm.mul_apply, swap_apply_of_ne_of_ne au av, swap_apply_left, one_apply] at this
  exact ab this.symm

private theorem swapOverlap {α : Type*} [Fintype α] [DecidableEq α] {a b u v : α}
    (ab : a ≠ b) (h : orderOf (swap a b * swap u v) = 3) :
    a = u ∨ a = v ∨ b = u ∨ b = v := by
  by_contra! hn
  have := disjointOrder ab hn.1 hn.2.1 hn.2.2.1 hn.2.2.2
  omega

private theorem commonEndpoint {α : Type*} [Fintype α] [DecidableEq α] {s t : Perm α}
    (hs : s.IsSwap) (ht : t.IsSwap) (h : orderOf (s * t) = 3) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ s = swap a b ∧ t = swap a c := by
  obtain ⟨a, b, hab, rfl⟩ := hs
  obtain ⟨u, v, huv, rfl⟩ := ht
  rcases swapOverlap hab h with rfl | rfl | rfl | rfl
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

-- common-point: the original three edges give (o x j i).
private theorem fourOrder {α : Type*} [DecidableEq α] {o i j x : α}
    (oi : o ≠ i) (oj : o ≠ j) (ox : o ≠ x) (ij : i ≠ j) (ix : i ≠ x) (jx : j ≠ x) :
    orderOf (swap o i * swap o j * swap o x) = 4 := by
  let g := swap o i * swap o j * swap o x
  have go : g o = x := by simp [g, swap_apply_def, ox.symm, ix.symm, jx.symm]
  have gx : g x = j := by simp [g, swap_apply_def, oj.symm, ij.symm]
  have gj : g j = i := by simp [g, swap_apply_def, oj.symm, jx]
  have gi : g i = o := by simp [g, swap_apply_def, oi.symm, ix, ij]
  refine orderOf_eq_prime_pow (x := g) (p := 2) (n := 1) ?_ ?_
  · intro h
    have := congrArg (fun p : Perm α => p o) h
    simp only [pow_one, sq, Perm.mul_apply, go, gx, one_apply] at this
    exact oj this.symm
  ext t
  change g (g (g (g t))) = t
  have fixed (ht : t ≠ o) (hi : t ≠ i) (hj : t ≠ j) (hx : t ≠ x) : g t = t := by
    simp [g, swap_apply_def, ht, hi, hj, hx]
  by_cases ht : t = o
  · subst t; simp [go, gx, gj, gi]
  by_cases hi : t = i
  · subst t; simp [go, gx, gj, gi]
  by_cases hj : t = j
  · subst t; simp [go, gx, gj, gi]
  by_cases hx : t = x
  · subst t; simp [go, gx, gj, gi]
  simp [fixed ht hi hj hx]

-- generators: grp.permutations.generators-of-sn (ii), in agreement form.
private theorem agreeOnStar {α : Type*} [Fintype α] [DecidableEq α]
    (phi psi : MulAut (Perm α)) (o : α)
    (hstar : ∀ x, phi (swap o x) = psi (swap o x)) : ∀ x, phi x = psi x := by
    apply agreeOnSwaps
    intro x y hxy
    by_cases hox : o = x
    · subst x; exact hstar y
    by_cases hoy : o = y
    · subst y; rw [swap_comm x o]; exact hstar x
    rw [swap_comm x y, ← swap_mul_swap_mul_swap (Ne.symm hox) hxy, swap_comm x o,
      map_mul, map_mul, map_mul, map_mul, hstar x, hstar y]

/-- Source: grp.permutations.automorphisms-preserving-transpositions. -/
theorem preservingTranspositionsIsInner (n : ℕ) (phi : MulAut (Perm (Fin n)))
    (hphi : ∀ τ, τ.IsSwap → (phi τ).IsSwap) :
    ∃ σ : Perm (Fin n), ∀ x, phi x = σ * x * σ⁻¹ := by
  classical
  by_cases hs : n < 3
  · exact ⟨1, fun x => DFunLike.congr_fun (smallDegreeIdentity hs phi) x⟩
  · have hn : 3 ≤ n := by omega
    let o : Fin n := ⟨0, by omega⟩
    let i : Fin n := ⟨1, by omega⟩
    let j : Fin n := ⟨2, by omega⟩
    have hoi : o ≠ i := by
      intro h; exact (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val h)
    have hoj : o ≠ j := by
      intro h; exact (by decide : (0 : ℕ) ≠ 2) (congrArg Fin.val h)
    have hij : i ≠ j := by
      intro h; exact (by decide : (1 : ℕ) ≠ 2) (congrArg Fin.val h)
    -- images-overlap: transport the product order.
    have images {x y : Fin n} (hx : o ≠ x) (hy : o ≠ y) (hxy : x ≠ y) :
        orderOf (phi (swap o x) * phi (swap o y)) = 3 := by
      rw [← map_mul, phi.orderOf_eq, sharedOrder hx hy hxy]
    obtain ⟨a, b, c, hab, hac, hi, hj⟩ := commonEndpoint
      (hphi _ ⟨o, i, hoi, rfl⟩) (hphi _ ⟨o, j, hoj, rfl⟩) (images hoi hoj hij)
    have hbc : b ≠ c := by
      intro h
      have he := phi.injective (hi.trans (by rw [h, hj]))
      exact hij (by simpa using congrArg (fun p : Perm (Fin n) => p o) he)
    -- common-point: a third edge avoiding a would close a triangle.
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
      have hb : a = u ∨ a = v ∨ b = u ∨ b = v := swapOverlap hab (by simpa only [hi, hswap] using images hoi (Ne.symm hxo) (Ne.symm hxi))
      have hc : a = u ∨ a = v ∨ c = u ∨ c = v := swapOverlap hac (by simpa only [hj, hswap] using images hoj (Ne.symm hxo) (Ne.symm hxj))
      simp only [hau, hav, false_or] at hb hc
      have triangle : swap u v = swap c b := by
        rcases hb with hb | hb <;> rcases hc with hc | hc
        · exact (hbc (hb.trans hc.symm)).elim
        · rw [← hb, ← hc, swap_comm]
        · rw [← hb, ← hc]
        · exact (hbc (hb.trans hc.symm)).elim
      have htriangle : phi (swap o x) = swap c b := hswap.trans triangle
      have hfour := fourOrder hoi hoj (Ne.symm hxo) hij (Ne.symm hxi) (Ne.symm hxj)
      rw [← phi.orderOf_eq, map_mul, map_mul, hi, hj, htriangle] at hfour
      have tri : swap a b * swap a c * swap c b = swap a c := by
        ext t
        by_cases ta : t = a
        · subst t; simp [swap_apply_def, hab, hac, hac.symm, hbc.symm]
        by_cases tb : t = b
        · subst t; simp [swap_apply_def, hab.symm, hbc]
        by_cases tc : t = c
        · subst t; simp [swap_apply_def, hab.symm, hbc]
        simp [swap_apply_def, ta, tb, tc]
      rw [tri, IsSwap.orderOf (show (swap a c).IsSwap from ⟨a,c,hac,rfl⟩)] at hfour
      contradiction
    -- relabel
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
    -- generators
    exact ⟨σ, agreeOnStar phi (MulAut.conj σ) o hstar⟩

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
  -- unique: trivial centre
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

/-- grp.permutations.automorphisms-preserving-transpositions.proof-the-star-of-transpositions-goes-to-a-star -/
theorem starOfTranspositions (n : ℕ) (phi : MulAut (Perm (Fin n)))
    (hphi : ∀ τ, τ.IsSwap → (phi τ).IsSwap) :
    ∃ σ : Perm (Fin n), (∀ x, phi x = σ * x * σ⁻¹) ∧
      (∀ a b, phi (swap a b) = swap (σ a) (σ b)) ∧
      (3 ≤ n → ∀ τ : Perm (Fin n), (∀ x, phi x = τ * x * τ⁻¹) → τ = σ) := by
  obtain ⟨σ, h⟩ := preservingTranspositionsIsInner n phi hphi
  exact ⟨σ, h, fun a b => by rw [h, ← swap_apply_apply],
    fun hn _ ht => (preservingTranspositionsIsUniquelyInner n hn phi hphi).unique ht h⟩

/-- Source: grp.permutations.centraliser-of-an-in-sn.
The moved-point argument and both consequences for cardinality at least four. -/
theorem movedThreeCycle (α : Type*) [Fintype α] [DecidableEq α]
    (hcard : 4 ≤ Fintype.card α) :
    (∀ g : Perm α, (∀ x : Perm α, x.IsThreeCycle → Commute g x) → g = 1) ∧
    Subgroup.centralizer (alternatingGroup α : Set (Perm α)) = ⊥ ∧
    Subgroup.center (alternatingGroup α) = ⊥ := by
  -- four-points: fourPoints supplies i, j, k, l.
  -- three-cycle: compare the two products at i.
  have identity := fun g : Perm α => eqOneOfCommutesWithThreeCycles hcard g
  -- centraliser
  have centraliser := centralizerAlternatingEqBot hcard
  -- centre
  have centre := centerAlternatingEqBot hcard
  exact ⟨identity, centraliser, centre⟩

theorem alternatingCentralizer (α : Type*) [Fintype α] [DecidableEq α]
    (hcard : 4 ≤ Fintype.card α) :
    (∀ g : Perm α, (∀ x : Perm α, x.IsThreeCycle → Commute g x) → g = 1) ∧
    Subgroup.centralizer (alternatingGroup α : Set (Perm α)) = ⊥ ∧
    Subgroup.center (alternatingGroup α) = ⊥ :=
  movedThreeCycle α hcard

open Arche.Lessons.Homomorphisms.Automorphisms

/-- grp.permutations.aut-of-sn and grp.permutations.aut-of-an.
Transport the entire class, with its cardinality and the order of its representative.
Uses grp.homs.automorphisms-permute-classes. -/
theorem transportClass {G : Type*} [Group G] (phi : MulAut G) (x : G) :
    phi '' {y | IsConj x y} = {y | IsConj (phi x) y} ∧
    orderOf (phi x) = orderOf x ∧
    {y | IsConj (phi x) y}.ncard = {y | IsConj x y}.ncard := by
  have h : phi '' {y | IsConj x y} = {y | IsConj (phi x) y} := by
    simpa only [isConj_iff, conjugacyClassSet] using automorphismMapsConjugacyClass phi x
  exact ⟨h, phi.orderOf_eq x, by rw [← h, Set.ncard_image_of_injective _ phi.injective]⟩

/-- grp.permutations.aut-of-sn. Identify the class size from its representative. -/
theorem classCardOfShape {n p k : ℕ} {x : Perm (Fin n)}
    (hx : x.cycleType = Multiset.replicate k p) :
    {y | IsConj x y}.ncard = classSize n p k := by
  unfold classSize
  rw [← Set.ncard_coe_finset]
  congr 1
  ext y
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
    isConj_iff_cycleType_eq, hx]
  exact eq_comm

/-- grp.permutations.aut-of-sn. Parts 2 and 3, shared isomorphism step. -/
def conjugationConclusions (n : ℕ) : Prop :=
  (n ≠ 2 → Function.Bijective (MulAut.conj : Perm (Fin n) →* _) ∧
    Nat.card (MulAut (Perm (Fin n))) = n.factorial ∧ Subgroup.center (Perm (Fin n)) = ⊥) ∧
  (n = 2 → Nat.card (Perm (Fin n)) = 2 ∧ Nat.card (MulAut (Perm (Fin n))) = 1 ∧
    Function.Surjective (MulAut.conj : Perm (Fin n) →* _) ∧
    ¬ Function.Injective (MulAut.conj : Perm (Fin n) →* _))

/-- grp.permutations.aut-of-sn. Use grp.homs.conjugation-automorphism,
grp.permutations.centre-of-sn and Nat.card_perm (grp.permutations.order-of-sn). -/
theorem conjugationIsomorphism (n : ℕ)
    (onto : Function.Surjective (MulAut.conj : Perm (Fin n) →* _)) :
    conjugationConclusions n := by
  have ker : (MulAut.conj : Perm (Fin n) →* _).ker = Subgroup.center (Perm (Fin n)) := by
    have e : (MulAut.conj : Perm (Fin n) →* _) = conjugationHom (Perm (Fin n)) := by
      ext g x : 2
      rfl
    rw [e, conjugationKernel]
  constructor
  · intro h
    have center : Subgroup.center (Perm (Fin n)) = ⊥ := by
      by_cases large : 3 ≤ n
      · exact Conjugacy.conjCentreFinByRedirecting n large
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> exact Subsingleton.elim _ _
    have bij : Function.Bijective (MulAut.conj : Perm (Fin n) →* _) :=
      ⟨(MonoidHom.ker_eq_bot_iff _).mp (ker.trans center), onto⟩
    refine ⟨bij, ?_, center⟩
    rw [← Nat.card_congr (Equiv.ofBijective _ bij), Nat.card_perm, Nat.card_fin]
  · rintro rfl
    refine ⟨by rw [Nat.card_perm, Nat.card_fin]; rfl, Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun f g => (smallDegreeIdentity (by decide) f).trans
        (smallDegreeIdentity (by decide) g).symm⟩, ⟨1⟩⟩, onto, ?_⟩
    intro inj
    have h : swap (0 : Fin 2) 1 ∈ (MulAut.conj : Perm (Fin 2) →* _).ker := by
      rw [ker, Conjugacy.conjNamedS2Centre]
      trivial
    rw [(MonoidHom.ker_eq_bot_iff _).mpr inj, Subgroup.mem_bot, swap_eq_one_iff] at h
    exact (by decide : (0 : Fin 2) ≠ 1) h

/-- grp.permutations.aut-of-sn.proof-transpositions-by-class-size. All three parts. -/
theorem byTranspositions (n : ℕ) (hn : n ≠ 6) :
    Function.Surjective (MulAut.conj : Perm (Fin n) →* _) ∧ conjugationConclusions n := by
  have onto : Function.Surjective (MulAut.conj : Perm (Fin n) →* _) := by
    intro phi
    -- small-degrees
    by_cases small : n < 3
    · exact ⟨1, (smallDegreeIdentity small phi).symm⟩
    have counts := involutionCompareCounts n (by omega)
    have preserves : ∀ x, x.IsSwap → (phi x).IsSwap := by
      intro x hx
      -- class-goes-to-class
      have shape : x.cycleType = Multiset.replicate 1 2 := isSwap_iff_cycleType.mp hx
      obtain ⟨image, ord, card⟩ := transportClass phi x
      have size : {y | IsConj (phi x) y}.ncard = n * (n - 1) / 2 := by
        rw [card, classCardOfShape shape]
        exact counts.1.2.2.1
      -- only-one-class
      obtain ⟨k, hk, fit, type⟩ := (counts.1.1 (phi x)).mp (ord.trans hx.orderOf)
      have equal : classSize n 2 k = classSize n 2 1 :=
        (classCardOfShape type).symm.trans (size.trans counts.1.2.2.1.symm)
      have one : k = 1 := by
        by_contra h
        have cmp := counts.2.1 k (by omega) fit
        rw [Nat.compare_eq_eq.mpr equal, ite_eq_right (by simp [hn])] at cmp
        split at cmp <;> contradiction
      subst k
      exact isSwap_iff_cycleType.mpr type
    -- inner
    obtain ⟨σ, hσ, _⟩ := starOfTranspositions n phi preserves
    exact ⟨σ, MulEquiv.ext fun x => (hσ x).symm⟩
  -- isomorphism
  exact ⟨onto, conjugationIsomorphism n onto⟩

/-- Source: grp.permutations.aut-of-sn, part 1. Includes the empty permutation type. -/
theorem symmetricAutomorphismsInner (n : ℕ) (hn : n ≠ 6) (phi : MulAut (Perm (Fin n))) :
    ∃ σ : Perm (Fin n), ∀ g, phi g = σ * g * σ⁻¹ := by
  obtain ⟨σ, rfl⟩ := (byTranspositions n hn).1 phi
  exact ⟨σ, fun _ => rfl⟩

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
