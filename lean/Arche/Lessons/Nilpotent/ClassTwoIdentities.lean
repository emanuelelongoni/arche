import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Exponent
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# The identities of class two and the commutator pairing

The library writes `[a, b]` for `a b a⁻¹ b⁻¹`, which is Mathlib's `⁅a, b⁆`; the proofs of this group
of atoms compute with `a⁻¹ b⁻¹ a b`, here `rc a b`. In class at most two the two agree
(`rc_eq_commutator`), so the identities hold for both.
-/

namespace Arche.Lessons.Nilpotent.ClassTwoIdentities

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G]

/-- The commutator `a⁻¹ b⁻¹ a b` of the right-action convention. -/
def rc (a b : G) : G := a⁻¹ * b⁻¹ * a * b

/-- Class at most two puts the derived subgroup in the centre. -/
theorem derived_le_center [Group.IsNilpotent G] (h : Group.nilpotencyClass G ≤ 2) :
    commutator G ≤ center G := by
  have h3 : (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥ :=
    lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.2 h
  rw [lowerCentralSeries_succ, top_lowerCentralSeries_one, commutator_eq_bot_iff_le_centralizer] at h3
  rwa [coe_top, centralizer_univ] at h3

theorem commutator_mem_derived (a b : G) : ⁅a, b⁆ ∈ commutator G :=
  commutator_mem_commutator (mem_top a) (mem_top b)

theorem rc_mem_center (hZ : commutator G ≤ center G) (a b : G) : rc a b ∈ center G := by
  have := hZ (commutator_mem_derived a⁻¹ b⁻¹)
  simpa [rc, commutatorElement_def] using this

theorem rc_comm (hZ : commutator G ≤ center G) (a b g : G) : g * rc a b = rc a b * g :=
  mem_center_iff.1 (rc_mem_center hZ a b) g

/-- In class at most two the two conventions for the commutator agree. -/
theorem rc_eq_commutator (hZ : commutator G ≤ center G) (a b : G) : ⁅a, b⁆ = rc a b := by
  have h := rc_comm hZ a b (a * b)
  calc ⁅a, b⁆ = (a * b) * rc a b * (a * b)⁻¹ := by rw [rc, commutatorElement_def]; group
    _ = rc a b := by rw [h, mul_inv_cancel_right]

/-- Rule (C4), first half. -/
theorem rc_mul_left (x y z : G) : rc (x * y) z = y⁻¹ * rc x z * y * rc y z := by
  simp only [rc]; group

/-- Rule (C4), second half. -/
theorem rc_mul_right (x y z : G) : rc x (y * z) = rc x z * (z⁻¹ * rc x y * z) := by
  simp only [rc]; group

/-- Rule (C1). -/
theorem rc_inv (x y : G) : (rc x y)⁻¹ = rc y x := by
  simp only [rc]; group

/-- Rule (C2). -/
theorem mul_eq_mul_rc (g h : G) : h * g = g * h * rc h g := by
  simp only [rc]; group

theorem triangular_neg (m : ℤ) : m * m - m * (m - 1) / 2 = -m * (-m - 1) / 2 := by
  have h : -m * (-m - 1) = m * (m - 1) + m * 2 := by ring
  have h2 : 2 * (m * (m - 1) / 2) = m * (m - 1) := Int.mul_ediv_cancel' (Int.even_mul_pred_self m).two_dvd
  rw [h, Int.add_mul_ediv_right _ _ (by norm_num)]
  linarith

section ProofA

variable (hZ : commutator G ≤ center G)
include hZ

theorem rc_mul_left' (x y z : G) : rc (x * y) z = rc x z * rc y z := by
  rw [rc_mul_left, mul_assoc y⁻¹, ← rc_comm hZ x z y, inv_mul_cancel_left]

theorem rc_mul_right' (x y z : G) : rc x (y * z) = rc x y * rc x z := by
  rw [rc_mul_right, mul_assoc z⁻¹, ← rc_comm hZ x y z, inv_mul_cancel_left, rc_comm hZ x y]

theorem rc_pow_left (x y : G) (n : ℕ) : rc (x ^ n) y = rc x y ^ n := by
  induction n with
  | zero => simp [rc]
  | succ n ih => rw [pow_succ, rc_mul_left' hZ, ih, pow_succ]

theorem rc_inv_left (x y : G) : rc x⁻¹ y = (rc x y)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← rc_mul_left' hZ, inv_mul_cancel]; simp [rc]

theorem rc_zpow_left (x y : G) (n : ℤ) : rc (x ^ n) y = rc x y ^ n := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using rc_pow_left hZ x y m
  · rw [zpow_neg, zpow_natCast, ← inv_pow, rc_pow_left hZ, rc_inv_left hZ, inv_pow, zpow_neg,
      zpow_natCast]

theorem rc_zpow_right (x y : G) (n : ℤ) : rc x (y ^ n) = rc x y ^ n := by
  rw [← rc_inv, rc_zpow_left hZ, ← rc_inv x y, inv_zpow, inv_inv]

/-- Moving `y ^ n` across one `x`. -/
theorem pow_mul_move (x y : G) (n : ℕ) : y ^ n * x = x * y ^ n * rc y x ^ n := by
  rw [mul_eq_mul_rc x (y ^ n), rc_pow_left hZ]

theorem mul_pow_nat (x y : G) (n : ℕ) :
    (x * y) ^ n = x ^ n * y ^ n * rc y x ^ ((n : ℤ) * (n - 1) / 2) := by
  have hc (k : ℤ) (g : G) : rc y x ^ k * g = g * rc y x ^ k :=
    (mem_center_iff.1 (zpow_mem (rc_mem_center hZ y x) k) g).symm
  induction n with
  | zero => simp
  | succ n ih =>
    have e : ((n + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) - 1) / 2 = n + (n : ℤ) * (n - 1) / 2 := by
      rw [show ((n + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) - 1) = (n : ℤ) * (n - 1) + n * 2 by push_cast; ring,
        Int.add_mul_ediv_right _ _ (by norm_num), add_comm]
    calc (x * y) ^ (n + 1)
        = x ^ n * y ^ n * rc y x ^ ((n : ℤ) * (n - 1) / 2) * (x * y) := by rw [pow_succ, ih]
      _ = x ^ n * (y ^ n * x) * y * rc y x ^ ((n : ℤ) * (n - 1) / 2) := by
          rw [mul_assoc _ (rc y x ^ _), hc]; simp only [mul_assoc]
      _ = x ^ n * (x * y ^ n * rc y x ^ (n : ℤ)) * y * rc y x ^ ((n : ℤ) * (n - 1) / 2) := by
          rw [pow_mul_move hZ x y n, zpow_natCast]
      _ = x ^ (n + 1) * y ^ (n + 1) * (rc y x ^ (n : ℤ) * rc y x ^ ((n : ℤ) * (n - 1) / 2)) := by
          rw [mul_assoc (x ^ n), mul_assoc _ (rc y x ^ (n : ℤ)) y, hc n y, pow_succ, pow_succ]
          simp only [mul_assoc]
      _ = _ := by rw [← zpow_add, e]

theorem mul_zpow_int (x y : G) (n : ℤ) :
    (x * y) ^ n = x ^ n * y ^ n * rc y x ^ (n * (n - 1) / 2) := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using mul_pow_nat hZ x y m
  · have hc (k : ℤ) (g : G) : rc y x ^ k * g = g * rc y x ^ k :=
      (mem_center_iff.1 (zpow_mem (rc_mem_center hZ y x) k) g).symm
    have move : y ^ (-(m : ℤ)) * x ^ (-(m : ℤ))
        = x ^ (-(m : ℤ)) * y ^ (-(m : ℤ)) * rc y x ^ ((m : ℤ) * m) := by
      rw [mul_eq_mul_rc (x ^ (-(m : ℤ))), rc_zpow_left hZ, rc_zpow_right hZ, ← zpow_mul, neg_mul_neg]
    rw [zpow_neg, zpow_natCast, mul_pow_nat hZ, mul_inv_rev, mul_inv_rev, ← zpow_natCast,
      ← zpow_natCast, ← zpow_neg, ← zpow_neg, ← zpow_neg, move, hc, mul_assoc _ (rc y x ^ _),
      ← zpow_add, ← sub_eq_add_neg, triangular_neg]

end ProofA

/-- Certifies `grp.nilpotent.class-two-identities.proof-induct-on-n-moving-one-factor`. The last
clause says that the identities are the same for the commutator `x⁻¹ y⁻¹ x y`. -/
theorem identities_by_moving_one_factor [Group.IsNilpotent G]
    (h : Group.nilpotencyClass G ≤ 2) :
    (∀ x y z : G, ⁅x * y, z⁆ = ⁅x, z⁆ * ⁅y, z⁆ ∧ ⁅x, y * z⁆ = ⁅x, y⁆ * ⁅x, z⁆) ∧
    (∀ (x y : G) (n : ℤ), ⁅x ^ n, y⁆ = ⁅x, y⁆ ^ n ∧ ⁅x, y⁆ ^ n = ⁅x, y ^ n⁆) ∧
    (∀ (x y : G) (n : ℤ), (x * y) ^ n = x ^ n * y ^ n * ⁅y, x⁆ ^ (n * (n - 1) / 2)) ∧
    (∀ n : ℤ, 2 ∣ n * (n - 1)) ∧
    ∀ x y : G, ⁅x, y⁆ = x⁻¹ * y⁻¹ * x * y := by
  have hZ := derived_le_center h
  simp only [rc_eq_commutator hZ]
  exact ⟨fun x y z => ⟨rc_mul_left' hZ x y z, rc_mul_right' hZ x y z⟩,
    fun x y n => ⟨rc_zpow_left hZ x y n, (rc_zpow_right hZ x y n).symm⟩,
    mul_zpow_int hZ, fun n => (Int.even_mul_pred_self n).two_dvd, fun _ _ => rfl⟩

/-! ### Counting the exchanges in a word -/

section Words

/-- The value of a word in the letters `x` (`false`) and `y` (`true`). -/
def value (x y : G) (w : List Bool) : G := (w.map fun b => if b then y else x).prod

/-- The number of pairs of letters in which a `y` stands to the left of an `x`. -/
def inversions : List Bool → ℕ
  | [] => 0
  | true :: w => w.count false + inversions w
  | false :: w => inversions w

theorem value_append (x y : G) (u v : List Bool) :
    value x y (u ++ v) = value x y u * value x y v := by simp [value]

theorem value_cons (x y : G) (b : Bool) (v : List Bool) :
    value x y (b :: v) = (if b then y else x) * value x y v := by simp [value]

/-- One exchange costs one factor `c`, collected at the right. -/
theorem value_exchange {x y c : G} (hc : c ∈ center G) (hyx : y * x = x * y * c)
    (u v : List Bool) :
    value x y (u ++ true :: false :: v) = value x y (u ++ false :: true :: v) * c := by
  have h := mem_center_iff.1 hc (value x y v)
  simp only [value_append, value_cons, ite_true, Bool.false_eq_true, ite_false]
  rw [← mul_assoc y, hyx, mul_assoc (x * y), ← h]
  simp only [mul_assoc]

/-- One exchange removes exactly one inversion. -/
theorem inversions_exchange (u v : List Bool) :
    inversions (u ++ true :: false :: v) = inversions (u ++ false :: true :: v) + 1 := by
  induction u with
  | nil => simp [inversions]; omega
  | cons b u ih =>
    cases b with
    | false => simpa [inversions] using ih
    | true => simp [inversions, ih]; omega

theorem count_exchange (b : Bool) (u v : List Bool) :
    (u ++ true :: false :: v).count b = (u ++ false :: true :: v).count b :=
  ((List.Perm.swap false true v).append_left u).count_eq b

/-- A word without inversions is `x ⋯ x y ⋯ y`. -/
theorem sorted_of_inversions_eq_zero (w : List Bool) (h : inversions w = 0) :
    w = List.replicate (w.count false) false ++ List.replicate (w.count true) true := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false => simpa [List.replicate_succ] using ih h
    | true =>
      simp only [inversions, Nat.add_eq_zero_iff] at h
      have := ih h.2
      rw [h.1] at this
      simpa [List.replicate_succ, h.1] using this

/-- A word with an inversion has a `y` with an `x` just after it. -/
theorem exists_adjacent (w : List Bool) (h : inversions w ≠ 0) :
    ∃ u v, w = u ++ true :: false :: v := by
  induction w with
  | nil => exact absurd rfl h
  | cons b w ih =>
    by_cases hw : inversions w = 0
    · cases b with
      | false => exact absurd hw h
      | true =>
        have hf : w.count false ≠ 0 := by simpa [inversions, hw] using h
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hf
        have hs := sorted_of_inversions_eq_zero w hw
        rw [hk, List.replicate_succ] at hs
        exact ⟨[], _, by rw [hs]; rfl⟩
    · obtain ⟨u, v, rfl⟩ := ih hw
      exact ⟨b :: u, v, rfl⟩

/-- Sorting a word: every inversion is paid for once. -/
theorem value_eq_sorted {x y c : G} (hc : c ∈ center G) (hyx : y * x = x * y * c) (N : ℕ) :
    ∀ w : List Bool, inversions w = N →
      value x y w = x ^ w.count false * y ^ w.count true * c ^ N := by
  induction N with
  | zero =>
    intro w hw
    conv_lhs => rw [sorted_of_inversions_eq_zero w hw]
    simp [value]
  | succ N ih =>
    intro w hw
    obtain ⟨u, v, rfl⟩ := exists_adjacent w (by omega)
    rw [inversions_exchange] at hw
    rw [value_exchange hc hyx, ih _ (by omega), count_exchange, count_exchange, pow_succ, mul_assoc]

/-- The word `xy xy ⋯ xy` with `n` blocks. -/
def blocks (n : ℕ) : List Bool := (List.replicate n [false, true]).flatten

theorem blocks_succ (n : ℕ) : blocks (n + 1) = false :: true :: blocks n := by
  simp [blocks, List.replicate_succ]

theorem count_blocks (b : Bool) (n : ℕ) : (blocks n).count b = n := by
  induction n with
  | zero => rfl
  | succ n ih => cases b <;> simp [blocks_succ, ih]

theorem value_blocks (x y : G) (n : ℕ) : value x y (blocks n) = (x * y) ^ n := by
  induction n with
  | zero => simp [value, blocks]
  | succ n ih => rw [blocks_succ, value_cons, value_cons, ih, pow_succ', mul_assoc]; simp

/-- The first `y` has the `n` letters `x` of the later blocks to its right, and so on. -/
theorem inversions_blocks (n : ℕ) : inversions (blocks n) = n * (n - 1) / 2 := by
  rw [← Finset.sum_range_id]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [blocks_succ, Finset.sum_range_succ, ← ih]
    simp [inversions, count_blocks, add_comm]

theorem inversions_reversed (m k : ℕ) :
    inversions (List.replicate m true ++ List.replicate k false) = m * k := by
  induction m with
  | zero =>
    induction k with
    | zero => rfl
    | succ k ih => simpa [List.replicate_succ, inversions] using ih
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, inversions, ih]
    simp [List.count_replicate]; ring

/-- Collecting `m` letters of each kind. -/
theorem pow_mul_pow_collect {x y c : G} (hc : c ∈ center G) (hyx : y * x = x * y * c) (m : ℕ) :
    y ^ m * x ^ m = x ^ m * y ^ m * c ^ (m * m) := by
  have h := value_eq_sorted hc hyx _ _ (inversions_reversed m m)
  simpa [value, List.count_replicate] using h

end Words

/-- Certifies `grp.nilpotent.class-two-identities.proof-count-the-inversions`, with the commutator
`[y, x] = y⁻¹ x⁻¹ y x` written out as in the statement. -/
theorem product_powers_by_counting_inversions [Group.IsNilpotent G]
    (h : Group.nilpotencyClass G ≤ 2) (x y : G) (n : ℤ) :
    (x * y) ^ n = x ^ n * y ^ n * (y⁻¹ * x⁻¹ * y * x) ^ (n * (n - 1) / 2) := by
  have hc : y⁻¹ * x⁻¹ * y * x ∈ center G := rc_mem_center (derived_le_center h) y x
  have hyx : y * x = x * y * (y⁻¹ * x⁻¹ * y * x) := by group
  generalize y⁻¹ * x⁻¹ * y * x = c at hc hyx
  have hcomm (k : ℤ) (g : G) : c ^ k * g = g * c ^ k :=
    (mem_center_iff.1 (zpow_mem hc k) g).symm
  have positive (m : ℕ) : (x * y) ^ m = x ^ m * y ^ m * c ^ ((m : ℤ) * (m - 1) / 2) := by
    have h1 := value_eq_sorted hc hyx _ _ (inversions_blocks m)
    rw [value_blocks, count_blocks, count_blocks] at h1
    have e : ((m : ℤ) * (m - 1) / 2) = ((m * (m - 1) / 2 : ℕ) : ℤ) := by
      cases m with
      | zero => simp
      | succ m => push_cast; simp
    rw [h1, e, zpow_natCast]
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using positive m
  · have hyx' : y⁻¹ * x⁻¹ = x⁻¹ * y⁻¹ * c := by
      have h1 : c = y⁻¹ * x⁻¹ * (y * x) := by rw [hyx]; group
      have h2 := hcomm 1 (y * x)
      rw [zpow_one] at h2
      have h3 : y⁻¹ * x⁻¹ = c * (x⁻¹ * y⁻¹) := by
        rw [h1]; group
      have h4 := hcomm 1 (x⁻¹ * y⁻¹)
      rw [zpow_one] at h4
      rw [h3, h4]
    have collect := pow_mul_pow_collect hc hyx' m
    rw [zpow_neg, zpow_natCast, positive, mul_inv_rev, mul_inv_rev, zpow_neg, zpow_neg,
      zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow, collect, ← zpow_neg, hcomm, ← zpow_natCast c,
      mul_assoc _ (c ^ _), ← zpow_add, ← sub_eq_add_neg, Nat.cast_mul, ← triangular_neg]

end Arche.Lessons.Nilpotent.ClassTwoIdentities
