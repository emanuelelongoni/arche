import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.ManyIdeals

/-!
Certificates for the drills of `library/drills/dev.ring.crt.family.many-ideals.yaml`.

A ring has a `1`, and its multiplication need not commute. Ideals are two-sided (`TwoSidedIdeal`).
`x` is `a` modulo `I` means `x - a ∈ I`. The sum of ideals is `I ⊔ J`, the intersection is `I ⊓ J`,
and `⊤` is the whole ring.
-/

section General

variable {R : Type*} [Ring R]

/-- The class `x + I`, as a set. -/
def coset (x : R) (I : TwoSidedIdeal R) : Set R := {z | ∃ i ∈ I, z = x + i}

/-- `x + I = y + I` says that `x - y` lies in `I`. -/
theorem coset_eq_iff (x y : R) (I : TwoSidedIdeal R) : coset x I = coset y I ↔ x - y ∈ I := by
  constructor
  · intro h
    obtain ⟨i, hi, e⟩ := h.subset ⟨0, I.zero_mem, (add_zero x).symm⟩
    rw [e, add_sub_cancel_left]
    exact hi
  · intro h
    ext z
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨x - y + i, I.add_mem h hi, by abel⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨-(x - y) + i, I.add_mem (I.neg_mem h) hi, by abel⟩

/-- The finite sums of products `ij` with `i ∈ I` and `j ∈ J`. -/
def prod (I J : TwoSidedIdeal R) : AddSubgroup R :=
  AddSubgroup.closure {r | ∃ i ∈ I, ∃ j ∈ J, r = i * j}

/-- The finite sums of products `ijk` with `i ∈ I`, `j ∈ J` and `k ∈ K`. -/
def prod₃ (I J K : TwoSidedIdeal R) : AddSubgroup R :=
  AddSubgroup.closure {r | ∃ i ∈ I, ∃ j ∈ J, ∃ k ∈ K, r = i * j * k}

/-- `I + J = R` says that `1` is a sum of an element of `I` and one of `J`. -/
theorem sup_eq_top_iff (I J : TwoSidedIdeal R) : I ⊔ J = ⊤ ↔ ∃ a ∈ I, ∃ b ∈ J, a + b = 1 := by
  rw [← TwoSidedIdeal.one_mem_iff, TwoSidedIdeal.mem_sup]

/-- `(I ∩ J) + (J ∩ K)` lies in `J`. -/
theorem sum_le (I J K : TwoSidedIdeal R) : (I ⊓ J) ⊔ (J ⊓ K) ≤ J := sup_le inf_le_right inf_le_left

/-- `x = ax + bx` for `1 = a + b`, with one term in `IJ` and one in `JI`. -/
theorem split (I J : TwoSidedIdeal R) (a b x : R) (ha : a ∈ I) (hb : b ∈ J) (h : 1 = a + b)
    (hi : x ∈ I) (hj : x ∈ J) : x = a * x + b * x ∧ a * x ∈ prod I J ∧ b * x ∈ prod J I :=
  ⟨by rw [← add_mul, ← h, one_mul], AddSubgroup.subset_closure ⟨a, ha, x, hj, rfl⟩,
    AddSubgroup.subset_closure ⟨b, hb, x, hi, rfl⟩⟩

/-- The product `IJ` lies in both ideals. -/
theorem prod_le (I J : TwoSidedIdeal R) (z : R) (hz : z ∈ prod I J) : z ∈ I ∧ z ∈ J := by
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨i, hi, j, hj, rfl⟩ := hz
    exact ⟨I.mul_mem_right _ _ hi, J.mul_mem_left _ _ hj⟩
  | zero => exact ⟨I.zero_mem, J.zero_mem⟩
  | add a b _ _ ha hb => exact ⟨I.add_mem ha.1 hb.1, J.add_mem ha.2 hb.2⟩
  | neg a _ ha => exact ⟨I.neg_mem ha.1, J.neg_mem ha.2⟩

end General

/-- The ideal of the multiples of `n` in `ℤ`. -/
def mult (n : ℤ) : TwoSidedIdeal ℤ :=
  .mk' {x | n ∣ x} (dvd_zero n) (fun h h' => dvd_add h h') (fun h => (dvd_neg).2 h)
    (fun h => Dvd.dvd.mul_left h _) (fun h => Dvd.dvd.mul_right h _)

@[simp] theorem mem_mult (n x : ℤ) : x ∈ mult n ↔ n ∣ x := by simp [mult]

/-! ### How many lists occur? -/

/-- The lists of remainders on division by `a`, `b` and `c` that occur. -/
def lists (a b c : ℕ) : Set (ℤ × ℤ × ℤ) := Set.range fun x : ℤ => (x % a, x % b, x % c)

/-- Two integers have the same list exactly when their difference is divisible by the least common
multiple. -/
theorem list_eq_iff (a b c : ℕ) (x y : ℤ) :
    ((x % a, x % b, x % c) = (y % a, y % b, y % c)) ↔ ((a.lcm (b.lcm c) : ℕ) : ℤ) ∣ x - y := by
  have key : ∀ m : ℕ, x % m = y % m ↔ (m : ℤ) ∣ x - y := fun m => by
    rw [eq_comm]; exact Int.modEq_iff_dvd
  simp only [Prod.mk.injEq, key, Int.natCast_dvd, Nat.lcm_dvd_iff]

/-- There are as many lists as the least common multiple says. -/
theorem lists_card (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (lists a b c).ncard = a.lcm (b.lcm c) := by
  have hL : 0 < a.lcm (b.lcm c) := Nat.lcm_pos ha (Nat.lcm_pos hb hc)
  have hz : (0 : ℤ) < (a.lcm (b.lcm c) : ℕ) := by exact_mod_cast hL
  have e : lists a b c = (fun x : ℤ => (x % a, x % b, x % c)) ''
      (Finset.Ico (0 : ℤ) (a.lcm (b.lcm c) : ℕ) : Set ℤ) := by
    ext t
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨x % (a.lcm (b.lcm c) : ℕ), ?_, (list_eq_iff a b c _ _).2 ?_⟩
      · rw [Finset.coe_Ico]
        exact ⟨Int.emod_nonneg _ hz.ne', Int.emod_lt_of_pos _ hz⟩
      · exact Int.modEq_iff_dvd.1 (Int.mod_modEq x _).symm
    · rintro ⟨x, -, rfl⟩
      exact ⟨x, rfl⟩
  rw [e, Set.InjOn.ncard_image, Set.ncard_coe_finset, Int.card_Ico, sub_zero, Int.toNat_natCast]
  intro x hx y hy h
  rw [Finset.coe_Ico] at hx hy
  have h1 := Int.modEq_iff_dvd.2 ((list_eq_iff a b c x y).1 h)
  have h2 : y % (a.lcm (b.lcm c) : ℕ) = x % (a.lcm (b.lcm c) : ℕ) := h1
  rw [Int.emod_eq_of_lt hx.1 hx.2, Int.emod_eq_of_lt hy.1 hy.2] at h2
  exact h2.symm

/-- Drill `dev.ring.crt.family.many-ideals/lists-of-remainders`. The numbers of lists for the four
rows. In general two integers have the same list exactly when their difference is divisible by all
three moduli, that is, by their least common multiple, and this is the number of lists. It is the
product of the moduli in the first row and in no other. -/
theorem lists_of_remainders :
    ((lists 2 3 5).ncard = 30 ∧ (lists 10 14 35).ncard = 70 ∧ (lists 4 6 9).ncard = 36 ∧
      (lists 2 4 8).ncard = 8) ∧
    (∀ (a b c : ℕ) (x y : ℤ), ((x % a, x % b, x % c) = (y % a, y % b, y % c) ↔
        (a : ℤ) ∣ x - y ∧ (b : ℤ) ∣ x - y ∧ (c : ℤ) ∣ x - y) ∧
      ((x % a, x % b, x % c) = (y % a, y % b, y % c) ↔
        ((a.lcm (b.lcm c) : ℕ) : ℤ) ∣ x - y)) ∧
    (∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → (lists a b c).ncard = a.lcm (b.lcm c)) ∧
    (2 * 3 * 5 = 30 ∧ 10 * 14 * 35 ≠ 70 ∧ 4 * 6 * 9 ≠ 36 ∧ 2 * 4 * 8 ≠ 8) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun a b c x y => ⟨?_, list_eq_iff a b c x y⟩, lists_card, by norm_num⟩
  iterate 4 rw [lists_card _ _ _ (by norm_num) (by norm_num) (by norm_num)]; decide
  rw [list_eq_iff]
  simp only [Int.natCast_dvd, Nat.lcm_dvd_iff]

/-- Drill `dev.ring.crt.family.many-ideals/same-list`. For all two-sided ideals of every ring the three
equations hold exactly when `x - y` lies in `I ∩ J ∩ K`, and the first says that `x - y ∈ I`, the
second that `x - y ∈ J`, the third that `x - y ∈ K`. The other three conditions are different ones: in
`ℤ` with `(2)`, `(4)`, `(4)` the pair `2, 0` has its difference in the sum and different classes; the
pair `4, 0` has the same classes, though `4` is not in the product `(32)` and is not `0`. A difference
in the product always gives the same classes, and the same classes give a difference in the sum. -/
theorem same_list :
    (∀ (R : Type*) [Ring R] (I J K : TwoSidedIdeal R) (x y : R),
      ((coset x I = coset y I ∧ coset x J = coset y J ∧ coset x K = coset y K) ↔
        x - y ∈ I ⊓ J ⊓ K) ∧
      (coset x I = coset y I ↔ x - y ∈ I) ∧
      (x - y ∈ prod₃ I J K →
        coset x I = coset y I ∧ coset x J = coset y J ∧ coset x K = coset y K) ∧
      (coset x I = coset y I ∧ coset x J = coset y J ∧ coset x K = coset y K →
        x - y ∈ I ⊔ J ⊔ K)) ∧
    (∃ I J K : TwoSidedIdeal ℤ,
      (∃ x y : ℤ, x - y ∈ I ⊔ J ⊔ K ∧ x - y ∈ I ∧ x - y ∉ J ∧
        ¬ (coset x I = coset y I ∧ coset x J = coset y J ∧ coset x K = coset y K)) ∧
      (∃ x y : ℤ, (coset x I = coset y I ∧ coset x J = coset y J ∧ coset x K = coset y K) ∧
        x - y ∉ prod₃ I J K ∧ x ≠ y)) := by
  refine ⟨fun R _ I J K x y => ?_, mult 2, mult 4, mult 4, ⟨2, 0, ?_⟩, 4, 0, ?_⟩
  · simp only [coset_eq_iff, TwoSidedIdeal.mem_inf, and_assoc, true_and]
    refine ⟨fun h => ?_, fun h => TwoSidedIdeal.mem_sup_left (TwoSidedIdeal.mem_sup_left h.1)⟩
    have hp : ∀ z ∈ prod₃ I J K, z ∈ I ∧ z ∈ J ∧ z ∈ K := by
      intro z hz
      induction hz using AddSubgroup.closure_induction with
      | mem z hz =>
        obtain ⟨i, hi, j, hj, k, hk, rfl⟩ := hz
        exact ⟨I.mul_mem_right _ _ (I.mul_mem_right _ _ hi),
          J.mul_mem_right _ _ (J.mul_mem_left _ _ hj), K.mul_mem_left _ _ hk⟩
      | zero => exact ⟨I.zero_mem, J.zero_mem, K.zero_mem⟩
      | add a b _ _ ha hb =>
        exact ⟨I.add_mem ha.1 hb.1, J.add_mem ha.2.1 hb.2.1, K.add_mem ha.2.2 hb.2.2⟩
      | neg a _ ha => exact ⟨I.neg_mem ha.1, J.neg_mem ha.2.1, K.neg_mem ha.2.2⟩
    exact hp _ h
  · simp only [coset_eq_iff]
    refine ⟨TwoSidedIdeal.mem_sup_left (TwoSidedIdeal.mem_sup_left ?_), ?_, ?_, ?_⟩ <;>
      simp only [mem_mult] <;> norm_num
  · simp only [coset_eq_iff]
    refine ⟨by simp only [mem_mult]; norm_num, fun h => ?_, by norm_num⟩
    have hp : ∀ z ∈ prod₃ (mult 2) (mult 4) (mult 4), (32 : ℤ) ∣ z := by
      intro z hz
      induction hz using AddSubgroup.closure_induction with
      | mem z hz =>
        obtain ⟨i, hi, j, hj, k, hk, rfl⟩ := hz
        rw [mem_mult] at hi hj hk
        exact mul_dvd_mul (mul_dvd_mul hi hj) hk
      | zero => exact dvd_zero _
      | add a b _ _ ha hb => exact dvd_add ha hb
      | neg a _ ha => exact (dvd_neg).2 ha
    exact absurd (hp _ h) (by norm_num)

/-! ### One in one place, zero in the others -/

/-- Drill `dev.ring.crt.family.many-ideals/three-four-five`. The smallest positive integers of the three
rows are `40`, `45` and `36`. The first multiples of `20`, `15` and `12` leave the remainders of the
explanation, and the sum `121` leaves `1` in all three places. -/
theorem three_four_five :
    (IsLeast {n : ℤ | 0 < n ∧ n % 3 = 1 ∧ n % 4 = 0 ∧ n % 5 = 0} 40 ∧
      IsLeast {n : ℤ | 0 < n ∧ n % 4 = 1 ∧ n % 3 = 0 ∧ n % 5 = 0} 45 ∧
      IsLeast {n : ℤ | 0 < n ∧ n % 5 = 1 ∧ n % 3 = 0 ∧ n % 4 = 0} 36) ∧
    ((∀ n : ℤ, n % 4 = 0 ∧ n % 5 = 0 ↔ 20 ∣ n) ∧ (∀ n : ℤ, n % 3 = 0 ∧ n % 5 = 0 ↔ 15 ∣ n) ∧
      (∀ n : ℤ, n % 3 = 0 ∧ n % 4 = 0 ↔ 12 ∣ n)) ∧
    ([20, 40, 60].map (· % 3) = [2, 1, 0] ∧ [15, 30, 45, 60].map (· % 4) = [3, 2, 1, 0] ∧
      [12, 24, 36, 48, 60].map (· % 5) = [2, 4, 1, 3, 0]) ∧
    (40 + 45 + 36 = 121 ∧ 121 % 3 = 1 ∧ 121 % 4 = 1 ∧ 121 % 5 = 1) := by
  refine ⟨⟨⟨by simp, ?_⟩, ⟨by simp, ?_⟩, ⟨by simp, ?_⟩⟩, ⟨?_, ?_, ?_⟩, by decide, by norm_num⟩
  · rintro n ⟨h0, h1, h2, h3⟩; omega
  · rintro n ⟨h0, h1, h2, h3⟩; omega
  · rintro n ⟨h0, h1, h2, h3⟩; omega
  all_goals intro n; omega

/-- Drill `dev.ring.crt.family.many-ideals/product-of-two`. In every ring `yz` is `1` modulo `I` and lies
in `J` and in `K`, and `y` and `z` are `1` modulo `I`. Modulo `I` the element `y + z` is `1 + 1`, `bc` is
`0` and `1 - bc` is `1`. In `ℤ` with the ideals `(3)`, `(5)`, `(7)` and `1 = 6 - 5 = 15 - 14` none of the
other three does what is asked: `y + z` and `bc` fail already modulo `I`, and `y + z` is not `0` modulo
`J` or `K`; `1 - bc` is not `0` modulo `J`. -/
theorem product_of_two :
    (∀ (R : Type*) [Ring R] (I J K : TwoSidedIdeal R) (b c y z : R), b ∈ I → c ∈ I → y ∈ J → z ∈ K →
      1 = b + y → 1 = c + z →
        (y * z - 1 ∈ I ∧ y * z ∈ J ∧ y * z ∈ K) ∧ (y - 1 ∈ I ∧ z - 1 ∈ I) ∧
        (y + z - (1 + 1) ∈ I ∧ b * c ∈ I ∧ 1 - b * c - 1 ∈ I)) ∧
    (∃ (I J K : TwoSidedIdeal ℤ) (b c y z : ℤ), b ∈ I ∧ c ∈ I ∧ y ∈ J ∧ z ∈ K ∧
      1 = b + y ∧ 1 = c + z ∧
        (y + z - 1 ∉ I ∧ y + z ∉ J ∧ y + z ∉ K) ∧ b * c - 1 ∉ I ∧ 1 - b * c ∉ J) := by
  refine ⟨fun R _ I J K b c y z hb hc hy hz h h' => ?_, mult 3, mult 5, mult 7, 6, 15, -5, -14, ?_⟩
  · have hy1 : y - 1 ∈ I := by rw [h, sub_add_cancel_right]; exact I.neg_mem hb
    have hz1 : z - 1 ∈ I := by rw [h', sub_add_cancel_right]; exact I.neg_mem hc
    refine ⟨⟨?_, J.mul_mem_right _ _ hy, K.mul_mem_left _ _ hz⟩, ⟨hy1, hz1⟩, ?_,
      I.mul_mem_left _ _ hc, ?_⟩
    · rw [show y * z - 1 = y * (z - 1) + (y - 1) by noncomm_ring]
      exact I.add_mem (I.mul_mem_left _ _ hz1) hy1
    · rw [show y + z - (1 + 1) = (y - 1) + (z - 1) by abel]
      exact I.add_mem hy1 hz1
    · rw [show 1 - b * c - 1 = -(b * c) by abel]
      exact I.neg_mem (I.mul_mem_left _ _ hc)
  · simp only [mem_mult]; norm_num

/-- Drill `dev.ring.crt.family.many-ideals/all-three-together`. The first three lines follow in every ring
with `I + J + K = R`: `1` can be written as `i + j + k`, and for every such way `j + k`, `i + k` and `i + j`
are `1` modulo `I`, `J` and `K`. The last line does not follow: for the multiples of `6`, `10` and `15` in
`ℤ` and `1 = 6 + 10 - 15` the element `j + k = -5` is `0` neither modulo `J` nor modulo `K`, and for the
remainders `0, 1, 0` the element `x` of that line is not what it should be. There the claim itself is
false: no integer is `0` modulo `6` and `1` modulo `10`, for it would be even and odd. -/
theorem all_three_together :
    (∀ (R : Type*) [Ring R] (I J K : TwoSidedIdeal R), I ⊔ J ⊔ K = ⊤ →
      (∃ i ∈ I, ∃ j ∈ J, ∃ k ∈ K, 1 = i + j + k) ∧
      (∀ i ∈ I, ∀ j ∈ J, ∀ k ∈ K, 1 = i + j + k →
        (j + k = 1 - i ∧ j + k - 1 ∈ I) ∧ i + k - 1 ∈ J ∧ i + j - 1 ∈ K)) ∧
    (∃ I J K : TwoSidedIdeal ℤ, I = mult 6 ∧ J = mult 10 ∧ K = mult 15 ∧ I ⊔ J ⊔ K = ⊤ ∧
      (∃ i ∈ I, ∃ j ∈ J, ∃ k ∈ K, i = 6 ∧ j = 10 ∧ k = -15 ∧ 1 = i + j + k ∧ j + k = -5 ∧
        j + k ∉ J ∧ j + k ∉ K ∧
        ∃ a b c : ℤ, a = 0 ∧ b = 1 ∧ c = 0 ∧
          ¬ (a * (j + k) + b * (i + k) + c * (i + j) - a ∈ I ∧
            a * (j + k) + b * (i + k) + c * (i + j) - b ∈ J ∧
            a * (j + k) + b * (i + k) + c * (i + j) - c ∈ K)) ∧
      (∀ x : ℤ, x - 0 ∈ I → x - 1 ∈ J → Even x ∧ Odd x) ∧
      ¬ ∃ x : ℤ, x - 0 ∈ I ∧ x - 1 ∈ J ∧ x - 0 ∈ K) := by
  refine ⟨fun R _ I J K h => ⟨?_, ?_⟩, mult 6, mult 10, mult 15, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · obtain ⟨s, hs, k, hk, e⟩ := (sup_eq_top_iff _ _).1 h
    obtain ⟨i, hi, j, hj, rfl⟩ := TwoSidedIdeal.mem_sup.1 hs
    exact ⟨i, hi, j, hj, k, hk, e.symm⟩
  · intro i hi j hj k hk e
    refine ⟨⟨by rw [e]; abel, ?_⟩, ?_, ?_⟩
    · rw [e, show j + k - (i + j + k) = -i by abel]; exact I.neg_mem hi
    · rw [e, show i + k - (i + j + k) = -j by abel]; exact J.neg_mem hj
    · rw [e, show i + j - (i + j + k) = -k by abel]; exact K.neg_mem hk
  · exact (sup_eq_top_iff _ _).2 ⟨16, TwoSidedIdeal.mem_sup.2
      ⟨6, by simp, 10, by simp, by norm_num⟩, -15, by simp, by norm_num⟩
  · refine ⟨6, by simp, 10, by simp, -15, by simp, rfl, rfl, rfl, by norm_num, by norm_num, ?_, ?_,
      0, 1, 0, rfl, rfl, rfl, ?_⟩ <;> simp only [mem_mult] <;> norm_num
  · intro x h h'
    rw [mem_mult] at h h'
    exact ⟨Int.even_iff.2 (by omega), Int.odd_iff.2 (by omega)⟩
  · rintro ⟨x, h, h', -⟩
    rw [mem_mult] at h h'
    omega

/-! ### Which conditions are enough? -/

/-- The remainders on division by `a`, `b` and `c` can be prescribed in any way. -/
def Free (a b c : ℕ) : Prop :=
  ∀ r s t : ℕ, r < a → s < b → t < c → ∃ x : ℤ, x % a = r ∧ x % b = s ∧ x % c = t

/-- If the remainders `1` and `0` occur together whenever they make sense, the moduli are coprime. -/
theorem coprime_of_free (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (h : ∀ r s : ℕ, r < a → s < b → ∃ x : ℤ, x % a = r ∧ x % b = s) : a.Coprime b := by
  by_contra hd
  have h0 : 0 < a.gcd b := Nat.gcd_pos_of_pos_left _ ha
  have h1 : a.gcd b ≤ a := Nat.gcd_le_left _ ha
  have hd' : a.gcd b ≠ 1 := hd
  obtain ⟨x, hx, hy⟩ := h 1 0 (by omega) hb
  have d1 : ((a.gcd b : ℕ) : ℤ) ∣ x - 1 :=
    (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left a b)).trans
      (by simpa using Int.dvd_self_sub_of_emod_eq hx)
  have d2 : ((a.gcd b : ℕ) : ℤ) ∣ x :=
    (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right a b)).trans (Int.dvd_of_emod_eq_zero hy)
  have d3 : ((a.gcd b : ℕ) : ℤ) ∣ 1 := by simpa using dvd_sub d2 d1
  exact hd' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) d3)

/-- For positive moduli this holds exactly when any two of them are coprime. -/
theorem free_iff (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Free a b c ↔ a.Coprime b ∧ a.Coprime c ∧ b.Coprime c := by
  constructor
  · intro h
    refine ⟨coprime_of_free a b ha hb fun r s hr hs => ?_,
      coprime_of_free a c ha hc fun r s hr hs => ?_, coprime_of_free b c hb hc fun r s hr hs => ?_⟩
    · obtain ⟨x, h1, h2, -⟩ := h r s 0 hr hs hc
      exact ⟨x, h1, h2⟩
    · obtain ⟨x, h1, -, h2⟩ := h r 0 s hr hb hs
      exact ⟨x, h1, h2⟩
    · obtain ⟨x, -, h1, h2⟩ := h 0 r s ha hr hs
      exact ⟨x, h1, h2⟩
  · rintro ⟨hab, hac, hbc⟩ r s t hr hs ht
    obtain ⟨u, hu, hu'⟩ := Nat.chineseRemainder hab r s
    obtain ⟨v, hv, hv'⟩ := Nat.chineseRemainder (hac.mul_left hbc) u t
    have h1 : v % a = r := Eq.trans ((Nat.ModEq.of_mul_right b hv).trans hu) (Nat.mod_eq_of_lt hr)
    have h2 : v % b = s := Eq.trans ((Nat.ModEq.of_mul_left a hv).trans hu') (Nat.mod_eq_of_lt hs)
    have h3 : v % c = t := Eq.trans hv' (Nat.mod_eq_of_lt ht)
    exact ⟨v, by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩

/-- Drill `dev.ring.crt.family.many-ideals/lists-of-moduli`. For `4, 9, 25` and for `6, 35, 143` the
remainders can be prescribed in any way, for `2, 3, 4` and `6, 10, 15` they cannot. In general, for three
positive moduli, this is so exactly when any two are coprime. The factorisations and common factors are
those of the explanation, and no integer leaves `0` on division by `2` and `1` on division by `4`. -/
theorem lists_of_moduli :
    (Free 4 9 25 ∧ Free 6 35 143 ∧ ¬ Free 2 3 4 ∧ ¬ Free 6 10 15) ∧
    (∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      (Free a b c ↔ a.Coprime b ∧ a.Coprime c ∧ b.Coprime c)) ∧
    (4 = 2 ^ 2 ∧ 9 = 3 ^ 2 ∧ 25 = 5 ^ 2 ∧ 6 = 2 * 3 ∧ 35 = 5 * 7 ∧ 143 = 11 * 13) ∧
    (¬ ∃ x : ℤ, x % 2 = 0 ∧ x % 4 = 1) ∧
    (Nat.gcd 2 4 = 2 ∧ Nat.gcd 6 10 = 2 ∧ Nat.gcd 6 15 = 3 ∧ Nat.gcd 10 15 = 5 ∧
      Nat.gcd 6 (Nat.gcd 10 15) = 1) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, free_iff, by norm_num, by omega, by decide⟩ <;>
    rw [free_iff _ _ _ (by norm_num) (by norm_num) (by norm_num)] <;> decide

/-- Drill `dev.ring.crt.family.many-ideals/what-must-hold`. In every ring, if all lists occur, then
`I + J`, `I + (J ∩ K)` and `I + J + K` are the ring. The last two options may fail: for the multiples of
`2`, `3` and `5` in `ℤ` all lists occur, `(I ∩ J) + (J ∩ K)` is not `ℤ`, and `30` lies in the
intersection. In general `(I ∩ J) + (J ∩ K)` lies in `J`, so it is `R` only if `J = R`; and
`I ∩ J ∩ K = 0` says that different elements have different lists. -/
theorem what_must_hold :
    (∀ (R : Type*) [Ring R] (I J K : TwoSidedIdeal R),
      ((∀ a b c : R, ∃ x, x - a ∈ I ∧ x - b ∈ J ∧ x - c ∈ K) →
        I ⊔ J = ⊤ ∧ I ⊔ (J ⊓ K) = ⊤ ∧ I ⊔ J ⊔ K = ⊤) ∧
      ((I ⊓ J) ⊔ (J ⊓ K) ≤ J ∧ ((I ⊓ J) ⊔ (J ⊓ K) = ⊤ → J = ⊤)) ∧
      (I ⊓ J ⊓ K = ⊥ ↔ ∀ x y : R, x - y ∈ I → x - y ∈ J → x - y ∈ K → x = y)) ∧
    (∃ I J K : TwoSidedIdeal ℤ, I = mult 2 ∧ J = mult 3 ∧ K = mult 5 ∧
      (∀ a b c : ℤ, ∃ x, x - a ∈ I ∧ x - b ∈ J ∧ x - c ∈ K) ∧
      (I ⊓ J) ⊔ (J ⊓ K) ≠ ⊤ ∧ 30 ∈ I ⊓ J ⊓ K ∧ I ⊓ J ⊓ K ≠ ⊥) := by
  have h30 : (30 : ℤ) ∈ mult 2 ⊓ mult 3 ⊓ mult 5 := by
    simp only [TwoSidedIdeal.mem_inf, mem_mult]; norm_num
  refine ⟨fun R _ I J K => ⟨fun h => ?_, ⟨sum_le I J K, fun h => top_le_iff.1 (h ▸ sum_le I J K)⟩, ?_⟩,
    mult 2, mult 3, mult 5, rfl, rfl, rfl, fun a b c => ⟨15 * a + 10 * b + 6 * c, ?_⟩, fun h => ?_,
    h30, fun h => ?_⟩
  · obtain ⟨x, hx, hj, hk⟩ := h 1 0 0
    rw [sub_zero] at hj hk
    have key : I ⊔ (J ⊓ K) = ⊤ := (sup_eq_top_iff _ _).2
      ⟨-(x - 1), I.neg_mem hx, x, ⟨hj, hk⟩, by abel⟩
    have h2 : I ⊔ J = ⊤ := top_le_iff.1 (key ▸ sup_le_sup_left inf_le_left I)
    exact ⟨h2, key, by rw [h2, top_sup_eq]⟩
  · constructor
    · intro h x y hi hj hk
      have : x - y ∈ I ⊓ J ⊓ K := ⟨⟨hi, hj⟩, hk⟩
      rw [h, TwoSidedIdeal.mem_bot] at this
      exact sub_eq_zero.1 this
    · intro h
      ext x
      rw [TwoSidedIdeal.mem_bot]
      constructor
      · rintro ⟨⟨hi, hj⟩, hk⟩
        exact h x 0 (by rwa [sub_zero]) (by rwa [sub_zero]) (by rwa [sub_zero])
      · rintro rfl
        exact TwoSidedIdeal.zero_mem _
  · simp only [mem_mult]; omega
  · have : (1 : ℤ) ∈ mult 3 := by
      apply sum_le (mult 2) (mult 3) (mult 5)
      rw [h]; exact TwoSidedIdeal.mem_top ℤ
    rw [mem_mult] at this
    omega
  · rw [h, TwoSidedIdeal.mem_bot] at h30
    omega

/-! ### From the weights to the answer -/

/-- Drill `dev.ring.crt.family.many-ideals/with-given-weights`. The numbers `40`, `45`, `36` leave the
remainders that the question says, and in each row exactly one integer from `0` to `59` has the given
remainders: `59`, `57` and `34`. For all `a, b, c` the number `40a + 45b + 36c` has the same remainders as
`a`, `b`, `c`; the three sums and the multiples of `60` are those of the explanation; and `-1` leaves
`2, 3, 4`. -/
theorem with_given_weights :
    ((40 % 3 = 1 ∧ 40 % 4 = 0 ∧ 40 % 5 = 0) ∧ (45 % 3 = 0 ∧ 45 % 4 = 1 ∧ 45 % 5 = 0) ∧
      (36 % 3 = 0 ∧ 36 % 4 = 0 ∧ 36 % 5 = 1)) ∧
    ((∀ n : ℤ, 0 ≤ n ∧ n ≤ 59 ∧ n % 3 = 2 ∧ n % 4 = 3 ∧ n % 5 = 4 ↔ n = 59) ∧
      (∀ n : ℤ, 0 ≤ n ∧ n ≤ 59 ∧ n % 3 = 0 ∧ n % 4 = 1 ∧ n % 5 = 2 ↔ n = 57) ∧
      (∀ n : ℤ, 0 ≤ n ∧ n ≤ 59 ∧ n % 3 = 1 ∧ n % 4 = 2 ∧ n % 5 = 4 ↔ n = 34)) ∧
    (∀ a b c : ℤ, (a * 40 + b * 45 + c * 36) % 3 = a % 3 ∧ (a * 40 + b * 45 + c * 36) % 4 = b % 4 ∧
      (a * 40 + b * 45 + c * 36) % 5 = c % 5) ∧
    (2 * 40 + 3 * 45 + 4 * 36 = 359 ∧ 45 + 2 * 36 = 117 ∧ 40 + 2 * 45 + 4 * 36 = 274) ∧
    (359 - 5 * 60 = 59 ∧ 117 - 60 = 57 ∧ 274 - 4 * 60 = 34) ∧
    ((-1 : ℤ) % 3 = 2 ∧ (-1 : ℤ) % 4 = 3 ∧ (-1 : ℤ) % 5 = 4) := by
  refine ⟨by norm_num, ⟨?_, ?_, ?_⟩, ?_, by norm_num, by norm_num, by norm_num⟩
  · intro n; omega
  · intro n; omega
  · intro n; omega
  · intro a b c; omega

/-- Drill `dev.ring.crt.family.many-ideals/sum-of-weights`. In every ring `e + f + g - 1` lies in all
three ideals. For the moduli `3`, `4`, `5` and the numbers `40`, `45`, `36` the sum is `121`, which is not
`1`, does not lie in the intersection, and is not `3` modulo any of the three ideals. -/
theorem sum_of_weights :
    (∀ (R : Type*) [Ring R] (I J K : TwoSidedIdeal R) (e f g : R),
      e - 1 ∈ I → e ∈ J → e ∈ K → f - 1 ∈ J → f ∈ I → f ∈ K → g - 1 ∈ K → g ∈ I → g ∈ J →
        e + f + g - 1 ∈ I ⊓ J ⊓ K) ∧
    (∃ (I J K : TwoSidedIdeal ℤ) (e f g : ℤ), I = mult 3 ∧ J = mult 4 ∧ K = mult 5 ∧
      e = 40 ∧ f = 45 ∧ g = 36 ∧
      (e - 1 ∈ I ∧ e ∈ J ∧ e ∈ K) ∧ (f - 1 ∈ J ∧ f ∈ I ∧ f ∈ K) ∧ (g - 1 ∈ K ∧ g ∈ I ∧ g ∈ J) ∧
      e + f + g = 121 ∧ e + f + g ≠ 1 ∧ e + f + g ∉ I ⊓ J ⊓ K ∧
      e + f + g - 3 ∉ I ∧ e + f + g - 3 ∉ J ∧ e + f + g - 3 ∉ K) := by
  refine ⟨fun R _ I J K e f g e1 ej ek f1 fi fk g1 gi gj => ⟨⟨?_, ?_⟩, ?_⟩,
    mult 3, mult 4, mult 5, 40, 45, 36, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · change e + f + g - 1 ∈ I
    rw [show e + f + g - 1 = (e - 1) + f + g by abel]
    exact I.add_mem (I.add_mem e1 fi) gi
  · change e + f + g - 1 ∈ J
    rw [show e + f + g - 1 = e + (f - 1) + g by abel]
    exact J.add_mem (J.add_mem ej f1) gj
  · change e + f + g - 1 ∈ K
    rw [show e + f + g - 1 = e + f + (g - 1) by abel]
    exact K.add_mem (K.add_mem ek fk) g1
  · simp only [TwoSidedIdeal.mem_inf, mem_mult]; norm_num

/-! ### Product or intersection -/

section Triangular

variable (k : Type*) [Field k]

/-- The ring of the upper triangular `2 × 2` matrices over `k`. -/
def upper : Subring (Matrix (Fin 2) (Fin 2) k) where
  carrier := {m | m 1 0 = 0}
  mul_mem' {a b} ha hb := by
    change (a * b) 1 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, show a 1 0 = 0 from ha, show b 1 0 = 0 from hb]
    simp
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    change a 1 0 + b 1 0 = 0
    rw [show a 1 0 = 0 from ha, show b 1 0 = 0 from hb, add_zero]
  zero_mem' := rfl
  neg_mem' {a} ha := by
    change -(a 1 0) = 0
    rw [show a 1 0 = 0 from ha, neg_zero]

variable {k}

theorem mul_diag (m n : upper k) : (m * n).1 0 0 = m.1 0 0 * n.1 0 0 ∧
    (m * n).1 1 1 = m.1 1 1 * n.1 1 1 ∧ (m * n).1 0 1 = m.1 0 0 * n.1 0 1 + m.1 0 1 * n.1 1 1 := by
  have hm : m.1 1 0 = 0 := m.2
  have hn : n.1 1 0 = 0 := n.2
  change (m.1 * n.1) 0 0 = _ ∧ (m.1 * n.1) 1 1 = _ ∧ (m.1 * n.1) 0 1 = _
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hm, hn]
  simp

variable (k)

/-- The matrices whose upper left entry is `0`. -/
def topLeft : TwoSidedIdeal (upper k) :=
  .mk' {m | m.1 0 0 = 0} rfl
    (fun {x y} hx hy => by
      change x.1 0 0 + y.1 0 0 = 0
      rw [show x.1 0 0 = 0 from hx, show y.1 0 0 = 0 from hy, add_zero])
    (fun {x} hx => by change -(x.1 0 0) = 0; rw [show x.1 0 0 = 0 from hx, neg_zero])
    (fun {x y} hy => (mul_diag x y).1.trans (by rw [show y.1 0 0 = 0 from hy, mul_zero]))
    (fun {x y} hx => (mul_diag x y).1.trans (by rw [show x.1 0 0 = 0 from hx, zero_mul]))

/-- The matrices whose lower right entry is `0`. -/
def lowerRight : TwoSidedIdeal (upper k) :=
  .mk' {m | m.1 1 1 = 0} rfl
    (fun {x y} hx hy => by
      change x.1 1 1 + y.1 1 1 = 0
      rw [show x.1 1 1 = 0 from hx, show y.1 1 1 = 0 from hy, add_zero])
    (fun {x} hx => by change -(x.1 1 1) = 0; rw [show x.1 1 1 = 0 from hx, neg_zero])
    (fun {x y} hy => (mul_diag x y).2.1.trans (by rw [show y.1 1 1 = 0 from hy, mul_zero]))
    (fun {x y} hx => (mul_diag x y).2.1.trans (by rw [show x.1 1 1 = 0 from hx, zero_mul]))

theorem mem_topLeft (m : upper k) : m ∈ topLeft k ↔ m.1 0 0 = 0 :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ m

theorem mem_lowerRight (m : upper k) : m ∈ lowerRight k ↔ m.1 1 1 = 0 :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ m

/-- The matrix with a single `1` in the upper right corner. -/
def corner : upper k := ⟨!![0, 1; 0, 0], rfl⟩

theorem triangular_facts : topLeft k ⊔ lowerRight k = ⊤ ∧
    prod (topLeft k) (lowerRight k) = ⊥ ∧
    corner k ∈ prod (lowerRight k) (topLeft k) ∧
    corner k ∈ topLeft k ∧ corner k ∈ lowerRight k ∧ corner k ≠ 0 := by
  refine ⟨(sup_eq_top_iff _ _).2 ⟨⟨!![0, 0; 0, 1], rfl⟩, by simp [mem_topLeft],
      ⟨!![1, 0; 0, 0], rfl⟩, by simp [mem_lowerRight], ?_⟩, ?_, ?_,
      by simp [mem_topLeft, corner], by simp [mem_lowerRight, corner], fun h => ?_⟩
  · apply Subtype.ext
    change !![(0 : k), 0; 0, 1] + !![1, 0; 0, 0] = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · rw [prod, AddSubgroup.closure_eq_bot_iff]
    rintro _ ⟨i, hi, j, hj, rfl⟩
    rw [mem_topLeft] at hi
    rw [mem_lowerRight] at hj
    obtain ⟨h0, h1, h2⟩ := mul_diag i j
    have h3 : (i * j).1 1 0 = 0 := (i * j).2
    rw [hi, zero_mul] at h0
    rw [hj, mul_zero] at h1
    rw [hi, hj, zero_mul, mul_zero, add_zero] at h2
    apply Subtype.ext
    ext a b
    fin_cases a <;> fin_cases b
    exacts [h0, h2, h3, h1]
  · refine AddSubgroup.subset_closure ⟨⟨!![1, 0; 0, 0], rfl⟩, by simp [mem_lowerRight], corner k,
      by simp [mem_topLeft, corner], ?_⟩
    apply Subtype.ext
    change !![(0 : k), 1; 0, 0] = !![1, 0; 0, 0] * !![0, 1; 0, 0]
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  · have := congrFun (congrFun (congrArg Subtype.val h) 0) 1
    exact one_ne_zero (α := k) this

end Triangular

/-- Drill `dev.ring.crt.family.many-ideals/without-commuting`. In every ring `I + J = R` gives
`I ∩ J = IJ + JI`. With `1 = a + b` and `x` in both ideals, `x = ax + bx` with `ax ∈ IJ` and `bx ∈ JI`. In the
upper triangular `2 × 2` matrices over any field take the matrices with upper left entry `0` and those
with lower right entry `0`. They fill the ring together, their product in this order is `0`, their
intersection is not, and the product in the other order is not `0`. So `IJ` alone fails, `JI` alone
fails (with the two ideals exchanged), and `IJ = JI` fails. -/
theorem without_commuting :
    (∀ (R : Type*) [Ring R] (I J : TwoSidedIdeal R), I ⊔ J = ⊤ →
      ((I ⊓ J : TwoSidedIdeal R) : Set R) = (prod I J ⊔ prod J I : AddSubgroup R)) ∧
    (∀ (R : Type*) [Ring R] (I J : TwoSidedIdeal R) (a b x : R), a ∈ I → b ∈ J → 1 = a + b →
      x ∈ I → x ∈ J → x = a * x + b * x ∧ a * x ∈ prod I J ∧ b * x ∈ prod J I) ∧
    (∀ (k : Type*) [Field k], ∃ I J : TwoSidedIdeal (upper k),
      (∀ m : upper k, m ∈ I ↔ m.1 0 0 = 0) ∧ (∀ m : upper k, m ∈ J ↔ m.1 1 1 = 0) ∧
      I ⊔ J = ⊤ ∧ J ⊔ I = ⊤ ∧ prod I J = ⊥ ∧ I ⊓ J ≠ ⊥ ∧
      ((I ⊓ J : TwoSidedIdeal (upper k)) : Set (upper k)) ≠ prod I J ∧
      ((J ⊓ I : TwoSidedIdeal (upper k)) : Set (upper k)) ≠ prod I J ∧
      prod I J ≠ prod J I) := by
  refine ⟨fun R _ I J h => ?_, fun R _ => split, fun k _ => ?_⟩
  · obtain ⟨a, ha, b, hb, e⟩ := (sup_eq_top_iff _ _).1 h
    ext x
    constructor
    · rintro ⟨hi, hj⟩
      obtain ⟨e1, h1, h2⟩ := split I J a b x ha hb e.symm hi hj
      rw [e1]
      exact AddSubgroup.add_mem_sup h1 h2
    · intro hx
      obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 hx
      have h1 := prod_le I J y hy
      have h2 := prod_le J I z hz
      exact ⟨I.add_mem h1.1 h2.2, J.add_mem h1.2 h2.1⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := triangular_facts k
    have hne : corner k ∉ prod (topLeft k) (lowerRight k) := by
      rw [h2, AddSubgroup.mem_bot]; exact h6
    refine ⟨topLeft k, lowerRight k, mem_topLeft k, mem_lowerRight k, h1, by rw [sup_comm, h1], h2,
      fun h => h6 ?_, fun h => hne ?_, fun h => hne ?_, fun h => hne (h ▸ h3)⟩
    · rw [← TwoSidedIdeal.mem_bot, ← h]; exact ⟨h4, h5⟩
    · rw [← SetLike.mem_coe, ← h]; exact ⟨h4, h5⟩
    · rw [← SetLike.mem_coe, ← h]; exact ⟨h5, h4⟩

/-- Two positive integers with the same multiples are equal. -/
theorem span_nat_inj (m n : ℕ) :
    Ideal.span {(m : ℤ)} = Ideal.span {(n : ℤ)} ↔ n = m := by
  rw [Ideal.span_singleton_eq_span_singleton, Int.associated_iff_natAbs]
  simp [eq_comm]

/-- In `ℤ` the intersection belongs to the least common multiple. -/
theorem span_inf (a b : ℕ) :
    Ideal.span {(a : ℤ)} ⊓ Ideal.span {(b : ℤ)} = Ideal.span {((a.lcm b : ℕ) : ℤ)} := by
  ext x
  simp only [Ideal.mem_inf, Ideal.mem_span_singleton, Int.natCast_dvd, Nat.lcm_dvd_iff]

/-- In `ℤ` the product belongs to the product. -/
theorem span_mul (a b : ℕ) :
    Ideal.span {(a : ℤ)} * Ideal.span {(b : ℤ)} = Ideal.span {((a * b : ℕ) : ℤ)} := by
  rw [Ideal.span_singleton_mul_span_singleton, Nat.cast_mul]

/-- Drill `dev.ring.crt.family.many-ideals/generators`. The only positive integers whose multiples are
`(4) ∩ (6)`, `(4)(6)`, `(4) ∩ (9)` and `(4)(9)` are `12`, `24`, `36` and `36`. For all natural numbers
`a` and `b` the intersection belongs to the least common multiple and the product to the product, and
these are positive if `a` and `b` are; `(0) ∩ (4)` is not the multiples of a positive integer. -/
theorem generators :
    ((∀ n : ℕ, 0 < n → (Ideal.span {(4 : ℤ)} ⊓ Ideal.span {6} = Ideal.span {(n : ℤ)} ↔ n = 12)) ∧
      (∀ n : ℕ, 0 < n → (Ideal.span {(4 : ℤ)} * Ideal.span {6} = Ideal.span {(n : ℤ)} ↔ n = 24)) ∧
      (∀ n : ℕ, 0 < n → (Ideal.span {(4 : ℤ)} ⊓ Ideal.span {9} = Ideal.span {(n : ℤ)} ↔ n = 36)) ∧
      (∀ n : ℕ, 0 < n → (Ideal.span {(4 : ℤ)} * Ideal.span {9} = Ideal.span {(n : ℤ)} ↔ n = 36))) ∧
    (∀ a b : ℕ,
      Ideal.span {(a : ℤ)} ⊓ Ideal.span {(b : ℤ)} = Ideal.span {((a.lcm b : ℕ) : ℤ)} ∧
      Ideal.span {(a : ℤ)} * Ideal.span {(b : ℤ)} = Ideal.span {((a * b : ℕ) : ℤ)} ∧
      (0 < a → 0 < b → 0 < a.lcm b ∧ 0 < a * b)) ∧
    Nat.Coprime 4 9 ∧
    (¬ ∃ n : ℕ, 0 < n ∧ Ideal.span {(0 : ℤ)} ⊓ Ideal.span {4} = Ideal.span {(n : ℤ)}) := by
  refine ⟨⟨fun n _ => ?_, fun n _ => ?_, fun n _ => ?_, fun n _ => ?_⟩, fun a b =>
    ⟨span_inf a b, span_mul a b, fun ha hb => ⟨Nat.lcm_pos ha hb, Nat.mul_pos ha hb⟩⟩, by decide, ?_⟩
  · have := span_inf 4 6
    push_cast at this
    rw [this]; exact span_nat_inj 12 n
  · have := span_mul 4 6
    push_cast at this
    rw [this]; exact span_nat_inj 24 n
  · have := span_inf 4 9
    push_cast at this
    rw [this]; exact span_nat_inj 36 n
  · have := span_mul 4 9
    push_cast at this
    rw [this]; exact span_nat_inj 36 n
  · rintro ⟨n, hn, h⟩
    have := span_inf 0 4
    push_cast at this
    rw [this] at h
    have := (span_nat_inj 0 n).1 h
    omega

/-! ### Infinitely many conditions -/

/-- An integer that every prime except `q` divides is `0`. -/
theorem eq_zero_of_other_primes (q : ℕ) (x : ℤ) (h : ∀ p : ℕ, p.Prime → p ≠ q → (p : ℤ) ∣ x) :
    x = 0 := by
  by_contra hx
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (x.natAbs + q + 1)
  have h1 := Nat.le_of_dvd (Int.natAbs_pos.2 hx) (Int.natCast_dvd.1 (h p hpp (by omega)))
  omega

/-- Drill `dev.ring.crt.family.many-ideals/lists-for-all-primes`. The integer `1` leaves `1` for every
prime, and `-1` leaves `p - 1` for every prime `p`. No integer leaves `1` for `3` and `0` for all other
primes, for it would be `0`; and none leaves `0` for `2` and `1` for all others, for it would be `1`. An
integer that is not `0` has only finitely many prime divisors. -/
theorem lists_for_all_primes :
    ((∃ x : ℤ, ∀ p : ℕ, p.Prime → x % p = 1) ∧ (∃ x : ℤ, ∀ p : ℕ, p.Prime → x % p = p - 1) ∧
      (¬ ∃ x : ℤ, x % 3 = 1 ∧ ∀ p : ℕ, p.Prime → p ≠ 3 → x % p = 0) ∧
      (¬ ∃ x : ℤ, x % 2 = 0 ∧ ∀ p : ℕ, p.Prime → p ≠ 2 → x % p = 1)) ∧
    ((∀ p : ℕ, p.Prime → (1 : ℤ) % p = 1) ∧ (∀ p : ℕ, p.Prime → (-1 : ℤ) % p = p - 1)) ∧
    ((∀ x : ℤ, (∀ p : ℕ, p.Prime → p ≠ 3 → x % p = 0) → x = 0) ∧
      (∀ x : ℤ, (∀ p : ℕ, p.Prime → p ≠ 2 → x % p = 1) → x = 1)) ∧
    (∀ x : ℤ, x ≠ 0 → {p : ℕ | p.Prime ∧ (p : ℤ) ∣ x}.Finite) := by
  have h1 : ∀ p : ℕ, p.Prime → (1 : ℤ) % p = 1 := fun p hp =>
    Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast hp.one_lt)
  have h2 : ∀ p : ℕ, p.Prime → (-1 : ℤ) % p = p - 1 := fun p hp => by
    have := hp.one_lt
    rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    ring
  have h3 : ∀ x : ℤ, (∀ p : ℕ, p.Prime → p ≠ 3 → x % p = 0) → x = 0 := fun x h =>
    eq_zero_of_other_primes 3 x fun p hp h2 => Int.dvd_of_emod_eq_zero (h p hp h2)
  have h4 : ∀ x : ℤ, (∀ p : ℕ, p.Prime → p ≠ 2 → x % p = 1) → x = 1 := fun x h =>
    sub_eq_zero.1 (eq_zero_of_other_primes 2 _ fun p hp h2 => by
      have := h p hp h2
      exact Int.dvd_self_sub_of_emod_eq this)
  refine ⟨⟨⟨1, h1⟩, ⟨-1, h2⟩, ?_, ?_⟩, ⟨h1, h2⟩, ⟨h3, h4⟩, fun x hx => ?_⟩
  · rintro ⟨x, h, h'⟩
    rw [h3 x h'] at h
    omega
  · rintro ⟨x, h, h'⟩
    rw [h4 x h'] at h
    omega
  · refine (Set.finite_Iic x.natAbs).subset fun p hp => ?_
    exact Nat.le_of_dvd (Int.natAbs_pos.2 hx) (Int.natCast_dvd.1 hp.2)

/-- The element for one place: `1` modulo `I k` and `0` modulo `I j` for finitely many `j ≠ k`. -/
theorem weight {R ι : Type*} [Ring R] [DecidableEq ι] (I : ι → TwoSidedIdeal R) (k : ι)
    (s : Finset ι) (h : ∀ j ∈ s, I k ⊔ I j = ⊤) : ∃ e : R, e - 1 ∈ I k ∧ ∀ j ∈ s, e ∈ I j := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by rw [sub_self]; exact (I k).zero_mem, by simp⟩
  | insert j s _ ih =>
    obtain ⟨e, he, hs⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨b, hb, y, hy, hby⟩ := (sup_eq_top_iff _ _).1 (h j (Finset.mem_insert_self j s))
    refine ⟨y * e, ?_, fun i hi => ?_⟩
    · have : y * e - 1 = y * (e - 1) - b := by
        rw [mul_sub, mul_one, sub_sub, add_comm y b, hby]
      rw [this]
      exact (I k).sub_mem ((I k).mul_mem_left _ _ he) hb
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · exact (I i).mul_mem_right _ _ hy
      · exact (I i).mul_mem_left _ _ (hs i hi)

/-- The theorem on remainders for finitely many ideals. -/
theorem remainders {R ι : Type*} [Ring R] [DecidableEq ι] (I : ι → TwoSidedIdeal R) (s : Finset ι)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → I i ⊔ I j = ⊤) (a : ι → R) :
    ∃ x : R, ∀ k ∈ s, x - a k ∈ I k := by
  have hw : ∀ k, ∃ e : R, k ∈ s → e - 1 ∈ I k ∧ ∀ j ∈ s.erase k, e ∈ I j := fun k => by
    by_cases hk : k ∈ s
    · obtain ⟨e, he⟩ := weight I k (s.erase k) fun j hj =>
        h k hk j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose e he using hw
  refine ⟨∑ j ∈ s, a j * e j, fun k hk => ?_⟩
  rw [← Finset.add_sum_erase s _ hk,
    show ∀ t : R, a k * e k + t - a k = a k * (e k - 1) + t from fun t => by noncomm_ring]
  refine (I k).add_mem ((I k).mul_mem_left _ _ (he k hk).1) (sum_mem fun j hj => ?_)
  exact (I k).mul_mem_left _ _ ((he j (Finset.mem_of_mem_erase hj)).2 k
    (Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hj).symm, hk⟩))

/-- A finite ring has only finitely many ideals. -/
theorem finitely_many {R : Type*} [Ring R] [Finite R] : Finite (TwoSidedIdeal R) :=
  Finite.of_injective (fun I : TwoSidedIdeal R => (I : Set R)) SetLike.coe_injective

/-- An ideal that stands in two places is the ring. -/
theorem repeated {R : Type*} [Ring R] (I : ℕ → TwoSidedIdeal R) (h : ∀ i j, i ≠ j → I i ⊔ I j = ⊤)
    (i j : ℕ) (hij : i ≠ j) (e : I i = I j) : I i = ⊤ := by
  have := h i j hij
  rwa [← e, sup_idem] at this

/-- In a finite ring all but finitely many of the ideals are the ring. -/
theorem few {R : Type*} [Ring R] [Finite R] (I : ℕ → TwoSidedIdeal R)
    (h : ∀ i j, i ≠ j → I i ⊔ I j = ⊤) : {k | I k ≠ ⊤}.Finite := by
  have := finitely_many (R := R)
  refine Set.Finite.of_injOn (f := I) (t := Set.univ) (fun _ _ => Set.mem_univ _) ?_ Set.finite_univ
  intro i hi j _ e
  by_contra hij
  exact hi (repeated I h i j hij e)

/-- Drill `dev.ring.crt.family.many-ideals/finite-ring`. The answer is yes, for every finite ring, every
infinite sequence of ideals of which any two at different places fill the ring, and every sequence of
elements. The steps: a finite ring has only finitely many ideals; an ideal that stands in two places is
the ring; so all but finitely many of the ideals are the ring, and those impose no condition; and for
finitely many ideals, any two of which fill the ring, the theorem on remainders holds in every ring. -/
theorem finite_ring :
    (∀ (R : Type*) [Ring R] [Finite R] (I : ℕ → TwoSidedIdeal R), (∀ i j, i ≠ j → I i ⊔ I j = ⊤) →
      ∀ a : ℕ → R, ∃ x : R, ∀ k, x - a k ∈ I k) ∧
    (∀ (R : Type*) [Ring R] [Finite R], Finite (TwoSidedIdeal R)) ∧
    (∀ (R : Type*) [Ring R] (I : ℕ → TwoSidedIdeal R), (∀ i j, i ≠ j → I i ⊔ I j = ⊤) →
      ∀ i j, i ≠ j → I i = I j → I i = ⊤) ∧
    (∀ (R : Type*) [Ring R] [Finite R] (I : ℕ → TwoSidedIdeal R), (∀ i j, i ≠ j → I i ⊔ I j = ⊤) →
      {k | I k ≠ ⊤}.Finite) ∧
    (∀ (R : Type*) [Ring R] (x a : R), x - a ∈ (⊤ : TwoSidedIdeal R)) ∧
    (∀ (R : Type*) [Ring R] (n : ℕ) (I : Fin n → TwoSidedIdeal R), (∀ i j, i ≠ j → I i ⊔ I j = ⊤) →
      ∀ a : Fin n → R, ∃ x : R, ∀ k, x - a k ∈ I k) := by
  refine ⟨fun R _ _ I h a => ?_, fun R _ _ => finitely_many, fun R _ => repeated,
    fun R _ _ => few, fun R _ x a => TwoSidedIdeal.mem_top R,
    fun R _ n I h a => ?_⟩
  · obtain ⟨x, hx⟩ := remainders I (few I h).toFinset (fun i _ j _ hij => h i j hij) a
    refine ⟨x, fun k => ?_⟩
    by_cases hk : I k = ⊤
    · rw [hk]; exact TwoSidedIdeal.mem_top R
    · exact hx k ((few I h).mem_toFinset.2 hk)
  · obtain ⟨x, hx⟩ := remainders I Finset.univ (fun i _ j _ hij => h i j hij) a
    exact ⟨x, fun k => hx k (Finset.mem_univ k)⟩

end Arche.Drills.Items.ManyIdeals
