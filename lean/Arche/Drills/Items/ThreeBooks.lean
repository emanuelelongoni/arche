import Arche.Lessons.First.W1Numbers.Decimals
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Set.Card
import Mathlib.ModelTheory.Algebra.Ring.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.ThreeBooks

/-!
Certificates for the drills of `library/drills/dev.set.numbers.unique.three-books.yaml`.
-/

open Arche.Lessons.First.W1Numbers.Decimals

/-! ### What determines a number -/

/-- Something that is known about a real number determines it: two numbers for which it is the same are
equal. -/
def Determines {A : Type*} (known : ℝ → A) : Prop := ∀ x y : ℝ, known x = known y → x = y

/-- The digit of `x` at the place `i` after the point, for `i ≥ 1`, and the last digit before the point
for `i = 0`. It is the one of the usual expansion, without nines at the end. The sign is left out. -/
noncomputable def place (x : ℝ) (i : ℕ) : ℤ := ⌊10 ^ i * |x|⌋ % 10

theorem floor_step (x : ℝ) (i : ℕ) :
    10 * ⌊10 ^ i * |x|⌋ ≤ ⌊10 ^ (i + 1) * |x|⌋ ∧ ⌊10 ^ (i + 1) * |x|⌋ < 10 * ⌊10 ^ i * |x|⌋ + 10 := by
  have e : (10 : ℝ) ^ (i + 1) * |x| = 10 * (10 ^ i * |x|) := by ring
  have a := Int.floor_le (10 ^ i * |x|)
  have b := Int.lt_floor_add_one (10 ^ i * |x|)
  constructor
  · refine Int.le_floor.2 ?_
    rw [e]
    push_cast
    linarith
  · refine Int.floor_lt.2 ?_
    rw [e]
    push_cast
    linarith

/-- Numbers with the same whole part and the same first `n` places agree up to less than `1 / 10ⁿ`. -/
theorem close_of_places {x y : ℝ} (n : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h0 : ⌊x⌋ = ⌊y⌋)
    (h : ∀ i, 1 ≤ i → i ≤ n → place x i = place y i) : |x - y| < 1 / 10 ^ n := by
  have key : ∀ i ≤ n, ⌊10 ^ i * |x|⌋ = ⌊10 ^ i * |y|⌋ := by
    intro i
    induction i with
    | zero => intro _; simpa [abs_of_nonneg hx, abs_of_nonneg hy] using h0
    | succ i ih =>
      intro hi
      have a := ih (by omega)
      have b := h (i + 1) (by omega) hi
      have c := floor_step x i
      have d := floor_step y i
      unfold place at b
      omega
  have k := Int.abs_sub_lt_one_of_floor_eq_floor (key n le_rfl)
  rw [abs_of_nonneg hx, abs_of_nonneg hy, ← mul_sub, abs_mul, abs_of_pos (by positivity)] at k
  rw [lt_div_iff₀ (by positivity)]
  linarith

/-- A positive number below `1 / 10ⁿ` has only zeros before the point and at the first `n` places. -/
theorem places_zero {c : ℝ} {n : ℕ} (hc : 0 < c) (h : c < 1 / 10 ^ n) (i : ℕ) (hi : i ≤ n) :
    ⌊10 ^ i * |c|⌋ = 0 := by
  have p : (10 : ℝ) ^ i ≤ 10 ^ n := pow_le_pow_right₀ (by norm_num) hi
  rw [Int.floor_eq_zero_iff, abs_of_pos hc]
  refine ⟨by positivity, ?_⟩
  rw [lt_div_iff₀ (by positivity)] at h
  have := mul_le_mul_of_nonneg_right p hc.le
  linarith

/-- The sign, the whole part and the first `n` places do not determine a number. -/
theorem places_not_enough (n : ℕ) :
    ¬ Determines (fun x => (SignType.sign x, ⌊x⌋, fun i : Finset.Icc 1 n => place x i)) := by
  intro h
  have p1 : (0 : ℝ) < 1 / 10 ^ (n + 1) := by positivity
  have p2 : (0 : ℝ) < 1 / 10 ^ (n + 2) := by positivity
  have q1 : (1 : ℝ) / 10 ^ (n + 1) < 1 / 10 ^ n :=
    one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by omega))
  have q2 : (1 : ℝ) / 10 ^ (n + 2) < 1 / 10 ^ (n + 1) :=
    one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by omega))
  refine q2.ne (h _ _ ?_)
  have f1 := places_zero p1 q1
  have f2 := places_zero p2 (q2.trans q1)
  refine Prod.ext ?_ (Prod.ext ?_ (funext fun i => ?_))
  · change SignType.sign _ = SignType.sign _
    rw [sign_pos p1, sign_pos p2]
  · have a := f1 0 (by omega)
    have b := f2 0 (by omega)
    rw [pow_zero, one_mul, abs_of_pos p1] at a
    rw [pow_zero, one_mul, abs_of_pos p2] at b
    exact b.trans a.symm
  · have hi := (Finset.mem_Icc.1 i.2).2
    change place _ _ = place _ _
    unfold place
    rw [f1 _ hi, f2 _ hi]

/-- Drill `dev.set.numbers.unique.three-books/what-determines`. In the order of the options: the fractions
below `x` determine `x`; the integers below `x` do not; the fractions with `r² < x²` do not; two numbers
that lie closer than `1/n` to the same `qₙ` for every `n ≥ 1` are equal; the first hundred places do not
determine `x`, even if the sign and the whole part are known too. Then the reasons: a fraction between two
numbers lies below only one of them, the estimate `2/n`, the examples `1/4` and `1/2`, `x` and `-x`, `1` and
`-1`, and how far two numbers with the same hundred places can be apart. For every `x` there is a sequence
as in option 3. -/
theorem what_determines :
    (Determines (fun x => {r : ℚ | (r : ℝ) < x}) ∧
      ¬ Determines (fun x => {m : ℤ | (m : ℝ) < x}) ∧
      ¬ Determines (fun x => {r : ℚ | (r : ℝ) ^ 2 < x ^ 2}) ∧
      (∀ (q : ℕ → ℚ) (x y : ℝ), (∀ n ≥ 1, |x - q n| < 1 / n) → (∀ n ≥ 1, |y - q n| < 1 / n) → x = y) ∧
      ¬ Determines (fun x => (SignType.sign x, ⌊x⌋, fun i : Finset.Icc 1 100 => place x i))) ∧
    (∀ x y : ℝ, x < y → ∃ r : ℚ, (r : ℝ) < y ∧ ¬ (r : ℝ) < x) ∧
    (∀ (q x y : ℝ) (n : ℕ), |x - q| < 1 / n → |y - q| < 1 / n → |x - y| < 2 / n) ∧
    {m : ℤ | (m : ℝ) < 1 / 4} = {m : ℤ | (m : ℝ) < 1 / 2} ∧
    (∀ x : ℝ, {r : ℚ | (r : ℝ) ^ 2 < x ^ 2} = {r : ℚ | (r : ℝ) ^ 2 < (-x) ^ 2}) ∧
    {r : ℚ | (r : ℝ) ^ 2 < 1 ^ 2} = {r : ℚ | (r : ℝ) ^ 2 < (-1) ^ 2} ∧
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → ⌊x⌋ = ⌊y⌋ → (∀ i, 1 ≤ i → i ≤ 100 → place x i = place y i) →
      |x - y| < 1 / 10 ^ 100) ∧
    ∀ x : ℝ, ∃ q : ℕ → ℚ, ∀ n ≥ 1, |x - q n| < 1 / n := by
  have btw : ∀ x y : ℝ, x < y → ∃ r : ℚ, (r : ℝ) < y ∧ ¬ (r : ℝ) < x := fun x y h => by
    obtain ⟨r, h1, h2⟩ := exists_rat_btwn h
    exact ⟨r, h2, h1.not_gt⟩
  have two : ∀ (q x y : ℝ) (n : ℕ), |x - q| < 1 / n → |y - q| < 1 / n → |x - y| < 2 / n := by
    intro q x y n h1 h2
    have e : (2 : ℝ) / n = 1 / n + 1 / n := by ring
    rw [abs_lt] at *
    rw [e]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have ints : {m : ℤ | (m : ℝ) < 1 / 4} = {m : ℤ | (m : ℝ) < 1 / 2} := by
    ext m
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h; linarith
    · intro h
      have h1 : (m : ℝ) < 1 := by linarith
      have h2 : m < 1 := by exact_mod_cast h1
      have h3 : (m : ℝ) ≤ 0 := by exact_mod_cast (by omega : m ≤ 0)
      linarith
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, btw, two, ints, fun x => by simp, by norm_num,
    ?_, ?_⟩
  · intro x y h
    simp only [Set.ext_iff, Set.mem_ofPred_eq] at h
    by_contra hne
    rcases lt_or_gt_of_ne hne with l | l
    · obtain ⟨r, h1, h2⟩ := btw x y l
      exact h2 ((h r).2 h1)
    · obtain ⟨r, h1, h2⟩ := btw y x l
      exact h2 ((h r).1 h1)
  · intro h
    have := h (1 / 4) (1 / 2) ints
    norm_num at this
  · intro h
    have := h 1 (-1) (by norm_num)
    norm_num at this
  · intro q x y h1 h2
    by_contra hne
    have hp : 0 < |x - y| := abs_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / |x - y|)
    have hn0 : (0 : ℝ) < n := lt_trans (by positivity) hn
    have h3 := two (q n) x y n (h1 n (by exact_mod_cast hn0)) (h2 n (by exact_mod_cast hn0))
    rw [div_lt_iff₀ hp] at hn
    rw [lt_div_iff₀ hn0] at h3
    linarith
  · exact places_not_enough 100
  · obtain ⟨n, hn⟩ : ∃ n, n = 100 := ⟨_, rfl⟩
    rw [← hn]
    exact fun x y hx hy h0 h => close_of_places n hx hy h0 h
  · intro x
    have : ∀ n : ℕ, ∃ r : ℚ, n ≥ 1 → |x - r| < 1 / n := fun n => by
      by_cases hn : n ≥ 1
      · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        obtain ⟨r, h1, h2⟩ := exists_rat_btwn (sub_lt_self x (one_div_pos.2 hn'))
        exact ⟨r, fun _ => abs_lt.2 ⟨by linarith, by linarith⟩⟩
      · exact ⟨0, fun h => absurd h hn⟩
    choose q hq using this
    exact ⟨q, hq⟩

/-! ### Two names -/

/-- The sequences of digits that give the number `x`: `x` is the least upper bound of the numbers one gets
by cutting off after finitely many places. The digit `d₁` of the drill is `d 0` here, `d₂` is `d 1`. -/
def names (x : ℝ) : Set (ℕ → Fin 10) := {d | IsLUB (Set.range fun n => part d (n + 1)) x}

theorem mem_names {x : ℝ} {d : ℕ → Fin 10} : d ∈ names x ↔ value d = x :=
  ⟨fun h => (part_isLUB d).unique h, fun h => h ▸ part_isLUB d⟩

/-- The digits of `0.25000…`. -/
def quarterZeros (i : ℕ) : Fin 10 := if i = 0 then 2 else if i = 1 then 5 else 0

/-- The digits of `0.24999…`. -/
def quarterNines (i : ℕ) : Fin 10 := if i = 0 then 2 else if i = 1 then 4 else 9

theorem value_quarterZeros : value quarterZeros = 1 / 4 := by
  have h := (rem_eq_zero_iff quarterZeros 2).2 fun i hi => by
    simp [quarterZeros, show i ≠ 0 by omega, show i ≠ 1 by omega]
  have p : part quarterZeros 2 = 1 / 4 := by
    norm_num [part, Finset.sum_range_succ, quarterZeros]
  linarith

theorem value_quarterNines : value quarterNines = 1 / 4 := by
  have h := (rem_eq_unit_iff quarterNines 2).2 fun i hi => by
    simp [quarterNines, show i ≠ 0 by omega, show i ≠ 1 by omega]
  have p : part quarterNines 2 = 24 / 100 := by
    norm_num [part, Finset.sum_range_succ, quarterNines]
  have q : u 2 = 1 / 100 := by norm_num [u]
  linarith

theorem names_quarter : names (1 / 4) = {quarterZeros, quarterNines} := by
  classical
  ext e
  rw [mem_names, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have hex : ∃ i, quarterZeros i ≠ e i := Function.ne_iff.1 hne.1.symm
    obtain ⟨k, hk, same⟩ : ∃ k, quarterZeros k ≠ e k ∧ ∀ i < k, quarterZeros i = e i :=
      ⟨Nat.find hex, Nat.find_spec hex, fun i hi => not_not.1 (Nat.find_min hex hi)⟩
    have hv : value quarterZeros = value e := value_quarterZeros.trans h.symm
    rcases lt_or_gt_of_ne hk with l | l
    · have := ((equal_iff _ e k same l).1 hv).2.1 (k + 2) (by omega)
      simp [quarterZeros] at this
    · obtain ⟨h1, h2, h3⟩ := (equal_iff e _ k (fun i hi => (same i hi).symm) l).1 hv.symm
      have k1 : k = 1 := by
        rcases Nat.lt_trichotomy k 1 with c | c | c
        · have := h3 1 (by omega)
          simp [quarterZeros] at this
        · exact c
        · simp [quarterZeros, show k ≠ 0 by omega, show k ≠ 1 by omega] at h1
      subst k1
      refine hne.2 (funext fun i => ?_)
      rcases Nat.lt_trichotomy i 1 with c | c | c
      · rw [← same i c, show i = 0 by omega]
        rfl
      · subst c
        have a : (quarterZeros 1 : ℕ) = 5 := rfl
        have b : (quarterNines 1 : ℕ) = 4 := rfl
        exact Fin.ext (by omega)
      · rw [h2 i c]
        simp [quarterNines, show i ≠ 0 by omega, show i ≠ 1 by omega]
  · rintro (rfl | rfl)
    · exact value_quarterZeros
    · exact value_quarterNines

theorem value_threes : value (fun _ => 3) = 1 / 3 := by
  have h : ∀ n, part (fun _ => 3) n = 1 / 3 - u n / 3 := by
    intro n
    induction n with
    | zero => norm_num [part, u]
    | succ n ih =>
      have := u_succ n
      have c : (((3 : Fin 10) : ℕ) : ℝ) = 3 := by norm_num
      rw [part_succ, ih, c]
      linarith
  refine le_antisymm (value_le (k := 0) fun n _ => ?_) ?_
  · have := u_pos n
    rw [h]
    linarith
  · by_contra hlt
    obtain ⟨N, hN⟩ := u_small (sub_pos.2 (not_le.1 hlt))
    have h1 := hN N le_rfl
    have h2 := part_le_value (fun _ => 3) N
    have h3 := u_pos N
    rw [h] at h2
    linarith

theorem names_third : names (1 / 3) = {fun _ => 3} := by
  ext e
  rw [mem_names, Set.mem_singleton_iff]
  constructor
  · intro h
    by_contra hne
    obtain ⟨k, ⟨-, h2⟩ | ⟨h1, -⟩⟩ := one_is_finite e _ hne (h.trans value_threes.symm)
    · have h3 : (3 : Fin 10) = 0 := h2 (k + 1) (by omega)
      exact absurd h3 (by decide)
    · have h3 : (3 : Fin 10) = 9 := h1 (k + 1) (by omega)
      exact absurd h3 (by decide)
  · rintro rfl
    exact value_threes

theorem names_one : names 1 = {fun _ => 9} := by
  ext e
  have p : part e 0 = 0 := by simp [part]
  have q : u 0 = 1 := by simp [u]
  have h := rem_eq_unit_iff e 0
  rw [p, q, sub_zero] at h
  rw [mem_names, Set.mem_singleton_iff, h]
  exact ⟨fun k => funext fun i => k i (Nat.zero_le i), fun k i _ => congrFun k i⟩

/-- Drill `dev.set.numbers.unique.three-books/how-many-names`. The numbers `1/4`, `1/3` and `1` are given by
`2`, `1` and `1` sequences of digits. They are `0.25000…` and `0.24999…`, then `0.333…`, then `0.999…`. If two
different sequences give one number, then from some place on one of them has only zeros and the other only
nines. -/
theorem how_many_names :
    ((names (1 / 4)).ncard = 2 ∧ (names (1 / 3)).ncard = 1 ∧ (names 1).ncard = 1) ∧
    names (1 / 4) = {quarterZeros, quarterNines} ∧
    names (1 / 3) = {fun _ => 3} ∧
    names 1 = {fun _ => 9} ∧
    ∀ (x : ℝ) (d e : ℕ → Fin 10), d ∈ names x → e ∈ names x → d ≠ e →
      ∃ k, ((∀ i > k, d i = 9) ∧ ∀ i > k, e i = 0) ∨ ((∀ i > k, e i = 9) ∧ ∀ i > k, d i = 0) := by
  refine ⟨⟨?_, ?_, ?_⟩, names_quarter, names_third, names_one, fun x d e hd he hne =>
    one_is_finite d e hne ((mem_names.1 hd).trans (mem_names.1 he).symm)⟩
  · rw [names_quarter, Set.ncard_pair]
    intro h
    exact absurd (congrFun h 1) (by decide)
  · rw [names_third, Set.ncard_singleton]
  · rw [names_one, Set.ncard_singleton]

/-! ### What follows from the one line -/

/-- Every nonempty set with an upper bound has a least upper bound. -/
def Complete (K : Type*) [LinearOrder K] : Prop :=
  ∀ S : Set K, S.Nonempty → BddAbove S → ∃ s, IsLUB S s

section Line

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A bound of the natural numbers can be moved down by `1`. -/
theorem move_down {s : K} (h : ∀ n : ℕ, (n : K) ≤ s) (n : ℕ) : (n : K) ≤ s - 1 := by
  have := h (n + 1)
  push_cast at this
  linarith

theorem nat_above (hK : Complete K) (x : K) : ∃ n : ℕ, x < n := by
  by_contra! h
  obtain ⟨s, hs⟩ := hK (Set.range fun n : ℕ => (n : K)) ⟨_, 0, rfl⟩ ⟨x, by rintro _ ⟨n, rfl⟩; exact h n⟩
  have : s ≤ s - 1 := hs.2 (by
    rintro _ ⟨n, rfl⟩
    exact move_down (fun m => hs.1 ⟨m, rfl⟩) n)
  linarith

/-- The least upper bound of the `x ≥ 0` with `x² ≤ a` is a root of `a`. -/
theorem root_of_isLUB {a s : K} (ha : 0 ≤ a) (hs : IsLUB {x : K | 0 ≤ x ∧ x ^ 2 ≤ a} s) :
    s ^ 2 = a := by
  have s0 : 0 ≤ s := hs.1 ⟨le_rfl, by simpa using ha⟩
  rcases lt_trichotomy (s ^ 2) a with l | l | l
  · exfalso
    have hd : 0 < (a - s ^ 2) / (2 * s + 1) := div_pos (by linarith) (by linarith)
    obtain ⟨h, h0, h1, h2⟩ : ∃ h : K, 0 < h ∧ h ≤ 1 ∧ h ≤ (a - s ^ 2) / (2 * s + 1) :=
      ⟨_, lt_min one_pos hd, min_le_left _ _, min_le_right _ _⟩
    rw [le_div_iff₀ (by linarith)] at h2
    have : s + h ≤ s := hs.1 ⟨by linarith, by nlinarith⟩
    linarith
  · exact l
  · exfalso
    have sp : 0 < s := by
      rcases s0.eq_or_lt with e | e
      · rw [← e] at l
        norm_num at l
        linarith
      · exact e
    obtain ⟨h, h0, h1⟩ : ∃ h : K, 0 < h ∧ 2 * s * h = s ^ 2 - a :=
      ⟨(s ^ 2 - a) / (2 * s), div_pos (by linarith) (by linarith), by field_simp⟩
    have hle : 0 ≤ s - h := by
      by_contra hc
      nlinarith
    have : s ≤ s - h := hs.2 (by
      rintro x ⟨x0, hx⟩
      by_contra hc
      nlinarith [not_le.1 hc, sq_nonneg h])
    linarith

theorem root_exists (hK : Complete K) {a : K} (ha : 0 ≤ a) :
    ∃ s, IsLUB {x : K | 0 ≤ x ∧ x ^ 2 ≤ a} s :=
  hK _ ⟨0, le_rfl, by simpa using ha⟩ ⟨a + 1, by
    rintro x ⟨x0, hx⟩
    by_contra hc
    nlinarith [not_le.1 hc]⟩

/-- What holds in every ordered field, complete or not. -/
theorem general :
    (∀ s : K, (∀ n : ℕ, (n : K) ≤ s) → ∀ n : ℕ, (n : K) ≤ s - 1) ∧
    (¬ ∃ x : K, x ^ 2 = -1) ∧
    IsLUB {x : K | x < 1} 1 ∧ ¬ ∃ m, IsGreatest {x : K | x < 1} m := by
  refine ⟨fun s h => move_down h, ?_, isLUB_Iio, ?_⟩
  · rintro ⟨x, hx⟩
    linarith [sq_nonneg x]
  · rintro ⟨m, h1, h2⟩
    obtain ⟨c, hc, hc1⟩ := exists_between (show m < 1 from h1)
    exact absurd (h2 hc1) (not_le.2 hc)

end Line

/-- Drill `dev.set.numbers.unique.three-books/from-the-line`. In every ordered field in which every nonempty
set with an upper bound has a least one, the options 0, 2 and 3 hold and the options 1 and 4 fail. Then the
reasons: a bound of the natural numbers could be moved down by `1`; a root of `a ≥ 0` is the least upper bound
of the `x ≥ 0` with `x² ≤ a`; `-1` is no square in any ordered field; the set of all `x < 1` has the least
upper bound `1` and no largest element. The real numbers are such a field. -/
theorem from_the_line :
    (∀ (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K], Complete K →
      (∀ x : K, ∃ n : ℕ, (n : K) > x) ∧
      (¬ ∀ a : K, ∃ x : K, x ^ 2 = a) ∧
      (∀ a : K, a ≥ 0 → ∃ x : K, a = x ^ 2) ∧
      (∀ x y : K, x < y → ∃ r : ℚ, x < r ∧ (r : K) < y) ∧
      (¬ ∀ S : Set K, S.Nonempty → BddAbove S → ∃ m, IsGreatest S m) ∧
      ∀ a : K, a ≥ 0 → ∃ s, IsLUB {x : K | 0 ≤ x ∧ x ^ 2 ≤ a} s ∧ s ^ 2 = a) ∧
    (∀ (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      (∀ s : K, (∀ n : ℕ, (n : K) ≤ s) → ∀ n : ℕ, (n : K) ≤ s - 1) ∧
      (¬ ∃ x : K, x ^ 2 = -1) ∧
      IsLUB {x : K | x < 1} 1 ∧ ¬ ∃ m, IsGreatest {x : K | x < 1} m) ∧
    Complete ℝ := by
  refine ⟨?_, fun K _ _ _ => general, fun S h1 h2 => ⟨sSup S, isLUB_csSup h1 h2⟩⟩
  intro K _ _ _ hK
  have arch : Archimedean K := archimedean_iff_nat_lt.2 (nat_above hK)
  have roots : ∀ a : K, a ≥ 0 → ∃ s, IsLUB {x : K | 0 ≤ x ∧ x ^ 2 ≤ a} s ∧ s ^ 2 = a := fun a ha => by
    obtain ⟨s, hs⟩ := root_exists hK ha
    exact ⟨s, hs, root_of_isLUB ha hs⟩
  refine ⟨nat_above hK, fun h => (general (K := K)).2.1 (h (-1)), fun a ha => ?_,
    fun x y h => exists_rat_btwn h, fun h => ?_, roots⟩
  · obtain ⟨s, -, h⟩ := roots a ha
    exact ⟨s, h.symm⟩
  · exact (general (K := K)).2.2.2 (h _ ⟨0, zero_lt_one⟩ ⟨1, fun x hx => le_of_lt hx⟩)

/-! ### What calculation can see -/

/-- Drill `dev.set.numbers.unique.three-books/smaller-said-otherwise`. Only the sentence of option 1 holds for
exactly those real `x` and `y` with `x ≤ y`. Then the notes and the explanation: the pairs that refute the
other sentences, that the numbers `≥ 0` are exactly the squares, and what the third and the fourth sentence
say instead. -/
theorem smaller_said_otherwise :
    ((¬ ∀ x y : ℝ, (∃ z, y = x * z) ↔ x ≤ y) ∧
      (∀ x y : ℝ, (∃ z, y = x + z ^ 2) ↔ x ≤ y) ∧
      (¬ ∀ x y : ℝ, (∃ z, y = z ^ 2 - x) ↔ x ≤ y) ∧
      ¬ ∀ x y : ℝ, (∃ z, y ^ 2 = x ^ 2 + z ^ 2) ↔ x ≤ y) ∧
    ((∃ z : ℝ, -1 = 1 * z) ∧ ¬ (1 : ℝ) ≤ -1) ∧
    ((∃ z : ℝ, 0 = z ^ 2 - 1) ∧ ¬ (1 : ℝ) ≤ 0) ∧
    ((∃ z : ℝ, (-1) ^ 2 = 0 ^ 2 + z ^ 2) ∧ ¬ (0 : ℝ) ≤ -1) ∧
    (∀ x y : ℝ, x ≤ y ↔ y - x ≥ 0) ∧
    (∀ a : ℝ, a ≥ 0 ↔ ∃ z, a = z ^ 2) ∧
    (∀ x y : ℝ, (∃ z, y = z ^ 2 - x) ↔ ∃ z, x + y = z ^ 2) ∧
    (∀ x y : ℝ, (∃ z, y ^ 2 = x ^ 2 + z ^ 2) ↔ x ^ 2 ≤ y ^ 2) := by
  have sq : ∀ a : ℝ, a ≥ 0 ↔ ∃ z, a = z ^ 2 := fun a =>
    ⟨fun h => ⟨√a, (Real.sq_sqrt h).symm⟩, by rintro ⟨z, rfl⟩; exact sq_nonneg z⟩
  have add : ∀ x y : ℝ, (∃ z, y = x + z ^ 2) ↔ x ≤ y := fun x y => by
    rw [← sub_nonneg, ← ge_iff_le, sq]
    exact exists_congr fun z => ⟨fun h => by linarith, fun h => by linarith⟩
  have e0 : (∃ z : ℝ, -1 = 1 * z) ∧ ¬ (1 : ℝ) ≤ -1 := ⟨⟨-1, by norm_num⟩, by norm_num⟩
  have e2 : (∃ z : ℝ, 0 = z ^ 2 - 1) ∧ ¬ (1 : ℝ) ≤ 0 := ⟨⟨1, by norm_num⟩, by norm_num⟩
  have e3 : (∃ z : ℝ, (-1) ^ 2 = 0 ^ 2 + z ^ 2) ∧ ¬ (0 : ℝ) ≤ -1 := ⟨⟨1, by norm_num⟩, by norm_num⟩
  exact ⟨⟨fun h => e0.2 ((h _ _).1 e0.1), add, fun h => e2.2 ((h _ _).1 e2.1),
    fun h => e3.2 ((h _ _).1 e3.1)⟩, e0, e2, e3, fun x y => sub_nonneg.symm, sq,
    fun x y => exists_congr fun z => ⟨fun h => by linarith, fun h => by linarith⟩,
    fun x y => add (x ^ 2) (y ^ 2)⟩

theorem sq_root : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)

/-- The world of the numbers `a + b √2` with fractions `a` and `b`. -/
def World : Subring ℝ where
  carrier := {x | ∃ a b : ℚ, x = a + b * √2}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a + c, b + d, by push_cast; ring⟩
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨-a, -b, by push_cast; ring⟩
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a * c + 2 * b * d, a * d + b * c, by push_cast; linear_combination (b * d : ℝ) * sq_root⟩

/-- The number `a + b √2` of this world. -/
noncomputable def num (a b : ℚ) : World := ⟨a + b * √2, a, b, rfl⟩

theorem exists_num (x : World) : ∃ a b, x = num a b := by
  obtain ⟨x, a, b, h⟩ := x
  exact ⟨a, b, Subtype.ext h⟩

theorem num_inj {a b c d : ℚ} (h : num a b = num c d) : a = c ∧ b = d := by
  have h1 : (a + b * √2 : ℝ) = c + d * √2 := congrArg Subtype.val h
  have hb : b = d := by
    by_contra hne
    have hne' : (b : ℝ) - d ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hne)
    refine irrational_sqrt_two ⟨(c - a) / (b - d), ?_⟩
    push_cast
    rw [div_eq_iff hne']
    linarith
  subst hb
  exact ⟨by exact_mod_cast add_right_cancel h1, rfl⟩

theorem num_add (a b c d : ℚ) : num a b + num c d = num (a + c) (b + d) :=
  Subtype.ext (by simp only [num, Subring.coe_add]; push_cast; ring)

theorem num_mul (a b c d : ℚ) : num a b * num c d = num (a * c + 2 * b * d) (a * d + b * c) :=
  Subtype.ext (by
    simp only [num, Subring.coe_mul]
    push_cast
    linear_combination (b * d : ℝ) * sq_root)

/-- The solution `√2` of `x² = 2` in this world. -/
noncomputable def root : World := num 0 1

theorem coe_root : (root : ℝ) = √2 := by simp [root, num]

theorem neg_root : -root = num 0 (-1) := Subtype.ext (by simp [root, num])

/-- The map `a + b √2 ↦ a - b √2`. -/
noncomputable def swapFun (x : World) : World :=
  num (exists_num x).choose (-(exists_num x).choose_spec.choose)

theorem swapFun_num (a b : ℚ) : swapFun (num a b) = num a (-b) := by
  have h := num_inj (exists_num (num a b)).choose_spec.choose_spec
  exact congrArg₂ (fun c d => num c (-d)) h.1.symm h.2.symm

/-- The map `a + b √2 ↦ a - b √2` is a bijection that respects sums and products. -/
noncomputable def swap : World ≃+* World where
  toFun := swapFun
  invFun := swapFun
  left_inv x := by
    obtain ⟨a, b, rfl⟩ := exists_num x
    rw [swapFun_num, swapFun_num, neg_neg]
  right_inv x := by
    obtain ⟨a, b, rfl⟩ := exists_num x
    rw [swapFun_num, swapFun_num, neg_neg]
  map_add' x y := by
    obtain ⟨a, b, rfl⟩ := exists_num x
    obtain ⟨c, d, rfl⟩ := exists_num y
    simp only [num_add, swapFun_num, neg_add]
  map_mul' x y := by
    obtain ⟨a, b, rfl⟩ := exists_num x
    obtain ⟨c, d, rfl⟩ := exists_num y
    simp only [num_mul, swapFun_num]
    congr 1 <;> ring

theorem swap_num (a b : ℚ) : swap (num a b) = num a (-b) := swapFun_num a b

theorem swap_root : swap root = -root := by rw [root, swap_num, ← neg_root, root]

/-- Sums, products, negatives, `0` and `1` of this world, as the symbols of the language of rings. -/
noncomputable instance : FirstOrder.Ring.CompatibleRing World :=
  FirstOrder.Ring.compatibleRingOfRing World

open FirstOrder FirstOrder.Ring in
/-- What can be said about an element with sums, products, `0`, `1`, "equal", "and", "not" and "for all
elements" is true of `√2` exactly if it is true of `-√2`. -/
theorem same_sentences (φ : Language.ring.Formula Unit) :
    φ.Realize (fun _ => root) ↔ φ.Realize (fun _ => -root) := by
  have h := Language.StrongHomClass.realize_formula (languageEquivEquivRingEquiv.symm swap) φ
    (v := fun _ => root)
  rw [← h]
  have e : (languageEquivEquivRingEquiv.symm swap) ∘ (fun _ : Unit => root) = fun _ => -root :=
    funext fun _ => swap_root
  rw [e]

/-- If the square of `a + b √2` is `√2` or `-√2`, then `a² + 2 b² = 0`. -/
theorem no_root_step (a b : ℚ) (h : num a b ^ 2 = root ∨ num a b ^ 2 = -root) :
    a ^ 2 + 2 * b ^ 2 = 0 := by
  rw [neg_root, root, sq, num_mul] at h
  rcases h with h | h
  · linarith [(num_inj h).1]
  · linarith [(num_inj h).1]

theorem no_root (z : World) : z ^ 2 ≠ root ∧ z ^ 2 ≠ -root := by
  obtain ⟨a, b, rfl⟩ := exists_num z
  have key : ¬ (num a b ^ 2 = root ∨ num a b ^ 2 = -root) := by
    intro h
    have h0 := no_root_step a b h
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    subst hb ha
    rw [neg_root, root, sq, num_mul] at h
    rcases h with h | h
    · have := (num_inj h).2
      norm_num at this
    · have := (num_inj h).2
      norm_num at this
  exact ⟨fun h => key (Or.inl h), fun h => key (Or.inr h)⟩

open FirstOrder FirstOrder.Ring in
/-- Drill `dev.set.numbers.unique.three-books/tell-them-apart`. The two solutions of `x² = 2` in the world of the
numbers `a + b √2` are `√2 > 0` and `-√2 < 0`. In the order of the options: neither is a square in this world;
the product of each with itself is `2`; they are different, their sum is `0` and the double of `√2` is not;
the map `a + b √2 ↦ a - b √2` is a bijection that respects sums and products and exchanges them. Therefore
every formula in the language of rings, which knows only sums, products, negatives, `0` and `1`, is true of
one exactly if it is true of the other. Then the rest of the explanation: a root would need
`a² + 2 b² = 0`, and among the real numbers `√2` is a square and `-√2` is not. -/
theorem tell_them_apart :
    ((∀ x : World, x ^ 2 = 2 ↔ x = root ∨ x = -root) ∧
      (root : ℝ) = √2 ∧ (0 : ℝ) < (root : ℝ) ∧ ((-root : World) : ℝ) < 0) ∧
    ((¬ ∃ z : World, z ^ 2 = root) ∧ ¬ ∃ z : World, z ^ 2 = -root) ∧
    (root * root = 2 ∧ -root * -root = 2) ∧
    (root ≠ -root ∧ root + -root = 0 ∧ root + root ≠ 0) ∧
    (∃ τ : World ≃+* World, (∀ a b, τ (num a b) = num a (-b)) ∧ τ root = -root ∧ τ (-root) = root) ∧
    (∀ φ : Language.ring.Formula Unit,
      φ.Realize (fun _ => root) ↔ φ.Realize (fun _ => -root)) ∧
    (∀ a b, num a b ^ 2 = root ∨ num a b ^ 2 = -root → a ^ 2 + 2 * b ^ 2 = 0) ∧
    (∃ z : ℝ, z ^ 2 = √2) ∧ ¬ ∃ z : ℝ, z ^ 2 = -√2 := by
  have p : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have r2 : root * root = 2 := Subtype.ext (by
    rw [Subring.coe_mul, coe_root, sq_root]
    rfl)
  have n0 : root + root ≠ 0 := fun h => by
    have h1 := congrArg Subtype.val h
    rw [Subring.coe_add, coe_root, Subring.coe_zero] at h1
    linarith
  refine ⟨⟨fun x => ?_, coe_root, coe_root ▸ p, ?_⟩,
    ⟨fun ⟨z, h⟩ => (no_root z).1 h, fun ⟨z, h⟩ => (no_root z).2 h⟩, ⟨r2, by rw [neg_mul_neg, r2]⟩,
    ⟨fun h => n0 (eq_neg_iff_add_eq_zero.1 h), add_neg_cancel _, n0⟩,
    ⟨swap, swap_num, swap_root, by rw [map_neg, swap_root, neg_neg]⟩, same_sentences, no_root_step,
    ⟨√√2, Real.sq_sqrt p.le⟩, ?_⟩
  · rw [← r2, ← sq, sq_eq_sq_iff_eq_or_eq_neg]
  · rw [Subring.coe_neg, coe_root]
    linarith
  · rintro ⟨z, hz⟩
    linarith [sq_nonneg z]

/-- The map `f` is as in the question: `f(1) = 1`, and it respects sums and products. -/
def Respects (f : ℝ → ℝ) : Prop :=
  f 1 = 1 ∧ (∀ x y, f (x + y) = f x + f y) ∧ ∀ x y, f (x * y) = f x * f y

/-- Drill `dev.set.numbers.unique.three-books/where-does-root-five-go`. For every such map `f(√5) = √5`, and there
is such a map. In no case is the value `-√5`, or a number other than `√5`, or `5`. Then the notes and the
explanation: `f(5) = 5`, `f(√5)² = 5`, from which only `√5` or `-√5` follows; `√5` is a square of a real number
and `-√5` is not; and `f` sends squares to numbers that are not negative. -/
theorem where_does_root_five_go :
    ((∀ f, Respects f → f √5 = √5) ∧
      (¬ ∃ f, Respects f ∧ f √5 = -√5) ∧
      (¬ ∀ y : ℝ, ∃ f, Respects f ∧ f √5 = y) ∧
      ¬ ∃ f, Respects f ∧ f √5 = 5) ∧
    (∃ f, Respects f) ∧
    (∀ f, Respects f → f 5 = 5 ∧ f √5 ^ 2 = f 5) ∧
    (∀ y : ℝ, y ^ 2 = 5 ↔ y = √5 ∨ y = -√5) ∧
    ((∃ z : ℝ, √5 = z ^ 2) ∧ ¬ ∃ z : ℝ, -√5 = z ^ 2) ∧
    (∀ f, Respects f → ∀ z, f (z ^ 2) = f z ^ 2 ∧ 0 ≤ f (z ^ 2)) := by
  have p : (0 : ℝ) < √5 := Real.sqrt_pos.2 (by norm_num)
  have s : √5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  have five : ∀ f, Respects f → f 5 = 5 ∧ f √5 ^ 2 = f 5 := by
    rintro f ⟨h1, ha, hm⟩
    constructor
    · rw [show (5 : ℝ) = 1 + 1 + 1 + 1 + 1 by norm_num, ha, ha, ha, ha, h1]
    · rw [sq, ← hm, ← sq, s]
  have sqs : ∀ f, Respects f → ∀ z, f (z ^ 2) = f z ^ 2 ∧ 0 ≤ f (z ^ 2) := by
    rintro f ⟨-, -, hm⟩ z
    have e : f (z ^ 2) = f z ^ 2 := by rw [sq, hm, ← sq]
    exact ⟨e, e ▸ sq_nonneg _⟩
  have two : ∀ y : ℝ, y ^ 2 = 5 ↔ y = √5 ∨ y = -√5 := fun y => by
    rw [← sq_eq_sq_iff_eq_or_eq_neg, s]
  have r : √5 = √√5 ^ 2 := (Real.sq_sqrt p.le).symm
  have main : ∀ f, Respects f → f √5 = √5 := by
    intro f hf
    have h0 : 0 ≤ f √5 := by
      rw [r]
      exact (sqs f hf _).2
    rcases (two _).1 ((five f hf).2.trans (five f hf).1) with h | h
    · exact h
    · linarith
  refine ⟨⟨main, ?_, fun h => ?_, ?_⟩, ⟨id, rfl, fun _ _ => rfl, fun _ _ => rfl⟩, five, two,
    ⟨⟨_, r⟩, ?_⟩, sqs⟩
  · rintro ⟨f, hf, h⟩
    linarith [main f hf]
  · obtain ⟨f, hf, h⟩ := h 0
    linarith [main f hf]
  · rintro ⟨f, hf, h⟩
    have := main f hf
    nlinarith
  · rintro ⟨z, hz⟩
    linarith [sq_nonneg z]

end Arche.Drills.Items.ThreeBooks
