import Arche.Lessons.First.W1Numbers.Reals
import Arche.Lessons.Approximation.Roots

set_option autoImplicit false

namespace Arche.Developments.ThreeDots.Claim1

open Arche.Lessons.First.W1Numbers.Reals

/-!
Certificate for the claim `m1` of `dev.set.numbers.reals.three-dots`, stated in the sections
"What is written there" and "Take the list as the number".

`IsCauchy` ("settles"), `IsNull`, `Equivalent`, the set of classes `R` and the class `cls x _` are
those of the certificate of `set.numbers.reals-work`. In a sequence of decimals the member with the
index `n` is the one with `n` places after the point.
-/

/-- The decimal with integer part `a` and digits `d 0, d 1, ...`, cut off after `n` places. -/
def cut (a : ℤ) (d : ℕ → ℕ) (n : ℕ) : ℚ := a + ∑ i ∈ Finset.range n, d i * (1 / 10 : ℚ) ^ (i + 1)

/-- `y` is the largest decimal number with `n` places whose square is not above `2`. -/
def IsRootDecimal (n : ℕ) (y : ℚ) : Prop := IsGreatest {y : ℚ | ∃ k : ℕ, y = k / 10 ^ n ∧ y ^ 2 ≤ 2} y

/-- The sum `1 + 1/2 + ... + 1/n`. -/
def H (n : ℕ) : ℚ := ∑ i ∈ Finset.range n, 1 / ((i : ℚ) + 1)

/-- The powers of `1/10` become small. -/
theorem small_power {ε : ℚ} (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, (1 / 10 : ℚ) ^ n < ε := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (show (1 / 10 : ℚ) < 1 by norm_num)
  exact ⟨N, fun n hn =>
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans_lt hN⟩

/-- If all later members lie between `x n` and `x n + 1/10^n`, any two of them differ by less than
`1/10^n`. -/
theorem close_of_band {x : ℕ → ℚ}
    (h : ∀ n m, n ≤ m → x n ≤ x m ∧ x m < x n + (1 / 10) ^ n) :
    ∀ n, ∀ m ≥ n, ∀ k ≥ n, |x m - x k| < (1 / 10) ^ n := by
  intro n m hm k hk
  have h1 := h n m hm
  have h2 := h n k hk
  exact abs_lt.2 ⟨by linarith, by linarith⟩

theorem settles_of_close {x : ℕ → ℚ}
    (h : ∀ n, ∀ m ≥ n, ∀ k ≥ n, |x m - x k| < (1 / 10) ^ n) : IsCauchy x := by
  intro ε hε
  obtain ⟨N, hN⟩ := small_power hε
  exact ⟨N, fun m hm k hk => (h N m hm k hk).trans (hN N le_rfl)⟩

theorem cut_band (a : ℤ) (d : ℕ → ℕ) (hd : ∀ i, d i ≤ 9) (n m : ℕ) (h : n ≤ m) :
    cut a d n ≤ cut a d m ∧ cut a d m < cut a d n + (1 / 10) ^ n := by
  have key : cut a d n ≤ cut a d m ∧
      cut a d m + (1 / 10) ^ m ≤ cut a d n + (1 / 10) ^ n := by
    induction m, h using Nat.le_induction with
    | base => exact ⟨le_rfl, le_rfl⟩
    | succ m _ ih =>
      have e : cut a d (m + 1) = cut a d m + d m * (1 / 10 : ℚ) ^ (m + 1) := by
        simp only [cut, Finset.sum_range_succ, add_assoc]
      have p : (0 : ℚ) < (1 / 10) ^ (m + 1) := by positivity
      have q : (1 / 10 : ℚ) ^ m = 10 * (1 / 10) ^ (m + 1) := by rw [pow_succ]; ring
      have d9 : (d m : ℚ) ≤ 9 := by exact_mod_cast hd m
      have d0 : (0 : ℚ) ≤ d m := Nat.cast_nonneg _
      rw [e]
      exact ⟨by nlinarith [ih.1], by nlinarith [ih.2]⟩
  have p : (0 : ℚ) < (1 / 10) ^ m := by positivity
  exact ⟨key.1, by linarith [key.2]⟩

theorem cut_nines (n : ℕ) : cut 0 (fun _ => 9) n = 1 - (1 / 10) ^ n := by
  induction n with
  | zero => simp [cut]
  | succ n ih =>
    have e : cut 0 (fun _ => 9) (n + 1) = cut 0 (fun _ => 9) n + 9 * (1 / 10 : ℚ) ^ (n + 1) := by
      simp only [cut, Finset.sum_range_succ, add_assoc, Nat.cast_ofNat]
    rw [e, ih, pow_succ]; ring

theorem root_exists (n : ℕ) : ∃ y, IsRootDecimal n y := by
  have p : (0 : ℚ) < 10 ^ n := by positivity
  have iff (k : ℕ) : ((k : ℚ) / 10 ^ n) ^ 2 ≤ 2 ↔ k ≤ Nat.sqrt (2 * (10 ^ n) ^ 2) := by
    rw [Nat.le_sqrt', div_pow, div_le_iff₀ (by positivity)]
    exact_mod_cast Iff.rfl
  refine ⟨(Nat.sqrt (2 * (10 ^ n) ^ 2) : ℕ) / 10 ^ n, ⟨_, rfl, (iff _).2 le_rfl⟩, ?_⟩
  rintro _ ⟨k, rfl, hk⟩
  have : (k : ℚ) ≤ (Nat.sqrt (2 * (10 ^ n) ^ 2) : ℕ) := Nat.cast_le.2 ((iff k).1 hk)
  gcongr

theorem root_bounds {n : ℕ} {y : ℚ} (h : IsRootDecimal n y) :
    1 ≤ y ∧ y ^ 2 ≤ 2 ∧ 2 < (y + (1 / 10) ^ n) ^ 2 := by
  have p : (0 : ℚ) < 10 ^ n := by positivity
  obtain ⟨⟨k, hk, hy⟩, top⟩ := h
  refine ⟨top ⟨10 ^ n, by push_cast; field_simp, by norm_num⟩, hy, ?_⟩
  by_contra! le
  have e : y + (1 / 10) ^ n = ((k + 1 : ℕ) : ℚ) / 10 ^ n := by
    rw [hk, one_div_pow]; push_cast; ring
  have h1 := top ⟨k + 1, e, le⟩
  have h2 : (0 : ℚ) < (1 / 10) ^ n := by positivity
  linarith

theorem root_band {r : ℕ → ℚ} (h : ∀ n, IsRootDecimal n (r n)) (n m : ℕ) (hm : n ≤ m) :
    r n ≤ r m ∧ r m < r n + (1 / 10) ^ n := by
  constructor
  · obtain ⟨⟨k, hk, hy⟩, -⟩ := h n
    refine (h m).2 ⟨k * 10 ^ (m - n), ?_, hy⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [hk, Nat.add_sub_cancel_left, pow_add]; push_cast; field_simp
  · have a := root_bounds (h n)
    have b := root_bounds (h m)
    have p : (0 : ℚ) < (1 / 10) ^ n := by positivity
    exact lt_of_pow_lt_pow_left₀ 2 (by linarith [a.1]) (b.2.1.trans_lt a.2.2)

/-- From the `n`th member to the `2n`th there are `n` steps, each at least `1/(2n)`. -/
theorem harmonic_gap (n : ℕ) (hn : 1 ≤ n) : 1 / 2 ≤ H (2 * n) - H n := by
  have p : (0 : ℚ) < n := by exact_mod_cast hn
  have e : H (2 * n) - H n = ∑ i ∈ Finset.range n, 1 / (((n + i : ℕ) : ℚ) + 1) := by
    rw [H, H, two_mul, Finset.sum_range_add]; ring
  have c : (1 / 2 : ℚ) = ∑ _i ∈ Finset.range n, 1 / (2 * (n : ℚ)) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  rw [e, c]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : ((n + i : ℕ) : ℚ) + 1 ≤ 2 * n := by
    have := Finset.mem_range.1 hi
    exact_mod_cast (by omega : n + i + 1 ≤ 2 * n)
  exact one_div_le_one_div_of_le (by positivity) hi'

theorem harmonic_step (n : ℕ) : H (n + 1) - H n = 1 / ((n : ℚ) + 1) := by
  rw [H, H, Finset.sum_range_succ]; ring

theorem harmonic_not : ¬ IsCauchy H := by
  intro h
  obtain ⟨N, hN⟩ := h (1 / 2) (by norm_num)
  have h1 := hN (2 * (N + 1)) (by omega) (N + 1) (by omega)
  linarith [harmonic_gap (N + 1) (by omega), le_abs_self (H (2 * (N + 1)) - H (N + 1))]

/-- No fraction has the square `2`, from the certified `nt.approx.root-two`. -/
theorem no_root (x : ℚ) : x ^ 2 ≠ 2 := by
  intro h
  refine Arche.Lessons.Approximation.Roots.parity x.num x.den (by exact_mod_cast x.pos) ?_
  have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have e : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
  have : (x.num : ℚ) ^ 2 = 2 * (x.den : ℚ) ^ 2 := by rw [e, mul_pow, h]
  exact_mod_cast this

/-- A sequence settles exactly if Mathlib calls it a Cauchy sequence. -/
theorem isCauSeq_iff (x : ℕ → ℚ) : IsCauchy x ↔ IsCauSeq abs x := by
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun j hj => hN j hj N le_rfl⟩
  · intro h ε hε
    obtain ⟨N, hN⟩ := h _ (half_pos hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h1 := abs_lt.1 (hN m hm)
    have h2 := abs_lt.1 (hN n hn)
    exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- A sequence that settles, as an element of Mathlib's type of Cauchy sequences. -/
def toCau (x : ℕ → ℚ) (hx : IsCauchy x) : CauSeq ℚ abs := ⟨x, (isCauSeq_iff x).1 hx⟩

/-- The class of a sequence goes to the class that Mathlib forms of the same sequence. -/
noncomputable def toReal : R → ℝ :=
  Quotient.lift (fun x : Seq => Real.mk (toCau x.1 x.2))
    fun _ _ h => Real.mk_eq.2 h

theorem toReal_cls (x : ℕ → ℚ) (hx : IsCauchy x) :
    toReal (cls x hx) = Real.mk (toCau x hx) := rfl

theorem toReal_bijective : Function.Bijective toReal := by
  constructor
  · intro a b h
    obtain ⟨x, hx, rfl⟩ := cls_surj a
    obtain ⟨y, hy, rfl⟩ := cls_surj b
    rw [toReal_cls, toReal_cls, Real.mk_eq] at h
    exact (cls_eq_iff hx hy).2 h
  · intro r
    induction r using Real.ind_mk with
    | h y => exact ⟨cls y.1 ((isCauSeq_iff _).2 y.2), rfl⟩

theorem toReal_lt (a b : R) : a < b ↔ toReal a < toReal b := by
  obtain ⟨x, hx, rfl⟩ := cls_surj a
  obtain ⟨y, hy, rfl⟩ := cls_surj b
  rw [cls_lt, toReal_cls, toReal_cls, Real.mk_lt]
  constructor
  · rintro ⟨δ, hδ, N, hN⟩
    exact ⟨δ, hδ, N, fun n hn => le_sub_iff_add_le'.2 (hN n hn)⟩
  · rintro ⟨δ, hδ, N, hN⟩
    exact ⟨δ, hδ, N, fun n hn => le_sub_iff_add_le'.1 (hN n hn)⟩

theorem toReal_add (a b : R) : toReal (a + b) = toReal a + toReal b := by
  obtain ⟨x, hx, rfl⟩ := cls_surj a
  obtain ⟨y, hy, rfl⟩ := cls_surj b
  exact Real.mk_add (f := toCau x hx) (g := toCau y hy)

theorem toReal_mul (a b : R) : toReal (a * b) = toReal a * toReal b := by
  obtain ⟨x, hx, rfl⟩ := cls_surj a
  obtain ⟨y, hy, rfl⟩ := cls_surj b
  exact Real.mk_mul (f := toCau x hx) (g := toCau y hy)

/-- The claim `m1`. -/
theorem certificate :
    -- every decimal, cut off after `0, 1, 2, ...` places: from the place `n` on any two members
    -- differ by less than `1/10^n`, so the sequence settles
    (∀ (a : ℤ) (d : ℕ → ℕ), (∀ i, d i ≤ 9) →
      (∀ n, ∀ m ≥ n, ∀ k ≥ n, |cut a d m - cut a d k| < (1 / 10) ^ n) ∧ IsCauchy (cut a d)) ∧
    -- the first list of the page is of this kind
    (∀ n, cut 0 (fun _ => 9) n = 1 - (1 / 10) ^ n) ∧
    -- the second list exists, and the same holds for it
    (∀ n, ∃ y, IsRootDecimal n y) ∧
    (∀ r : ℕ → ℚ, (∀ n, IsRootDecimal n (r n)) →
      (∀ n, 1 ≤ r n ∧ r n ^ 2 ≤ 2 ∧ 2 < (r n + (1 / 10) ^ n) ^ 2) ∧
      (∀ n, ∀ m ≥ n, ∀ k ≥ n, |r m - r k| < (1 / 10) ^ n) ∧ IsCauchy r) ∧
    -- the harmonic sums: the steps decrease and go to `0`, but the sums do not settle
    (∀ n, H (n + 1) - H n = 1 / ((n : ℚ) + 1)) ∧
    (∀ n, H (n + 2) - H (n + 1) < H (n + 1) - H n) ∧
    (IsNull fun n => H (n + 1) - H n) ∧
    (∀ n, 1 ≤ n → 1 / 2 ≤ H (2 * n) - H n) ∧ ¬ IsCauchy H ∧
    -- no fraction has the square `2`
    (∀ x : ℚ, x ^ 2 ≠ 2) ∧
    -- the relation is an equivalence relation, and `R` is the set of its classes
    (∀ x y : Seq, Equivalent x y ↔ IsNull fun n => x.1 n - y.1 n) ∧ Equivalence Equivalent ∧
    (∀ a : R, ∃ x hx, a = cls x hx) ∧
    (∀ x y hx hy, cls x hx = cls y hy ↔ IsNull fun n => x n - y n) ∧
    -- `0.999... = 1`, although every member is less than `1`
    (∀ n : ℕ, (1 - (1 / 10) ^ (n + 1) : ℚ) < 1) ∧
    (∃ h : IsCauchy fun n => 1 - (1 / 10) ^ (n + 1), cls _ h = 1) ∧
    -- Mathlib's real numbers: `R` and `ℝ` correspond, class of `x` to class of `x`
    (∀ x : ℕ → ℚ, IsCauchy x ↔ IsCauSeq abs x) ∧
    ∃ f : R → ℝ, Function.Bijective f ∧
      (∀ x hx (h : IsCauSeq abs x), f (cls x hx) = Real.mk (⟨x, h⟩ : CauSeq ℚ abs)) ∧
      (∀ a b, f (a + b) = f a + f b) ∧ (∀ a b, f (a * b) = f a * f b) ∧
      ∀ a b, a < b ↔ f a < f b := by
  have nine : IsNull fun n => (1 - (1 / 10) ^ (n + 1) : ℚ) - 1 := by
    intro ε hε
    obtain ⟨N, hN⟩ := small_power hε
    refine ⟨N, fun n hn => ?_⟩
    have p : (0 : ℚ) < (1 / 10) ^ (n + 1) := by positivity
    simp only [sub_sub_cancel_left, abs_neg, abs_of_pos p]
    exact hN _ (by omega)
  have nineC : IsCauchy fun n => (1 - (1 / 10) ^ (n + 1) : ℚ) := by
    intro ε hε
    obtain ⟨N, hN⟩ := nine _ (half_pos hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h1 := abs_lt.1 (hN m hm)
    have h2 := abs_lt.1 (hN n hn)
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  refine ⟨fun a d hd => ?_, cut_nines, root_exists, fun r hr => ?_, harmonic_step, fun n => ?_, ?_,
    harmonic_gap, harmonic_not, no_root, fun _ _ => Iff.rfl, equivalent_equivalence, cls_surj,
    fun _ _ hx hy => cls_eq_iff hx hy, fun n => ?_, ⟨nineC, (cls_eq_iff _ _).2 nine⟩,
    isCauSeq_iff, toReal, toReal_bijective, fun _ _ _ => rfl, toReal_add, toReal_mul, toReal_lt⟩
  · have h := close_of_band (cut_band a d hd)
    exact ⟨h, settles_of_close h⟩
  · have h := close_of_band (root_band hr)
    exact ⟨fun n => root_bounds (hr n), h, settles_of_close h⟩
  · rw [harmonic_step n, show n + 2 = n + 1 + 1 from rfl, harmonic_step (n + 1)]
    push_cast
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  · intro ε hε
    obtain ⟨N, hN⟩ := small_fraction hε
    refine ⟨N, fun n hn => ?_⟩
    simp only [harmonic_step]
    rw [abs_of_pos (by positivity)]
    exact hN n hn
  · exact sub_lt_self _ (by positivity)

end Arche.Developments.ThreeDots.Claim1
