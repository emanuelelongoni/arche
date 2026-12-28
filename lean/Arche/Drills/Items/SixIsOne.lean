import Arche.Lessons.Next.N1Cancel.Corner
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.NumberTheory.Real.Irrational

set_option autoImplicit false

namespace Arche.Drills.Items.SixIsOne

/-!
Certificates for the drills of `library/drills/dev.ring.cancel.corner.six-is-one.yaml`.

The clock with `n` hours is `ZMod n`, and `multiples n d` is the set of the classes of `dk` with an
integer `k`. The places of a sequence are counted from `0`, so the place `n` of a drill is `n - 1`
here.
-/

open Filter Topology Arche.Lessons.Next.N1Cancel.Corner

/-- A one of a set `S` is an element `e` of `S` with `es = s = se` for all `s` in `S`. -/
def IsOneOf {R : Type*} [Mul R] (S : Set R) (e : R) : Prop :=
  e ∈ S ∧ ∀ s ∈ S, e * s = s ∧ s * e = s

/-- A set has at most one one. -/
theorem IsOneOf.unique {R : Type*} [Mul R] {S : Set R} {e f : R} (he : IsOneOf S e)
    (hf : IsOneOf S f) : e = f :=
  ((hf.2 e he.1).2).symm.trans (he.2 f hf.1).1

/-! ### Which one? -/

/-- The multiples of `d` may be written with the hours themselves in place of the integers. -/
theorem mem_multiples (n d : ℕ) (s : ZMod n) : s ∈ multiples n d ↔ ∃ k : ZMod n, s = d * k := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; rfl⟩
  · rintro ⟨k, rfl⟩
    obtain ⟨l, rfl⟩ := ZMod.intCast_surjective k
    exact ⟨l, by push_cast; rfl⟩

/-- A multiple of `d` that leaves `d` as it is leaves all multiples of `d` as they are. -/
theorem isOneOf_of {n d : ℕ} {e : ZMod n} (k : ZMod n) (hk : e = d * k) (h : e * d = d) :
    IsOneOf (multiples n d) e := by
  refine ⟨(mem_multiples n d e).2 ⟨k, hk⟩, fun s hs => ?_⟩
  obtain ⟨l, rfl⟩ := (mem_multiples n d s).1 hs
  have h1 : e * (d * l) = d * l := by rw [← mul_assoc, h]
  exact ⟨h1, by rw [mul_comm, h1]⟩

/-- `one-of-the-multiples`: among the numbers from `0` to `n - 1` the one of the multiples of `d` is
`9` for `12` and `3`, `4` for `12` and `4`, `25` for `30` and `5`, `6` for `30` and `6`, and no other
number is one. In each case it is the only number from `0` to `n - 1` that is divisible by `d` and
leaves the remainder `1` on division by `n / d`. -/
theorem one_of_the_multiples :
    (∀ x : ℕ, x < 12 → (IsOneOf (multiples 12 3) (x : ZMod 12) ↔ x = 9)) ∧
    (∀ x : ℕ, x < 12 → (IsOneOf (multiples 12 4) (x : ZMod 12) ↔ x = 4)) ∧
    (∀ x : ℕ, x < 30 → (IsOneOf (multiples 30 5) (x : ZMod 30) ↔ x = 25)) ∧
    (∀ x : ℕ, x < 30 → (IsOneOf (multiples 30 6) (x : ZMod 30) ↔ x = 6)) ∧
    (∀ x < 12, 3 ∣ x ∧ x % 4 = 1 ↔ x = 9) ∧ (∀ x < 12, 4 ∣ x ∧ x % 3 = 1 ↔ x = 4) ∧
    (∀ x < 30, 5 ∣ x ∧ x % 6 = 1 ↔ x = 25) ∧ (∀ x < 30, 6 ∣ x ∧ x % 5 = 1 ↔ x = 6) := by
  have key : ∀ (n d a : ℕ), a < n → IsOneOf (multiples n d) (a : ZMod n) →
      ∀ x < n, IsOneOf (multiples n d) (x : ZMod n) ↔ x = a := by
    refine fun n d a ha h x hx => ⟨fun h1 => ?_, fun h1 => h1 ▸ h⟩
    have h2 := (ZMod.natCast_eq_natCast_iff' x a n).1 (h1.unique h)
    rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt ha] at h2
  refine ⟨key 12 3 9 (by norm_num) (isOneOf_of 3 (by decide) (by decide)),
    key 12 4 4 (by norm_num) (isOneOf_of 1 (by decide) (by decide)),
    key 30 5 25 (by norm_num) (isOneOf_of 5 (by decide) (by decide)),
    key 30 6 6 (by norm_num) (isOneOf_of 1 (by decide) (by decide)),
    by decide, by decide, by decide, by decide⟩

/-- For `n = dc` the multiples of `d` have a one exactly if `d` and `c` have the greatest common
divisor `1`. -/
theorem has_one_iff (d c : ℕ) (hd : 0 < d) (hc : 0 < c) :
    (∃ e, IsOneOf (multiples (d * c) d) e) ↔ Nat.gcd d c = 1 := by
  have h := (multiplesOne.1 (d * c) d (Nat.mul_pos hd hc) hd (dvd_mul_right d c)).1
  rw [Nat.mul_div_cancel_left c hd] at h
  rw [← h]
  exact ⟨fun ⟨e, he, h⟩ => ⟨e, he, fun s hs => (h s hs).1⟩,
    fun ⟨e, he, h⟩ => ⟨e, he, fun s hs => ⟨h s hs, (mul_comm s e).trans (h s hs)⟩⟩⟩

/-- `have-a-one`: the multiples of `3` with `15` hours and those of `4` with `100` hours have a one.
The multiples of `2` with `12`, of `10` with `100` and of `6` with `18` hours have none. The reason
holds for all `n = dc`: there is a one exactly if `d` and `c` have no common divisor greater than
`1`. For the multiples of `4` with `100` hours the one is `76`. -/
theorem have_a_one :
    (¬ ∃ e, IsOneOf (multiples 12 2) e) ∧ (∃ e, IsOneOf (multiples 15 3) e) ∧
    (¬ ∃ e, IsOneOf (multiples 100 10) e) ∧ (∃ e, IsOneOf (multiples 100 4) e) ∧
    (¬ ∃ e, IsOneOf (multiples 18 6) e) ∧
    (∀ d c : ℕ, 0 < d → 0 < c →
      ((∃ e, IsOneOf (multiples (d * c) d) e) ↔ ∀ t, t ∣ d → t ∣ c → ¬ 1 < t)) ∧
    IsOneOf (multiples 100 4) 76 := by
  refine ⟨fun h => ?_, (has_one_iff 3 5 (by norm_num) (by norm_num)).2 (by norm_num), fun h => ?_,
    (has_one_iff 4 25 (by norm_num) (by norm_num)).2 (by norm_num), fun h => ?_,
    fun d c hd hc => ?_, isOneOf_of 19 (by decide) (by decide)⟩
  · exact absurd ((has_one_iff 2 6 (by norm_num) (by norm_num)).1 h) (by norm_num)
  · exact absurd ((has_one_iff 10 10 (by norm_num) (by norm_num)).1 h) (by norm_num)
  · exact absurd ((has_one_iff 6 3 (by norm_num) (by norm_num)).1 h) (by norm_num)
  · rw [has_one_iff d c hd hc]
    constructor
    · intro h t h1 h2 h3
      have := Nat.le_of_dvd one_pos (h ▸ Nat.dvd_gcd h1 h2)
      omega
    · intro h
      have h1 := h _ (Nat.gcd_dvd_left d c) (Nat.gcd_dvd_right d c)
      have h2 := Nat.gcd_pos_of_pos_left c hd
      omega

/-- The set `S` contains `1` and with `x` and `y` also `x - y` and `xy`. -/
def Test {R : Type*} [Ring R] (S : Set R) : Prop :=
  1 ∈ S ∧ ∀ x ∈ S, ∀ y ∈ S, x - y ∈ S ∧ x * y ∈ S

/-- The real cube root of `2`. -/
noncomputable def cubeRoot : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)

theorem cubeRoot_pow : cubeRoot ^ 3 = 2 := by
  rw [cubeRoot, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

theorem cubeRoot_irrational : Irrational cubeRoot := by
  refine irrational_nrt_of_notint_nrt 3 2 (by rw [cubeRoot_pow]; norm_num) ?_ (by norm_num)
  rintro ⟨y, hy⟩
  have h : (y : ℝ) ^ 3 = 2 := by rw [← hy, cubeRoot_pow]
  have h1 : y ^ 3 = 2 := by exact_mod_cast h
  rcases le_or_gt y 1 with h2 | h2
  · nlinarith [sq_nonneg (y + 1), sq_nonneg y, mul_nonneg (sub_nonneg.2 h2) (sq_nonneg y),
      mul_nonneg (sub_nonneg.2 h2) (sq_nonneg (y + 1))]
  · have h3 : 2 ≤ y := h2
    nlinarith [mul_nonneg (sub_nonneg.2 h3) (sq_nonneg y), mul_self_le_mul_self (by norm_num) h3]

/-- The square of the cube root of `2` is not `a + b∛2` with integers `a` and `b`. -/
theorem cubeRoot_sq (a b : ℤ) : cubeRoot * cubeRoot ≠ a + b * cubeRoot := by
  intro h
  have h3 := cubeRoot_pow
  have h1 : ((a + b ^ 2 : ℤ) : ℝ) * cubeRoot = ((2 - a * b : ℤ) : ℝ) := by
    push_cast
    linear_combination h3 - (cubeRoot + b) * h
  by_cases h0 : a + b ^ 2 = 0
  · rw [h0, Int.cast_zero, zero_mul] at h1
    have h2 : 2 - a * b = 0 := by exact_mod_cast h1.symm
    have h4 : (-b) ^ 3 = 2 := by linear_combination -h2 - b * h0
    refine cubeRoot_irrational ⟨((-b : ℤ) : ℚ), ?_⟩
    have h5 : ((-b : ℤ) : ℝ) ^ 3 = cubeRoot ^ 3 := by rw [h3]; exact_mod_cast h4
    have := (Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)).injective h5
    simpa using this
  · refine cubeRoot_irrational ⟨((2 - a * b : ℤ) : ℚ) / ((a + b ^ 2 : ℤ) : ℚ), ?_⟩
    have h2 : ((a + b ^ 2 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast h0
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, ← h1, mul_div_cancel_left₀ _ h2]

/-- `test-subrings`: the numbers `a + b√2`, the fractions with an odd denominator and the fractions
whose denominator is a power of `2` contain `1` and with `x` and `y` also `x - y` and `xy`. The
numbers `a + b∛2` contain `∛2` but not `∛2 · ∛2`, whose third power is `4`. The even integers do not
contain `1`, and `0 - 1` is not among `0, 1, 2, …`. -/
theorem test_subrings :
    Test {x : ℝ | ∃ a b : ℤ, x = a + b * √2} ∧
    ¬ Test {x : ℝ | ∃ a b : ℤ, x = a + b * cubeRoot} ∧
    Test {q : ℚ | ∃ a m : ℤ, Odd m ∧ q = a / m} ∧
    Test {q : ℚ | ∃ (a : ℤ) (n : ℕ), q = a / 2 ^ n} ∧
    ¬ Test {x : ℤ | Even x} ∧
    ¬ Test {x : ℤ | ∃ n : ℕ, x = n} ∧
    -- the reasons
    (∀ a b c d : ℤ, ((a : ℝ) + b * √2) * (c + d * √2) = (a * c + 2 * b * d) + (a * d + b * c) * √2) ∧
    (cubeRoot ^ 3 = 2 ∧ (cubeRoot * cubeRoot) ^ 3 = 4 ∧
      ∀ a b : ℤ, cubeRoot * cubeRoot ≠ a + b * cubeRoot) ∧
    ¬ Even (1 : ℤ) ∧ ¬ ∃ n : ℕ, (0 - 1 : ℤ) = n := by
  have two : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have formula : ∀ a b c d : ℤ,
      ((a : ℝ) + b * √2) * (c + d * √2) = (a * c + 2 * b * d) + (a * d + b * c) * √2 := by
    intro a b c d
    linear_combination (b * d : ℝ) * two
  have minus : ¬ ∃ n : ℕ, (0 - 1 : ℤ) = n := by
    rintro ⟨n, hn⟩
    omega
  refine ⟨⟨⟨1, 0, by simp⟩, ?_⟩, fun h => ?_, ⟨⟨1, 1, odd_one, by simp⟩, ?_⟩,
    ⟨⟨1, 0, by simp⟩, ?_⟩, fun h => absurd h.1 (by decide), fun h => ?_, formula,
    ⟨cubeRoot_pow, ?_, cubeRoot_sq⟩, by decide, minus⟩
  · rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩
    refine ⟨⟨a - c, b - d, by push_cast; ring⟩, ⟨a * c + 2 * b * d, a * d + b * c, ?_⟩⟩
    rw [formula]
    push_cast
    rfl
  · have h1 : cubeRoot ∈ {x : ℝ | ∃ a b : ℤ, x = a + b * cubeRoot} := ⟨0, 1, by simp⟩
    obtain ⟨a, b, hab⟩ := (h.2 _ h1 _ h1).2
    exact cubeRoot_sq a b hab
  · rintro _ ⟨a, m, hm, rfl⟩ _ ⟨b, k, hk, rfl⟩
    have h1 : (m : ℚ) ≠ 0 := by
      have : m ≠ 0 := by rintro rfl; exact absurd hm (by decide)
      exact_mod_cast this
    have h2 : (k : ℚ) ≠ 0 := by
      have : k ≠ 0 := by rintro rfl; exact absurd hk (by decide)
      exact_mod_cast this
    exact ⟨⟨a * k - m * b, m * k, hm.mul hk, by push_cast; exact div_sub_div _ _ h1 h2⟩,
      ⟨a * b, m * k, hm.mul hk, by push_cast; exact div_mul_div_comm _ _ _ _⟩⟩
  · rintro _ ⟨a, m, rfl⟩ _ ⟨b, k, rfl⟩
    have h1 : (2 : ℚ) ^ m ≠ 0 := by positivity
    have h2 : (2 : ℚ) ^ k ≠ 0 := by positivity
    exact ⟨⟨a * 2 ^ k - 2 ^ m * b, m + k, by push_cast; rw [pow_add]; exact div_sub_div _ _ h1 h2⟩,
      ⟨a * b, m + k, by push_cast; rw [pow_add]; exact div_mul_div_comm _ _ _ _⟩⟩
  · exact minus (h.2 0 ⟨0, rfl⟩ 1 ⟨1, rfl⟩).1
  · linear_combination (cubeRoot ^ 3 + 2) * cubeRoot_pow

/-- The matrix with two rows and columns and all entries `1/2`. -/
noncomputable def half : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]

/-- `another-corner`: for `e` with all entries `1/2` we have `e² = e`, and `es = s = se` holds for
the matrices with all entries `1`, `0` and `-3`. It does not hold for the unit matrix and for the
matrix with the rows `1, 1` and `0, 0`. In general `es = s` says that the two rows of `s` are equal,
`se = s` says that the two columns are equal, and both together say that all four entries are equal,
or that `s` is a multiple of `e`. -/
theorem another_corner :
    half ^ 2 = half ∧
    (half * !![1, 1; 1, 1] = !![1, 1; 1, 1] ∧ !![1, 1; 1, 1] * half = !![1, 1; 1, 1]) ∧
    ¬ (half * !![1, 0; 0, 1] = !![1, 0; 0, 1] ∧ !![1, 0; 0, 1] * half = !![1, 0; 0, 1]) ∧
    (half * !![0, 0; 0, 0] = !![0, 0; 0, 0] ∧ !![0, 0; 0, 0] * half = !![0, 0; 0, 0]) ∧
    ¬ (half * !![1, 1; 0, 0] = !![1, 1; 0, 0] ∧ !![1, 1; 0, 0] * half = !![1, 1; 0, 0]) ∧
    (half * !![-3, -3; -3, -3] = !![-3, -3; -3, -3] ∧
      !![-3, -3; -3, -3] * half = !![-3, -3; -3, -3]) ∧
    (∀ s : Matrix (Fin 2) (Fin 2) ℝ, (half * s = s ↔ ∀ j, s 0 j = s 1 j) ∧
      (s * half = s ↔ ∀ i, s i 0 = s i 1) ∧
      (half * s = s ∧ s * half = s ↔ ∃ a, s = !![a, a; a, a]) ∧
      (half * s = s ∧ s * half = s ↔ ∃ t : ℝ, s = t • half)) := by
  have hl : ∀ s : Matrix (Fin 2) (Fin 2) ℝ, half * s = s ↔ ∀ j, s 0 j = s 1 j := by
    intro s
    constructor
    · intro h j
      have h0 := congrFun (congrFun h 0) j
      have h1 := congrFun (congrFun h 1) j
      simp only [half, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h0 h1
      linarith
    · intro h
      ext i j
      have := h j
      fin_cases i <;> simp [half, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  have hr : ∀ s : Matrix (Fin 2) (Fin 2) ℝ, s * half = s ↔ ∀ i, s i 0 = s i 1 := by
    intro s
    constructor
    · intro h i
      have h0 := congrFun (congrFun h i) 0
      have h1 := congrFun (congrFun h i) 1
      simp only [half, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h0 h1
      linarith
    · intro h
      ext i j
      have := h i
      fin_cases j <;> simp [half, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  have hb : ∀ s : Matrix (Fin 2) (Fin 2) ℝ,
      half * s = s ∧ s * half = s ↔ ∃ a, s = !![a, a; a, a] := by
    intro s
    rw [hl, hr]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨s 0 0, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [← h1, ← h2]
    · rintro ⟨a, rfl⟩
      exact ⟨fun j => by fin_cases j <;> simp, fun i => by fin_cases i <;> simp⟩
  refine ⟨?_, (hb _).2 ⟨1, rfl⟩, fun h => ?_, (hb _).2 ⟨0, rfl⟩, fun h => ?_, (hb _).2 ⟨-3, rfl⟩,
    fun s => ⟨hl s, hr s, hb s, ?_⟩⟩
  · rw [pow_two]
    exact ((hb half).2 ⟨1 / 2, rfl⟩).1
  · simpa using (hl _).1 h.1 0
  · simpa using (hl _).1 h.1 0
  · rw [hb]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨2 * a, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [half] <;> ring
    · rintro ⟨t, rfl⟩
      refine ⟨t * (1 / 2), ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [half]

/-- `image-of-one`: let `f` be a map between rings, commutative or not, that respects sums and
products. Then `f(1)` is idempotent and is a one for all values. If every element of `S` is a value,
then `f(1) = 1`. If `S` is an integral domain and `f` is not the zero map, then `f(1) = 1`; this holds
also if `S` has no zero divisors and is not commutative. But `f(1) = 1` fails for the map that sends
the real number `x` to `(x, 0)`. -/
theorem image_of_one :
    (¬ ∀ (R S : Type) [Ring R] [Ring S] (f : R → S), (∀ x y, f (x + y) = f x + f y) →
      (∀ x y, f (x * y) = f x * f y) → f 1 = 1) ∧
    (∀ (R S : Type*) [Ring R] [Ring S] (f : R → S), (∀ x y, f (x + y) = f x + f y) →
      (∀ x y, f (x * y) = f x * f y) →
        f 1 ^ 2 = f 1 ∧ (∀ x, f 1 * f x = f x ∧ f x * f 1 = f x) ∧
        (Function.Surjective f → f 1 = 1)) ∧
    (∀ (R S : Type*) [Ring R] [Ring S] [IsDomain S] (f : R → S),
      (∀ x y, f (x + y) = f x + f y) → (∀ x y, f (x * y) = f x * f y) →
        (∃ x, f x ≠ 0) → f 1 = 1) ∧
    -- the example
    ((∀ x y : ℝ, ((x + y, 0) : ℝ × ℝ) = (x, 0) + (y, 0)) ∧
      (∀ x y : ℝ, ((x * y, 0) : ℝ × ℝ) = (x, 0) * (y, 0)) ∧ ((1, 0) : ℝ × ℝ) ≠ 1) := by
  have ha : ∀ x y : ℝ, ((x + y, 0) : ℝ × ℝ) = (x, 0) + (y, 0) := fun x y => by simp
  have hm : ∀ x y : ℝ, ((x * y, 0) : ℝ × ℝ) = (x, 0) * (y, 0) := fun x y => by simp
  have h1 : ((1, 0) : ℝ × ℝ) ≠ 1 := fun h => zero_ne_one (congrArg Prod.snd h)
  refine ⟨fun h => h1 (h ℝ (ℝ × ℝ) (fun x => (x, 0)) ha hm), ?_, ?_, ha, hm, h1⟩
  · intro R S _ _ f _ hf
    have h2 : ∀ x, f 1 * f x = f x ∧ f x * f 1 = f x := fun x =>
      ⟨by rw [← hf, one_mul], by rw [← hf, mul_one]⟩
    refine ⟨by rw [pow_two]; exact (h2 1).1, h2, fun hs => ?_⟩
    obtain ⟨x, hx⟩ := hs 1
    have := (h2 x).1
    rwa [hx, mul_one] at this
  · rintro R S _ _ _ f _ hf ⟨x, hx⟩
    have h2 : f 1 * f x = 1 * f x := by rw [← hf, one_mul, one_mul]
    exact mul_right_cancel₀ hx h2

/-! ### With one or without? -/

/-- `sequences-with-a-one`: real sequences are multiplied place by place. The bounded ones, those
that are `0` at the places `2, 4, 6, …` and the convergent ones have a one. Those with limit `0` and
those that are `0` from some place on have none: whatever leaves the sequences with a single `1` as
they are is `1` at every place, these sequences lie in both sets, and `1, 1, 1, …` in neither. The
place `2(n + 1)` of the drill is `2n + 1` here. -/
theorem sequences_with_a_one :
    (∃ e, IsOneOf {x : ℕ → ℝ | ∃ C, ∀ n, |x n| ≤ C} e) ∧
    (¬ ∃ e, IsOneOf {x : ℕ → ℝ | Tendsto x atTop (𝓝 0)} e) ∧
    (¬ ∃ e, IsOneOf {x : ℕ → ℝ | ∃ N, ∀ n, N ≤ n → x n = 0} e) ∧
    (∃ e, IsOneOf {x : ℕ → ℝ | ∀ n, x (2 * n + 1) = 0} e) ∧
    (∃ e, IsOneOf {x : ℕ → ℝ | ∃ t, Tendsto x atTop (𝓝 t)} e) ∧
    -- the reasons
    IsOneOf {x : ℕ → ℝ | ∃ C, ∀ n, |x n| ≤ C} 1 ∧
    IsOneOf {x : ℕ → ℝ | ∃ t, Tendsto x atTop (𝓝 t)} 1 ∧
    IsOneOf {x : ℕ → ℝ | ∀ n, x (2 * n + 1) = 0} (fun n => if n % 2 = 1 then 0 else 1) ∧
    (∀ e : ℕ → ℝ, (∀ m, e * Pi.single m 1 = Pi.single m 1) → e = 1) ∧
    (∀ m, (∃ N, ∀ n, N ≤ n → (Pi.single m 1 : ℕ → ℝ) n = 0) ∧
      Tendsto (Pi.single m 1 : ℕ → ℝ) atTop (𝓝 0)) ∧
    (¬ ∃ N, ∀ n, N ≤ n → (1 : ℕ → ℝ) n = 0) ∧ ¬ Tendsto (1 : ℕ → ℝ) atTop (𝓝 0) := by
  have b : IsOneOf {x : ℕ → ℝ | ∃ C, ∀ n, |x n| ≤ C} 1 :=
    ⟨⟨1, fun n => by simp⟩, fun s _ => ⟨one_mul s, mul_one s⟩⟩
  have c : IsOneOf {x : ℕ → ℝ | ∃ t, Tendsto x atTop (𝓝 t)} 1 :=
    ⟨⟨1, tendsto_const_nhds⟩, fun s _ => ⟨one_mul s, mul_one s⟩⟩
  have p : IsOneOf {x : ℕ → ℝ | ∀ n, x (2 * n + 1) = 0} (fun n => if n % 2 = 1 then 0 else 1) := by
    refine ⟨fun n => ite_eq_left (by omega), fun s hs => ?_⟩
    have h : (fun n => if n % 2 = 1 then 0 else 1) * s = s := by
      funext n
      by_cases hn : n % 2 = 1
      · have h1 := hs (n / 2)
        rw [show 2 * (n / 2) + 1 = n by omega] at h1
        simp [hn, h1]
      · simp [hn]
    exact ⟨h, by rw [mul_comm]; exact h⟩
  have force : ∀ e : ℕ → ℝ, (∀ m, e * Pi.single m 1 = Pi.single m 1) → e = 1 := by
    intro e h
    funext m
    simpa using congrFun (h m) m
  have z : ∀ m, ∃ N, ∀ n, N ≤ n → (Pi.single m 1 : ℕ → ℝ) n = 0 := fun m =>
    ⟨m + 1, fun n hn => Pi.single_eq_of_ne (by omega) _⟩
  have t : ∀ m, Tendsto (Pi.single m 1 : ℕ → ℝ) atTop (𝓝 0) := by
    intro m
    obtain ⟨N, hN⟩ := z m
    exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn => (hN n hn).symm⟩)
  have nz : ¬ ∃ N, ∀ n, N ≤ n → (1 : ℕ → ℝ) n = 0 := fun ⟨N, h⟩ => one_ne_zero (h N le_rfl)
  have nt : ¬ Tendsto (1 : ℕ → ℝ) atTop (𝓝 0) := fun h =>
    one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)
  refine ⟨⟨_, b⟩, ?_, ?_, ⟨_, p⟩, ⟨_, c⟩, b, c, p, force, fun m => ⟨z m, t m⟩, nz, nt⟩
  · rintro ⟨e, he, h⟩
    rw [force e fun m => (h _ (t m)).1] at he
    exact nt he
  · rintro ⟨e, he, h⟩
    rw [force e fun m => (h _ (z m)).1] at he
    exact nz he

/-- The even integers, with the sums and products of the integers. -/
def evenInts : NonUnitalSubring ℤ where
  carrier := {x | Even x}
  zero_mem' := Even.zero
  add_mem' {_ _} hx hy := Even.add hx hy
  neg_mem' {_} hx := Even.neg hx
  mul_mem' {_ y} hx _ := Even.mul_right hx y

/-- An even integer `2m`. -/
def ev (m : ℤ) : evenInts := ⟨2 * m, even_two_mul m⟩

/-- `adjoined`: the pairs `(k, x)` of an integer and an even integer, with sums in each place and
the product `(k, x)(l, y) = (kl, ky + lx + xy)`, form the ring `Plus evenInts`. There
`(1, 2)(3, 4) = (3, 18)` and `(-1, 2)(-1, 2) = (1, 0)`, the pair `(1, 0)` is the one, and so
`(-1, 2)` is its own inverse. The even integers have no one, and `(k, x) ↦ k + x` respects sums and
products. -/
theorem adjoined :
    (⟨1, ev 1⟩ * ⟨3, ev 2⟩ : Plus evenInts) = ⟨3, ev 9⟩ ∧
    (⟨-1, ev 1⟩ * ⟨-1, ev 1⟩ : Plus evenInts) = ⟨1, 0⟩ ∧
    ((ev 1 : ℤ) = 2 ∧ (ev 2 : ℤ) = 4 ∧ (ev 9 : ℤ) = 18 ∧ ((0 : evenInts) : ℤ) = 0) ∧
    (∀ (k l : ℤ) (x y : evenInts), (⟨k, x⟩ * ⟨l, y⟩ : Plus evenInts).int = k * l ∧
      ((⟨k, x⟩ * ⟨l, y⟩ : Plus evenInts).elt : ℤ) = k * y + l * x + x * y) ∧
    (∀ p : Plus evenInts, ⟨1, 0⟩ * p = p ∧ p * ⟨1, 0⟩ = p) ∧
    (¬ ∃ e, IsOneOf {x : ℤ | Even x} e) ∧
    (∀ (k l : ℤ) (x y : evenInts),
      ((⟨k, x⟩ * ⟨l, y⟩ : Plus evenInts).int + ((⟨k, x⟩ * ⟨l, y⟩ : Plus evenInts).elt : ℤ) =
        (k + x) * (l + y)) ∧
      ((⟨k, x⟩ + ⟨l, y⟩ : Plus evenInts).int + ((⟨k, x⟩ + ⟨l, y⟩ : Plus evenInts).elt : ℤ) =
        (k + x) + (l + y))) := by
  have key : ∀ (k l : ℤ) (x y : evenInts),
      ((⟨k, x⟩ * ⟨l, y⟩ : Plus evenInts).elt : ℤ) = k * y + l * x + x * y := by
    intro k l x y
    rw [Plus.mul_def]
    simp
  refine ⟨Plus.ext rfl (Subtype.ext ?_), Plus.ext rfl (Subtype.ext ?_), by decide,
    fun k l x y => ⟨rfl, key k l x y⟩, fun p => ⟨one_mul p, mul_one p⟩, ?_, fun k l x y => ⟨?_, ?_⟩⟩
  · rw [key]
    norm_num [ev]
  · rw [key]
    norm_num [ev]
  · rintro ⟨e, he, h⟩
    have h1 : e * 2 = 2 := (h 2 even_two).1
    have h2 : e = 1 := by omega
    rw [h2] at he
    exact absurd he (by decide)
  · rw [key]
    change k * l + _ = _
    ring
  · rw [Plus.add_def]
    push_cast
    ring

end Arche.Drills.Items.SixIsOne
