import Arche.Lessons.Next.N1Cancel.Functions
import Arche.Lessons.Next.N1Cancel.SquareRoots
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.MoreThanTwo

/-!
Certificates for the drills of
`library/drills/dev.ring.cancel.square-roots.more-than-two.yaml`.

The clock with `n` hours is `ZMod n`, and the pairs of integers are `ℤ × ℤ`.
-/

open Arche.Lessons.Next.N1Cancel

/-! ### What does the zero say? -/

/-- The quaternion `i`. -/
def qi : Quaternion ℝ := ⟨0, 1, 0, 0⟩

/-- The quaternion `j`. -/
def qj : Quaternion ℝ := ⟨0, 0, 1, 0⟩

/-- `equal-squares`: the first line follows in every ring. The second does not: in every ring
`(x - y)(x + y) = x² + xy - yx - y²`, which is `x² - y²` exactly if `xy = yx`, as for `y = 1`, and
for the quaternions `i` and `j` the first line is true and the second is false. In a ring in which
products of elements other than `0` are not `0` the third line follows from the second, and the
fourth from the third. The real quaternions are such a ring, `i² = j² = -1`, and `i` is neither `j`
nor `-j`, so the claim is false. -/
theorem equal_squares :
    (∀ (R : Type*) [Ring R] (x y : R),
      (x ^ 2 = y ^ 2 → x ^ 2 - y ^ 2 = 0) ∧
      (x - y) * (x + y) = x ^ 2 + x * y - y * x - y ^ 2 ∧
      ((x - y) * (x + y) = x ^ 2 - y ^ 2 ↔ x * y = y * x) ∧
      (x - 1) * (x + 1) = x ^ 2 - 1 ^ 2 ∧
      ((∀ a b : R, a ≠ 0 → b ≠ 0 → a * b ≠ 0) →
        (x - y) * (x + y) = 0 → x - y = 0 ∨ x + y = 0) ∧
      (x - y = 0 ∨ x + y = 0 → x = y ∨ x = -y)) ∧
    ((∀ a b : Quaternion ℝ, a ≠ 0 → b ≠ 0 → a * b ≠ 0) ∧
      qi ^ 2 = -1 ∧ qj ^ 2 = -1 ∧ qi ^ 2 - qj ^ 2 = 0 ∧ (qi - qj) * (qi + qj) ≠ 0 ∧
      qi ≠ qj ∧ qi ≠ -qj) ∧
    ¬ ∀ (R : Type) [Ring R], (∀ a b : R, a ≠ 0 → b ≠ 0 → a * b ≠ 0) →
      ∀ x y : R, x ^ 2 = y ^ 2 → x = y ∨ x = -y := by
  have hdom : ∀ a b : Quaternion ℝ, a ≠ 0 → b ≠ 0 → a * b ≠ 0 := fun _ _ => mul_ne_zero
  have hi : qi ^ 2 = -1 := by
    rw [pow_two]; ext <;> simp [qi]
  have hj : qj ^ 2 = -1 := by
    rw [pow_two]; ext <;> simp [qj]
  have h1 : qi ≠ qj := fun h => by simpa [qi, qj] using congrArg QuaternionAlgebra.imI h
  have h2 : qi ≠ -qj := fun h => by simpa [qi, qj] using congrArg QuaternionAlgebra.imI h
  refine ⟨fun R _ x y => ?_, ⟨hdom, hi, hj, by rw [hi, hj, sub_self], ?_, h1, h2⟩, fun H => ?_⟩
  · have hm : (x - y) * (x + y) = x ^ 2 + x * y - y * x - y ^ 2 := by noncomm_ring
    refine ⟨fun h => sub_eq_zero.mpr h, hm, ?_, ?_, fun hR h => ?_, ?_⟩
    · rw [hm, ← sub_eq_zero, ← sub_eq_zero (a := x * y)]
      exact iff_of_eq (congrArg (· = 0) (by abel))
    · rw [SquareRoots.factor, one_pow]
    · by_contra hno
      push Not at hno
      exact hR _ _ hno.1 hno.2 h
    · exact Or.imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  · exact mul_ne_zero (sub_ne_zero.mpr h1) fun h => h2 (eq_neg_of_add_eq_zero_left h)
  · exact (H _ hdom qi qj (hi.trans hj.symm)).elim h1 h2

/-- `only-zero-and-one`: among the integers and on the clocks with `7` and `9` hours `x² = x` holds
only for `0` and `1`. With `6` hours `3` is another solution, and among the pairs of integers
`(1, 0)` is one. The equation says `x(x - 1) = 0`, and in every integral domain it has only the
solutions `0` and `1`; the integers and the clock with `7` hours are integral domains. The clock with
`9` hours is not, since `3 · 3 = 0`. No integer `x` has `x` and `x - 1` both divisible by `3`, and if
`9` divides `x(x - 1)`, it divides one of the factors. -/
theorem only_zero_and_one :
    (∀ x : ℤ, x ^ 2 = x ↔ x = 0 ∨ x = 1) ∧
    (∀ x : ZMod 7, x ^ 2 = x ↔ x = 0 ∨ x = 1) ∧
    ((3 ^ 2 : ZMod 6) = 3 ∧ (3 : ZMod 6) ≠ 0 ∧ (3 : ZMod 6) ≠ 1) ∧
    (∀ x : ZMod 9, x ^ 2 = x ↔ x = 0 ∨ x = 1) ∧
    (((1, 0) : ℤ × ℤ) ^ 2 = (1, 0) ∧ ((1, 0) : ℤ × ℤ) ≠ 0 ∧ ((1, 0) : ℤ × ℤ) ≠ 1) ∧
    (∀ (R : Type*) [CommRing R] (x : R), (x ^ 2 = x ↔ x * (x - 1) = 0) ∧
      (IsDomain R → (x ^ 2 = x ↔ x = 0 ∨ x = 1))) ∧
    (IsDomain ℤ ∧ IsDomain (ZMod 7)) ∧
    ((3 * 3 : ZMod 9) = 0 ∧ (3 : ZMod 9) ≠ 0) ∧
    (∀ x : ℤ, ¬ (3 ∣ x ∧ 3 ∣ x - 1) ∧ (9 ∣ x * (x - 1) → 9 ∣ x ∨ 9 ∣ x - 1)) := by
  have h7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have key : ∀ (R : Type _) [CommRing R] (x : R), (x ^ 2 = x ↔ x * (x - 1) = 0) ∧
      (IsDomain R → (x ^ 2 = x ↔ x = 0 ∨ x = 1)) := by
    intro R _ x
    have h : x ^ 2 = x ↔ x * (x - 1) = 0 := by
      rw [← sub_eq_zero, show x ^ 2 - x = x * (x - 1) by ring]
    exact ⟨h, fun _ => by rw [h, mul_eq_zero, sub_eq_zero]⟩
  refine ⟨fun x => ?_, by decide, by decide, by decide, by decide, key,
    ⟨inferInstance, inferInstance⟩, by decide, fun x => ⟨by omega, fun h => ?_⟩⟩
  · rw [show x ^ 2 = x ↔ x * (x - 1) = 0 by
      rw [← sub_eq_zero, show x ^ 2 - x = x * (x - 1) by ring], mul_eq_zero, sub_eq_zero]
  · have hp : Prime (3 : ℤ) := Int.prime_three
    by_cases h3 : (3 : ℤ) ∣ x
    · have hc : IsCoprime (3 : ℤ) (x - 1) :=
        (hp.coprime_iff_not_dvd).mpr (by omega)
      exact Or.inl ((hc.pow_left (m := 2)).dvd_of_dvd_mul_right (by simpa using h))
    · have hc : IsCoprime (3 : ℤ) x := (hp.coprime_iff_not_dvd).mpr h3
      exact Or.inr ((hc.pow_left (m := 2)).dvd_of_dvd_mul_left (by simpa using h))

/-- `split-a-number`: the greatest common divisors are `37` and `31`, and `31 · 37 = 1147`. The
calculations of the question and of the explanation are included. -/
theorem split_a_number :
    Nat.gcd 370 1147 = 37 ∧ Nat.gcd 372 1147 = 31 ∧ 31 * 37 = 1147 ∧
    (371 ^ 2 = 137641 ∧ 120 * 1147 = 137640 ∧ 371 ^ 2 % 1147 = 1) ∧
    (1147 ∣ 370 * 372 ∧ ¬ 1147 ∣ 370 ∧ ¬ 1147 ∣ 372) ∧
    (1147 - 3 * 370 = 37 ∧ 370 = 10 * 37 ∧ 1147 - 3 * 372 = 31 ∧ 372 = 12 * 31) := by
  norm_num

/-! ### Cancel or divide? -/

/-- An element of a commutative ring can be cancelled if it kills nothing but `0`. -/
def CanCancel {R : Type*} [CommRing R] (a : R) : Prop := ∀ x : R, a * x = 0 → x = 0

/-- In a ring without zero divisors every element other than `0` can be cancelled. -/
theorem canCancel_of_ne_zero {R : Type*} [CommRing R] [NoZeroDivisors R] {a : R} (h : a ≠ 0) :
    CanCancel a := fun _ hx => (mul_eq_zero.mp hx).resolve_left h

open Polynomial in
/-- `cancelled-not-inverted`: `5` among the integers, `(2, 3)` among the pairs of integers and
`X + 1` among the real polynomials can be cancelled and have no inverse. `5` with `12` hours and `4`
with `9` hours have the inverses `5` and `7`; `6` with `9` hours kills `3`, and `(0, 1)` kills
`(1, 0)`, so these two cannot be cancelled. To kill nothing but `0` is the same as to have
`x = y` whenever `ax = ay`. The product of `X + 1` with a polynomial other than `0` has at least the
degree `1`. The last part gives the reason for the pairs: an inverse `(p, q)` of `(2, 3)` would have
`2p = 1` and `3q = 1`. -/
theorem cancelled_not_inverted :
    (CanCancel (5 : ℤ) ∧ ¬ IsUnit (5 : ℤ)) ∧
    ((5 * 5 : ZMod 12) = 1 ∧ IsUnit (5 : ZMod 12)) ∧
    ((4 * 7 : ZMod 9) = 1 ∧ IsUnit (4 : ZMod 9)) ∧
    ((6 * 3 : ZMod 9) = 0 ∧ ¬ CanCancel (6 : ZMod 9)) ∧
    (CanCancel ((2, 3) : ℤ × ℤ) ∧ ¬ IsUnit ((2, 3) : ℤ × ℤ)) ∧
    (((0, 1) : ℤ × ℤ) * (1, 0) = 0 ∧ ¬ CanCancel ((0, 1) : ℤ × ℤ)) ∧
    (CanCancel (X + 1 : ℝ[X]) ∧ ¬ IsUnit (X + 1 : ℝ[X])) ∧
    (∀ (R : Type*) [CommRing R] (a : R), CanCancel a ↔ ∀ x y : R, a * x = a * y → x = y) ∧
    (∀ p : ℝ[X], p ≠ 0 → 1 ≤ ((X + 1) * p).natDegree) ∧
    (∀ p q : ℤ, ((2, 3) : ℤ × ℤ) * (p, q) = 1 ↔ 2 * p = 1 ∧ 3 * q = 1) := by
  have hX : (X + 1 : ℝ[X]) = X + C 1 := by rw [C_1]
  have hX0 : (X + 1 : ℝ[X]) ≠ 0 := hX ▸ X_add_C_ne_zero 1
  have hdeg : ∀ p : ℝ[X], p ≠ 0 → 1 ≤ ((X + 1) * p).natDegree := fun p hp => by
    rw [natDegree_mul hX0 hp, hX, natDegree_X_add_C]
    omega
  refine ⟨⟨canCancel_of_ne_zero (by norm_num), ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩,
    ⟨by decide, fun h => absurd (h 3 (by decide)) (by decide)⟩, ⟨?_, ?_⟩,
    ⟨by decide, fun h => absurd (h (1, 0) (by decide)) (by decide)⟩,
    ⟨canCancel_of_ne_zero hX0, ?_⟩, fun R _ a => ⟨fun h x y hxy => ?_, fun h x hx => ?_⟩, hdeg,
    fun p q => by simp [Prod.ext_iff]⟩
  · rw [Int.isUnit_iff]; omega
  · exact IsUnit.of_mul_eq_one 5 (by decide)
  · exact IsUnit.of_mul_eq_one 7 (by decide)
  · rintro ⟨x, y⟩ h
    simp only [Prod.mk_mul_mk, Prod.mk_eq_zero] at h ⊢
    omega
  · rw [Prod.isUnit_iff, Int.isUnit_iff]
    intro h
    have := h.1
    revert this
    norm_num
  · intro hu
    obtain ⟨p, hp⟩ := hu.exists_right_inv
    have h0 : p ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hp
      exact zero_ne_one hp
    have := hdeg p h0
    rw [hp, natDegree_one] at this
    omega
  · exact sub_eq_zero.mp (h _ (by rw [mul_sub, hxy, sub_self]))
  · exact h x 0 (by rw [hx, mul_zero])

/-- `how-many-solutions`: on the clock with `12` hours the equations have `1`, `3` and `4`
solutions. The solutions are written out, and also the hours that the factors `5`, `3` and `8` kill;
`5` is its own inverse. In every ring `ax = ab` says `a(x - b) = 0`. -/
theorem how_many_solutions :
    (Finset.univ.filter fun x : ZMod 12 => 5 * x = 5 * 7).card = 1 ∧
    (Finset.univ.filter fun x : ZMod 12 => 3 * x = 3 * 7).card = 3 ∧
    (Finset.univ.filter fun x : ZMod 12 => 8 * x = 8 * 7).card = 4 ∧
    (∀ x : ZMod 12, (5 * x = 5 * 7 ↔ x = 7) ∧
      (3 * x = 3 * 7 ↔ x = 7 ∨ x = 11 ∨ x = 3) ∧
      (8 * x = 8 * 7 ↔ x = 7 ∨ x = 10 ∨ x = 1 ∨ x = 4)) ∧
    ((5 * 5 : ZMod 12) = 1 ∧ ∀ y : ZMod 12, (5 * y = 0 ↔ y = 0) ∧
      (3 * y = 0 ↔ y = 0 ∨ y = 4 ∨ y = 8) ∧ (8 * y = 0 ↔ y = 0 ∨ y = 3 ∨ y = 6 ∨ y = 9)) ∧
    (∀ (R : Type*) [Ring R] (a b x : R), a * x = a * b ↔ a * (x - b) = 0) :=
  ⟨by decide, by decide, by decide, by decide, by decide,
    fun R _ a b x => by rw [mul_sub, sub_eq_zero]⟩

/-- `sums-and-products`: the first, second and fourth statement hold for all `a`, `b` in every
commutative ring; if `abc = 1`, the inverse of `a` is `bc`. The third and the fifth fail among the
integers: `1` and `-1` can be cancelled and `1 + (-1) = 0` cannot, and `3 + (-2) = 1` is a unit though
neither `3` nor `-2` is. -/
theorem sums_and_products :
    (∀ (R : Type*) [CommRing R] (a b : R),
      (CanCancel a → CanCancel b → CanCancel (a * b)) ∧
      (CanCancel (a * b) → CanCancel a) ∧
      (IsUnit (a * b) → IsUnit a) ∧
      ∀ c : R, a * b * c = 1 → a * (b * c) = 1) ∧
    (CanCancel (1 : ℤ) ∧ CanCancel (-1 : ℤ) ∧ ¬ CanCancel (1 + -1 : ℤ)) ∧
    (IsUnit (3 + -2 : ℤ) ∧ ¬ IsUnit (3 : ℤ) ∧ ¬ IsUnit (-2 : ℤ)) := by
  refine ⟨fun R _ a b => ⟨fun ha hb x h => hb x (ha _ (by rwa [← mul_assoc])),
    fun h x hx => h x (by rw [mul_right_comm, hx, zero_mul]), isUnit_of_mul_isUnit_left,
    fun c h => by rwa [← mul_assoc]⟩,
    ⟨canCancel_of_ne_zero (by norm_num), canCancel_of_ne_zero (by norm_num),
      fun h => absurd (h 1 (by norm_num)) (by norm_num)⟩, ?_, ?_, ?_⟩
  · norm_num
  · rw [Int.isUnit_iff]; omega
  · rw [Int.isUnit_iff]; omega

/-! ### Is there room? -/

/-- The interval from `0` to `1`. -/
abbrev I : Set ℝ := Set.Icc 0 1

/-- Zero divisors as the drill defines them: `f ≠ 0`, and `fg = 0` for some continuous `g ≠ 0`. -/
def IsZeroDiv (f : C(I, ℝ)) : Prop := f ≠ 0 ∧ ∃ g : C(I, ℝ), g ≠ 0 ∧ f * g = 0

/-- A continuous function other than `0` is a zero divisor exactly if it is zero on an interval. -/
theorem isZeroDiv_iff (f : C(I, ℝ)) (h0 : f ≠ 0) :
    IsZeroDiv f ↔ ∃ c ∈ I, ∃ d ∈ I, c < d ∧ ∀ x : I, c < x → (x : ℝ) < d → f x = 0 :=
  (Functions.zeroDivisor_iff f).symm.trans (Functions.zeroDivisor_interval zero_lt_one f h0)

/-- A function whose zeros lie in a countable set is not a zero divisor. -/
theorem not_isZeroDiv (f : C(I, ℝ)) (S : Set ℝ) (hS : S.Countable)
    (h : ∀ x : I, f x = 0 → (x : ℝ) ∈ S) : ¬ IsZeroDiv f := by
  intro hf
  obtain ⟨c, hc, d, hd, hcd, hz⟩ := (isZeroDiv_iff f hf.1).mp hf
  have hsub : Set.Ioo c d ⊆ S := fun y hy =>
    h ⟨y, hc.1.trans hy.1.le, hy.2.le.trans hd.2⟩ (hz _ hy.1 hy.2)
  exact absurd (Cardinal.Real.Ioo_countable_iff.mp (hS.mono hsub)) (not_le.mpr hcd)

/-- The function `x sin(π/x)`, with the value `0` at `x = 0`, is continuous. -/
theorem continuous_wave :
    Continuous fun x : ℝ => if x = 0 then 0 else x * Real.sin (Real.pi / x) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p = 0
  · subst hp
    rw [ContinuousAt, ite_eq_left rfl]
    refine squeeze_zero_norm (a := fun x : ℝ => |x|) (fun x => ?_) ?_
    · by_cases hx : x = 0
      · simp [hx]
      · rw [ite_eq_right hx, Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    · simpa using (continuous_abs (G := ℝ)).tendsto 0
  · have h : ContinuousAt (fun x : ℝ => x * Real.sin (Real.pi / x)) p :=
      continuousAt_id.mul (Real.continuous_sin.continuousAt.comp
        (continuousAt_const.div continuousAt_id hp))
    refine h.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hp] with x hx
    exact (ite_eq_right hx).symm

/-- The function `x(1 - x)`. -/
def hill : C(I, ℝ) := ⟨fun x => (x : ℝ) * (1 - x), by fun_prop⟩

/-- The larger one of `x - 1/2` and `0`. -/
noncomputable def ramp : C(I, ℝ) := ⟨fun x => max ((x : ℝ) - 1 / 2) 0, by fun_prop⟩

/-- The function `1 + x`. -/
def onePlus : C(I, ℝ) := ⟨fun x => 1 + (x : ℝ), by fun_prop⟩

/-- The function `x sin(π/x)`, with the value `0` at `x = 0`. -/
noncomputable def wave : C(I, ℝ) :=
  ⟨fun x => if (x : ℝ) = 0 then 0 else (x : ℝ) * Real.sin (Real.pi / x),
    continuous_wave.comp continuous_subtypeVal⟩

/-- The function `|x - 1/3| + |x - 2/3| - 1/3`. -/
noncomputable def valley : C(I, ℝ) :=
  ⟨fun x => |(x : ℝ) - 1 / 3| + |(x : ℝ) - 2 / 3| - 1 / 3, by fun_prop⟩

/-- The zeros of `x sin(π/x)` between `0` and `1` are `0` and the numbers `1/n`. -/
theorem wave_zero (x : I) : wave x = 0 ↔ (x : ℝ) = 0 ∨ ∃ n : ℕ, 1 ≤ n ∧ (x : ℝ) = 1 / n := by
  change (if (x : ℝ) = 0 then 0 else (x : ℝ) * Real.sin (Real.pi / x)) = 0 ↔ _
  by_cases hx : (x : ℝ) = 0
  · simp [hx]
  have hpos : 0 < (x : ℝ) := lt_of_le_of_ne x.2.1 (Ne.symm hx)
  rw [ite_eq_right hx, mul_eq_zero, Real.sin_eq_zero_iff]
  simp only [hx, false_or]
  constructor
  · rintro ⟨n, hn⟩
    rw [eq_div_iff hx] at hn
    have h1 : (n : ℝ) * x = 1 :=
      mul_right_cancel₀ Real.pi_ne_zero (by rw [one_mul]; linear_combination hn)
    have hn0 : 0 < n := by
      have : (0 : ℝ) < n := pos_of_mul_pos_left (h1 ▸ one_pos) hpos.le
      exact_mod_cast this
    lift n to ℕ using hn0.le
    refine ⟨n, by omega, ?_⟩
    rw [Int.cast_natCast] at h1
    exact eq_one_div_of_mul_eq_one_right h1
  · rintro ⟨n, -, hn⟩
    exact ⟨n, by rw [hn]; simp [mul_comm]⟩

/-- `zero-divisors-among-functions`: the second and the fifth function are zero divisors; the first,
the third and the fourth are not `0` and not zero divisors. In the ring of the drill a function other
than `0` is a zero divisor exactly if it is zero on an interval of positive length. The zeros of all
five functions are determined: `0` and `1` for the first, the numbers from `0` to `1/2` for the
second, none for the third, which is a unit, `0` and the numbers `1/n` with `n ≥ 1` for the fourth,
and the numbers from `1/3` to `2/3` for the fifth. -/
theorem zero_divisors_among_functions :
    (hill ≠ 0 ∧ ¬ IsZeroDiv hill) ∧ IsZeroDiv ramp ∧ (onePlus ≠ 0 ∧ ¬ IsZeroDiv onePlus) ∧
    (wave ≠ 0 ∧ ¬ IsZeroDiv wave) ∧ IsZeroDiv valley ∧
    (∀ f : C(I, ℝ), f ≠ 0 → (IsZeroDiv f ↔
      ∃ c ∈ I, ∃ d ∈ I, c < d ∧ ∀ x : I, c < x → (x : ℝ) < d → f x = 0)) ∧
    (∀ x : I, (hill x = 0 ↔ (x : ℝ) = 0 ∨ (x : ℝ) = 1) ∧ (ramp x = 0 ↔ (x : ℝ) ≤ 1 / 2) ∧
      onePlus x ≠ 0 ∧ (wave x = 0 ↔ (x : ℝ) = 0 ∨ ∃ n : ℕ, 1 ≤ n ∧ (x : ℝ) = 1 / n) ∧
      (valley x = 0 ↔ 1 / 3 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 2 / 3)) ∧
    IsUnit onePlus := by
  have z1 : ∀ x : I, hill x = 0 ↔ (x : ℝ) = 0 ∨ (x : ℝ) = 1 := fun x => by
    change (x : ℝ) * (1 - x) = 0 ↔ _
    rw [mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ))]
  have z2 : ∀ x : I, ramp x = 0 ↔ (x : ℝ) ≤ 1 / 2 := fun x => by
    change max ((x : ℝ) - 1 / 2) 0 = 0 ↔ _
    rw [max_eq_right_iff, sub_nonpos]
  have z3 : ∀ x : I, onePlus x ≠ 0 := fun x => by
    change 1 + (x : ℝ) ≠ 0
    linarith [x.2.1]
  have z5 : ∀ x : I, valley x = 0 ↔ 1 / 3 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 2 / 3 := fun x => by
    change |(x : ℝ) - 1 / 3| + |(x : ℝ) - 2 / 3| - 1 / 3 = 0 ↔ _
    constructor
    · intro h
      constructor <;> cases abs_cases ((x : ℝ) - 1 / 3) <;>
        cases abs_cases ((x : ℝ) - 2 / 3) <;> linarith
    · rintro ⟨h1, h2⟩
      rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
      ring
  -- a function with a value other than `0` is not `0`
  have ne : ∀ (f : C(I, ℝ)) (x : I), f x ≠ 0 → f ≠ 0 := fun f x hx h => hx (by rw [h]; rfl)
  have n2 : ramp ≠ 0 := ne _ ⟨1, by norm_num⟩ (by rw [Ne, z2]; norm_num)
  have n5 : valley ≠ 0 := ne _ ⟨1, by norm_num⟩ (by rw [Ne, z5]; norm_num)
  refine ⟨⟨ne _ ⟨1 / 2, by norm_num⟩ (by rw [Ne, z1]; norm_num),
      not_isZeroDiv _ {0, 1} (Set.toFinite _).countable fun x hx => (z1 x).mp hx⟩,
    (isZeroDiv_iff _ n2).mpr ⟨0, by norm_num, 1 / 2, by norm_num, by norm_num,
      fun x _ hx => (z2 x).mpr hx.le⟩,
    ⟨ne _ ⟨1, by norm_num⟩ (z3 _), not_isZeroDiv _ ∅ Set.countable_empty
      fun x hx => (z3 x hx).elim⟩,
    ⟨ne _ ⟨2 / 3, by norm_num⟩ ?_, not_isZeroDiv _ ({0} ∪ Set.range fun n : ℕ => 1 / (n : ℝ))
      ((Set.countable_singleton 0).union (Set.countable_range _)) fun x hx => ?_⟩,
    (isZeroDiv_iff _ n5).mpr ⟨1 / 3, by norm_num, 2 / 3, by norm_num, by norm_num,
      fun x h1 h2 => (z5 x).mpr ⟨h1.le, h2.le⟩⟩,
    isZeroDiv_iff, fun x => ⟨z1 x, z2 x, z3 x, wave_zero x, z5 x⟩, (Functions.unit_iff _).mpr z3⟩
  · rw [Ne, wave_zero]
    rintro (h | ⟨n, hn, h⟩)
    · norm_num at h
    · change (2 / 3 : ℝ) = 1 / n at h
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [div_eq_div_iff (by norm_num) hn'.ne'] at h
      have h2 : 2 * n = 1 * 3 := by exact_mod_cast h
      omega
  · rcases (wave_zero x).mp hx with h | ⟨n, -, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨n, h.symm⟩

/-! ### Choose the signs -/

/-- `pairs-of-signs`: `x² = 1` has `4`, `8` and `2` solutions on the clocks with `35`, `105` and `25`
hours. An hour is known by its remainders on division by `5` and `7`, or by `3`, `5` and `7`, and all
combinations occur; its square is `1` exactly if each remainder has the square `1`. Modulo a prime
other than `2` the solutions are `1` and `-1`, and these are different. If `25` divides
`(x - 1)(x + 1)`, it divides one factor, and never are both factors divisible by `5`. -/
theorem pairs_of_signs :
    (Finset.univ.filter fun x : ZMod 35 => x ^ 2 = 1).card = 4 ∧
    (Finset.univ.filter fun x : ZMod 105 => x ^ 2 = 1).card = 8 ∧
    (Finset.univ.filter fun x : ZMod 25 => x ^ 2 = 1).card = 2 ∧
    (Function.Bijective fun x : ZMod 35 => ((x.cast : ZMod 5), (x.cast : ZMod 7))) ∧
    (∀ x : ZMod 35, x ^ 2 = 1 ↔ (x.cast : ZMod 5) ^ 2 = 1 ∧ (x.cast : ZMod 7) ^ 2 = 1) ∧
    (Function.Bijective fun x : ZMod 105 =>
      ((x.cast : ZMod 3), (x.cast : ZMod 5), (x.cast : ZMod 7))) ∧
    (∀ x : ZMod 105, x ^ 2 = 1 ↔
      (x.cast : ZMod 3) ^ 2 = 1 ∧ (x.cast : ZMod 5) ^ 2 = 1 ∧ (x.cast : ZMod 7) ^ 2 = 1) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 →
      (∀ x : ZMod p, x ^ 2 = 1 ↔ x = 1 ∨ x = -1) ∧ (1 : ZMod p) ≠ -1) ∧
    (∀ x : ℤ, ¬ (5 ∣ x - 1 ∧ 5 ∣ x + 1) ∧ (25 ∣ (x - 1) * (x + 1) → 25 ∣ x - 1 ∨ 25 ∣ x + 1)) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel, ?_,
    by decide +kernel, fun p hp h2 => ?_, fun x => ⟨by omega, fun h => ?_⟩⟩
  · exact (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨by decide +kernel, by simp [ZMod.card]⟩
  · exact (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨by decide +kernel, by simp [ZMod.card]⟩
  · have : Fact p.Prime := ⟨hp⟩
    have : Fact (2 < p) := ⟨lt_of_le_of_ne hp.two_le (Ne.symm h2)⟩
    exact ⟨SquareRoots.domain_iff, (ZMod.neg_one_ne_one).symm⟩
  · have hp : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
    by_cases h5 : (5 : ℤ) ∣ x - 1
    · have hc : IsCoprime (5 : ℤ) (x + 1) := (hp.coprime_iff_not_dvd).mpr (by omega)
      exact Or.inl ((hc.pow_left (m := 2)).dvd_of_dvd_mul_right (by simpa using h))
    · have hc : IsCoprime (5 : ℤ) (x - 1) := (hp.coprime_iff_not_dvd).mpr h5
      exact Or.inr ((hc.pow_left (m := 2)).dvd_of_dvd_mul_left (by simpa using h))

/-- Among all functions from a finite set `X` to a ring `R` the solutions of `f² = 1` are counted by
choosing at each point one of the solutions in `R`. -/
theorem ncard_functions (X R : Type*) [Finite X] [Ring R] :
    {f : X → R | f ^ 2 = 1}.ncard = {r : R | r ^ 2 = 1}.ncard ^ Nat.card X := by
  have e : {f : X → R // f ^ 2 = 1} ≃ (X → {r : R // r ^ 2 = 1}) :=
    (Equiv.subtypeEquivRight fun f => by simp [funext_iff]).trans
      (Equiv.subtypePiEquivPi (p := fun _ (r : R) => r ^ 2 = 1))
  exact (Nat.card_congr e).trans Nat.card_fun

/-- The set that consists of the numbers from `0` to `1` and from `2` to `3`. -/
abbrev TwoPieces : Set ℝ := Set.Icc 0 1 ∪ Set.Icc 2 3

/-- `roots-among-functions`: the numbers are `32`, `1024` and `4`. `X` is any set with five points.
A real number has the square `1` exactly if it is `1` or `-1`, and modulo `8` exactly `1`, `3`, `5`
and `7` have the square `1`. On a finite set the number of solutions is the number of choices at one
point to the power of the number of points. -/
theorem roots_among_functions :
    (∀ X : Type*, Nat.card X = 5 → {f : X → ℝ | f ^ 2 = 1}.ncard = 32 ∧
      {f : X → ZMod 8 | f ^ 2 = 1}.ncard = 1024) ∧
    {f : C(TwoPieces, ℝ) | f ^ 2 = 1}.ncard = 4 ∧
    (∀ r : ℝ, r ^ 2 = 1 ↔ r = 1 ∨ r = -1) ∧
    (∀ r : ZMod 8, r ^ 2 = 1 ↔ r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7) ∧
    (∀ (X R : Type*) [Finite X] [Ring R],
      {f : X → R | f ^ 2 = 1}.ncard = {r : R | r ^ 2 = 1}.ncard ^ Nat.card X) := by
  have hR : {r : ℝ | r ^ 2 = 1} = {1, -1} := Set.ext SquareRoots.domain_iff
  have h8 : {r : ZMod 8 | r ^ 2 = 1}.ncard = 4 := by
    rw [Set.ncard_eq_toFinset_card']
    decide
  refine ⟨fun X hX => ?_, ?_, SquareRoots.domain_iff, by decide,
    fun X R _ _ => ncard_functions X R⟩
  · have : Finite X := Nat.finite_of_card_ne_zero (by omega)
    rw [ncard_functions, ncard_functions, hX, h8, hR, Set.ncard_pair (by norm_num)]
    norm_num
  · rw [Functions.ncard_solutions]
    -- the two pieces, as subsets of the space
    have hP : ∀ x : TwoPieces, (x : ℝ) ≤ 1 ∨ 2 ≤ (x : ℝ) := fun x =>
      x.2.imp (fun h => h.2) fun h => h.1
    have hconn : ∀ (a b : ℝ), a ≤ b → Set.Icc a b ⊆ TwoPieces →
        IsConnected ((↑) ⁻¹' Set.Icc a b : Set TwoPieces) := by
      intro a b hab hs
      refine ⟨⟨⟨a, hs (Set.left_mem_Icc.mpr hab)⟩, Set.left_mem_Icc.mpr hab⟩, ?_⟩
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        Set.inter_eq_right.mpr hs]
      exact isPreconnected_Icc
    have key := Functions.ncard_pieces (X := TwoPieces)
      ![(↑) ⁻¹' Set.Icc (0 : ℝ) 1, (↑) ⁻¹' Set.Icc (2 : ℝ) 3] ?_ ?_ ?_ ?_
    · rw [key]; norm_num
    · rw [Fin.forall_fin_two]
      constructor
      · convert (isOpen_Iio (a := (3 / 2 : ℝ))).preimage continuous_subtypeVal using 1
        ext x
        have h1 := hP x
        have h2 : 0 ≤ (x : ℝ) := x.2.elim (fun h => h.1) fun h => by linarith [h.1]
        change 0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 1 ↔ (x : ℝ) < 3 / 2
        exact ⟨fun h => by linarith [h.2], fun h => ⟨h2, h1.resolve_right (by linarith)⟩⟩
      · convert (isOpen_Ioi (a := (3 / 2 : ℝ))).preimage continuous_subtypeVal using 1
        ext x
        have h1 := hP x
        have h2 : (x : ℝ) ≤ 3 := x.2.elim (fun h => by linarith [h.2]) fun h => h.2
        change 2 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 3 ↔ 3 / 2 < (x : ℝ)
        exact ⟨fun h => by linarith [h.1], fun h => ⟨h1.resolve_left (by linarith), h2⟩⟩
    · rw [Fin.forall_fin_two]
      exact ⟨hconn 0 1 (by norm_num) Set.subset_union_left,
        hconn 2 3 (by norm_num) Set.subset_union_right⟩
    · have hd : Disjoint ((↑) ⁻¹' Set.Icc (0 : ℝ) 1 : Set TwoPieces)
          ((↑) ⁻¹' Set.Icc (2 : ℝ) 3) :=
        Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2, h2.1]
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hd
      · exact hd.symm
      · exact absurd rfl hij
    · refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ?_
      rcases x.2 with h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩

/-- `there-and-back`: on the clock with `21` hours `2 · 11 = 1`. The `x = 8` gives `e = 15`, and `13`
is the only `x` with `x² = 1` that belongs to `e = 7`. If `x² = 1`, then `e = 11(1 + x)` satisfies
`e² = e`, and every such `e` comes from exactly one such `x`, namely `x = 2e - 1`. The remainders of
the explanation are included. -/
theorem there_and_back :
    (11 * (1 + 8) : ZMod 21) = 15 ∧
    (∀ x : ZMod 21, x ^ 2 = 1 ∧ 11 * (1 + x) = 7 ↔ x = 13) ∧
    ((2 * 11 : ZMod 21) = 1 ∧ (8 ^ 2 : ZMod 21) = 1 ∧ (7 ^ 2 : ZMod 21) = 7) ∧
    (∀ x : ZMod 21, x ^ 2 = 1 → (11 * (1 + x)) ^ 2 = 11 * (1 + x)) ∧
    (∀ e : ZMod 21, e ^ 2 = e → ∀ x : ZMod 21, x ^ 2 = 1 ∧ 11 * (1 + x) = e ↔ x = 2 * e - 1) ∧
    (11 * 9 = 99 ∧ 99 % 21 = 15 ∧ 15 ^ 2 = 225 ∧ 225 % 21 = 15 ∧ 2 * 7 - 1 = 13 ∧
      13 ^ 2 = 169 ∧ 169 % 21 = 1) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by norm_num⟩

end Arche.Drills.Items.MoreThanTwo
