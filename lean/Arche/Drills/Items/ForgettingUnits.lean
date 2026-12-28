import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Zsqrtd.ToReal
import Mathlib.Tactic
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice

set_option autoImplicit false

namespace Arche.Drills.Items.ForgettingUnits

/-!
Certificates for the drills of
`library/drills/dev.ring.factors.associates.forgetting-units.yaml`.

The numbers `a + b √2` with integers `a`, `b` are Mathlib's ring `ℤ√2`; `⟨a, b⟩` stands for
`a + b √2`, and `sqrtd` for `√2`. The numbers `a + b i` are `ℤ√(-1)`, with `sqrtd` for `i`.
-/

open Zsqrtd

/-! ### Find the unit -/

/-- The integer `a² - 2b²` of a number `a + b √2`. -/
def form (x : ℤ√2) : ℤ := x.re ^ 2 - 2 * x.im ^ 2

/-- It is Mathlib's norm. -/
theorem form_eq (x : ℤ√2) : form x = x.norm := by rw [form, norm_def]; ring

/-- It respects products. -/
theorem form_mul (x y : ℤ√2) : form (x * y) = form x * form y := by
  simp only [form_eq, norm_mul]

/-- The units are the numbers for which it is `1` or `-1`. -/
theorem isUnit_iff (x : ℤ√2) : IsUnit x ↔ form x = 1 ∨ form x = -1 := by
  rw [form_eq, isUnit_iff_norm_isUnit, Int.isUnit_iff]

/-- The ring lies in the real numbers, with `⟨a, b⟩` as `a + b √2`. -/
theorem in_reals : ∃ φ : ℤ√2 →+* ℝ, Function.Injective φ ∧ ∀ x, φ x = x.re + x.im * √2 := by
  refine ⟨Zsqrtd.toReal (by norm_num), Zsqrtd.toReal_injective _ fun n h => ?_,
    fun x => by simp [Zsqrtd.toReal]⟩
  have h1 : -2 < n := by nlinarith
  have h2 : n < 2 := by nlinarith
  interval_cases n <;> omega

/-- `which-are-units`: Mathlib's `ℤ√2` lies in the real numbers, with `⟨a, b⟩` as `a + b √2`.
Among the numbers `a + b √2` with integers `a`, `b` the numbers `1 + √2`,
`7 + 5√2` and `17 - 12√2` are units, and `2 + √2`, `3` and `2 - 2√2` are not. The number `a² - 2b²`
respects products, divides `1` for a unit, and has the six values `-1, 2, -1, 9, 1, -4`. The product
`(a + b√2)(a - b√2)` is `a² - 2b²`, so if this is `1` or `-1`, then `a - b√2` or its negative is an
inverse. -/
theorem which_are_units :
    (∃ φ : ℤ√2 →+* ℝ, Function.Injective φ ∧ ∀ x, φ x = x.re + x.im * √2) ∧
    (IsUnit (1 + sqrtd : ℤ√2) ∧ ¬ IsUnit (2 + sqrtd : ℤ√2) ∧ IsUnit (7 + 5 * sqrtd : ℤ√2) ∧
      ¬ IsUnit (3 : ℤ√2) ∧ IsUnit (17 - 12 * sqrtd : ℤ√2) ∧ ¬ IsUnit (2 - 2 * sqrtd : ℤ√2)) ∧
    (∀ x y : ℤ√2, form (x * y) = form x * form y) ∧ (∀ x : ℤ√2, IsUnit x → form x ∣ 1) ∧
    (form (1 + sqrtd) = -1 ∧ form (2 + sqrtd) = 2 ∧ form (7 + 5 * sqrtd) = -1 ∧ form 3 = 9 ∧
      form (17 - 12 * sqrtd) = 1 ∧ form (2 - 2 * sqrtd) = -4) ∧
    (∀ a b : ℤ, ((a : ℤ√2) + (b : ℤ√2) * sqrtd) * ((a : ℤ√2) - (b : ℤ√2) * sqrtd) =
      ((a ^ 2 - 2 * b ^ 2 : ℤ) : ℤ√2)) ∧
    (∀ a b : ℤ,
      (a ^ 2 - 2 * b ^ 2 = 1 →
        ((a : ℤ√2) + (b : ℤ√2) * sqrtd) * ((a : ℤ√2) - (b : ℤ√2) * sqrtd) = 1) ∧
      (a ^ 2 - 2 * b ^ 2 = -1 →
        ((a : ℤ√2) + (b : ℤ√2) * sqrtd) * -((a : ℤ√2) - (b : ℤ√2) * sqrtd) = 1)) := by
  have key : ∀ a b : ℤ,
      ((a : ℤ√2) + (b : ℤ√2) * sqrtd) * ((a : ℤ√2) - (b : ℤ√2) * sqrtd) =
        ((a ^ 2 - 2 * b ^ 2 : ℤ) : ℤ√2) := fun a b => by
    have h : (sqrtd * sqrtd : ℤ√2) = 2 := by decide
    push_cast
    linear_combination (-(b : ℤ√2) ^ 2) * h
  refine ⟨in_reals, ?_, form_mul, fun x hx => ?_, by decide, key,
    fun a b => ⟨fun h => ?_, fun h => ?_⟩⟩
  · simp only [isUnit_iff]
    decide
  · rw [form_eq]
    exact ((isUnit_iff_norm_isUnit x).1 hx).dvd
  · rw [key, h, Int.cast_one]
  · rw [mul_neg, key, h, Int.cast_neg, Int.cast_one, neg_neg]

/-- `unit-between`: `2 = √2 √2 = (2 + √2)(2 - √2)`. With integers `a, b, c, d` we have
`2 + √2 = √2 (a + b√2)` exactly for `a = 1`, `b = 1`, and `2 - √2 = √2 (c + d√2)` exactly for
`c = -1`, `d = 1`. The two numbers `√2 + 1` and `√2 - 1` have the product `1`, so both are
units. -/
theorem unit_between :
    ((2 : ℤ√2) = sqrtd * sqrtd ∧ (2 : ℤ√2) = (2 + sqrtd) * (2 - sqrtd)) ∧
    (∀ a b : ℤ, (2 + sqrtd : ℤ√2) = sqrtd * ((a : ℤ√2) + (b : ℤ√2) * sqrtd) ↔ a = 1 ∧ b = 1) ∧
    (∀ c d : ℤ, (2 - sqrtd : ℤ√2) = sqrtd * ((c : ℤ√2) + (d : ℤ√2) * sqrtd) ↔ c = -1 ∧ d = 1) ∧
    (sqrtd + 1 : ℤ√2) * (sqrtd - 1) = 1 ∧ IsUnit (sqrtd + 1 : ℤ√2) ∧
    IsUnit (sqrtd - 1 : ℤ√2) := by
  refine ⟨by decide, fun a b => ?_, fun c d => ?_, by decide, ?_, ?_⟩
  · rw [Zsqrtd.ext_iff]
    simp
    omega
  · rw [Zsqrtd.ext_iff]
    simp
    omega
  · rw [isUnit_iff]; decide
  · rw [isUnit_iff]; decide

/-- The numbers `a + b i` with integers `a`, `b`. -/
abbrev G : Type := ℤ√(-1)

/-- The units among the numbers `a + b i` are `1, -1, i, -i`. -/
theorem units_G (x : G) : IsUnit x ↔ x = 1 ∨ x = -1 ∨ x = sqrtd ∨ x = -sqrtd := by
  constructor
  · intro h
    rw [← norm_eq_one_iff' (by norm_num), norm_def] at h
    obtain ⟨a, b⟩ := x
    simp only at h
    have a1 : -2 < a := by nlinarith [mul_self_nonneg b]
    have a2 : a < 2 := by nlinarith [mul_self_nonneg b]
    have b1 : -2 < b := by nlinarith [mul_self_nonneg a]
    have b2 : b < 2 := by nlinarith [mul_self_nonneg a]
    interval_cases a <;> interval_cases b <;> first | omega | decide
  · rintro (rfl | rfl | rfl | rfl) <;> rw [← norm_eq_one_iff' (by norm_num)] <;> decide

/-- A number `a + b i` with `a² + b² = 5` cannot be split. -/
theorem irreducible_five {z : G} (hz : z.norm = 5) : Irreducible z := by
  have hp : Prime (5 : ℤ) := by norm_num
  refine ⟨fun hu => ?_, fun x y h => ?_⟩
  · rw [isUnit_iff_norm_isUnit, hz] at hu
    exact hp.not_isUnit hu
  · rw [isUnit_iff_norm_isUnit, isUnit_iff_norm_isUnit]
    exact hp.irreducible.isUnit_or_isUnit (by rw [← hz, h, norm_mul])

/-- The product `p q` is `5`, and neither of the two factors can be split. An element cannot be
split if it is irreducible: it is no unit, and in every product equal to it one factor is a
unit. -/
def SplitsFive (p q : G) : Prop := p * q = 5 ∧ Irreducible p ∧ Irreducible q

/-- `five-in-disguise`: among the numbers `a + b i` the units are `1, -1, i, -i`, and
`5 = (2 + i)(2 - i)` with two factors that cannot be split. The first, the second and the fourth
product are also of this kind. The third is `5`, but `-1` is a unit and `-5` and `5` can be split.
The last one is `3 + 4i` and not `5`. The factors of the first, second and fourth product are units
times `2 + i` and `2 - i`, as the explanation says. -/
theorem five_in_disguise :
    (sqrtd * sqrtd : G) = -1 ∧
    (∀ x : G, IsUnit x ↔ x = 1 ∨ x = -1 ∨ x = sqrtd ∨ x = -sqrtd) ∧
    SplitsFive (2 + sqrtd) (2 - sqrtd) ∧
    SplitsFive (1 + 2 * sqrtd) (1 - 2 * sqrtd) ∧
    SplitsFive (-2 - sqrtd) (-2 + sqrtd) ∧
    (¬ SplitsFive (-1) (-5) ∧ (-1 * -5 : G) = 5 ∧ IsUnit (-1 : G) ∧ ¬ Irreducible (-5 : G) ∧
      ¬ Irreducible (5 : G)) ∧
    SplitsFive (2 * sqrtd - 1) (-1 - 2 * sqrtd) ∧
    (¬ SplitsFive (2 + sqrtd) (2 + sqrtd) ∧ ((2 + sqrtd) * (2 + sqrtd) : G) = 3 + 4 * sqrtd) ∧
    ((1 + 2 * sqrtd : G) = sqrtd * (2 - sqrtd) ∧ (1 - 2 * sqrtd : G) = -sqrtd * (2 + sqrtd)) ∧
    ((-2 - sqrtd : G) = -(2 + sqrtd) ∧ (-2 + sqrtd : G) = -(2 - sqrtd)) ∧
    ((2 * sqrtd - 1 : G) = sqrtd * (2 + sqrtd) ∧
      (-1 - 2 * sqrtd : G) = -sqrtd * (2 - sqrtd)) := by
  have hu : ¬ IsUnit (2 + sqrtd : G) ∧ ¬ IsUnit (2 - sqrtd : G) ∧ ¬ IsUnit (-2 + sqrtd : G) := by
    simp only [units_G]
    decide
  have h5 : ¬ Irreducible (5 : G) := fun h =>
    (h.isUnit_or_isUnit (show (5 : G) = (2 + sqrtd) * (2 - sqrtd) by decide)).elim hu.1 hu.2.1
  have h5' : ¬ Irreducible (-5 : G) := fun h =>
    (h.isUnit_or_isUnit (show (-5 : G) = (2 + sqrtd) * (-2 + sqrtd) by decide)).elim hu.1 hu.2.2
  have mk : ∀ p q : G, p * q = 5 → p.norm = 5 → q.norm = 5 → SplitsFive p q := fun p q h hp hq =>
    ⟨h, irreducible_five hp, irreducible_five hq⟩
  exact ⟨by decide, units_G, mk _ _ (by decide) (by decide) (by decide),
    mk _ _ (by decide) (by decide) (by decide), mk _ _ (by decide) (by decide) (by decide),
    ⟨fun h => h5' h.2.2, by decide, isUnit_one.neg, h5', h5⟩,
    mk _ _ (by decide) (by decide) (by decide),
    ⟨fun h => absurd h.1 (by decide), by decide⟩, by decide, by decide, by decide⟩

/-! ### Multiples instead of elements -/

/-- The set `(a)` of all multiples of `a`. -/
def multiples {R : Type*} [CommRing R] (a : R) : Set R := {x | ∃ r, x = r * a}

section
variable {R : Type*} [CommRing R]

/-- `x` is a multiple of `a` exactly if `a` divides `x`. -/
theorem mem_multiples {a x : R} : x ∈ multiples a ↔ a ∣ x := by
  simp only [multiples, Set.mem_ofPred_eq, Dvd.dvd, mul_comm a]

/-- `(b)` lies in `(a)` exactly if `a` divides `b`. -/
theorem multiples_subset {a b : R} : multiples b ⊆ multiples a ↔ a ∣ b :=
  ⟨fun h => mem_multiples.1 (h (mem_multiples.2 dvd_rfl)),
    fun h _ hx => mem_multiples.2 (h.trans (mem_multiples.1 hx))⟩

/-- `(a) = (b)` exactly if `a` and `b` divide each other. -/
theorem multiples_eq {a b : R} : multiples a = multiples b ↔ a ∣ b ∧ b ∣ a := by
  rw [Set.Subset.antisymm_iff, multiples_subset, multiples_subset, and_comm]

/-- `(a)` is the whole ring exactly if `a` is a unit. -/
theorem multiples_univ {a : R} : multiples a = Set.univ ↔ IsUnit a := by
  rw [isUnit_iff_dvd_one, ← mem_multiples]
  exact ⟨fun h => h ▸ Set.mem_univ _, fun h => Set.eq_univ_of_forall fun x =>
    mem_multiples.2 ((mem_multiples.1 h).trans (one_dvd x))⟩

end

/-- `inclusions`: among the integers `(12) ⊆ (3)`, `(5) = (-5)`, `(0) ⊆ (7)` and `(35) ⊆ (1)` are
true, and `(3) ⊆ (12)` and `(4) ⊆ (6)` are false. In general `(b)` lies in `(a)` exactly if `a`
divides `b`. -/
theorem inclusions :
    multiples (12 : ℤ) ⊆ multiples 3 ∧ ¬ multiples (3 : ℤ) ⊆ multiples 12 ∧
    multiples (5 : ℤ) = multiples (-5) ∧ multiples (0 : ℤ) ⊆ multiples 7 ∧
    ¬ multiples (4 : ℤ) ⊆ multiples 6 ∧ multiples (35 : ℤ) ⊆ multiples 1 ∧
    (∀ a b : ℤ, multiples b ⊆ multiples a ↔ a ∣ b) := by
  simp only [multiples_subset, multiples_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- `same-multiples`: on the clock with `12` hours `3` and `9`, `4` and `8`, `2` and `10`, `1` and
`7` have the same multiples; `2` and `6`, `4` and `6` do not. The calculations of the explanation
hold, `1` and `7` are units and every hour is a multiple of each, and the multiples of `6` are `0`
and `6`. -/
theorem same_multiples :
    multiples (3 : ZMod 12) = multiples 9 ∧ multiples (4 : ZMod 12) = multiples 8 ∧
    multiples (2 : ZMod 12) = multiples 10 ∧ multiples (2 : ZMod 12) ≠ multiples 6 ∧
    multiples (1 : ZMod 12) = multiples 7 ∧ multiples (4 : ZMod 12) ≠ multiples 6 ∧
    ((9 : ZMod 12) = 3 * 3 ∧ (3 : ZMod 12) = 3 * 9 ∧ (8 : ZMod 12) = 2 * 4 ∧
      (4 : ZMod 12) = 2 * 8 ∧ (10 : ZMod 12) = 5 * 2 ∧ (2 : ZMod 12) = 5 * 10) ∧
    (IsUnit (1 : ZMod 12) ∧ IsUnit (7 : ZMod 12) ∧ multiples (1 : ZMod 12) = Set.univ ∧
      multiples (7 : ZMod 12) = Set.univ) ∧
    multiples (6 : ZMod 12) = {0, 6} := by
  have h7 : IsUnit (7 : ZMod 12) := IsUnit.of_mul_eq_one 7 (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by decide, ⟨isUnit_one, h7, multiples_univ.2 isUnit_one,
    multiples_univ.2 h7⟩, ?_⟩
  · exact multiples_eq.2 ⟨⟨3, by decide⟩, ⟨3, by decide⟩⟩
  · exact multiples_eq.2 ⟨⟨2, by decide⟩, ⟨2, by decide⟩⟩
  · exact multiples_eq.2 ⟨⟨5, by decide⟩, ⟨5, by decide⟩⟩
  · rw [Ne, multiples_eq]
    rintro ⟨-, c, hc⟩
    revert c
    decide
  · rw [multiples_univ.2 isUnit_one, multiples_univ.2 h7]
  · rw [Ne, multiples_eq]
    rintro ⟨-, c, hc⟩
    revert c
    decide
  · ext x
    simp only [multiples, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert x
    decide

/-- The interval from `0` to `3`. -/
abbrev I : Type := Set.Icc (0 : ℝ) 3

/-- Among the continuous real functions on `[0, 3]` there are two different from `0` with the
product `0`, and there are `a ≠ 0` and `b` that divide each other although no unit `u` gives
`b = u a`. -/
theorem functions :
    (∃ x y : C(I, ℝ), x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0) ∧
    ∃ a b s : C(I, ℝ), a ≠ 0 ∧ b = s * a ∧ a = s * b ∧ ∀ u : C(I, ℝ), b = u * a → ¬ IsUnit u := by
  let p : C(I, ℝ) := ⟨fun t => max (1 - t.1) 0, by fun_prop⟩
  let q : C(I, ℝ) := ⟨fun t => max (t.1 - 2) 0, by fun_prop⟩
  let c : C(I, ℝ) := ⟨fun t => max (-1) (min 1 (3 - 2 * t.1)), by fun_prop⟩
  let l : I := ⟨0, by norm_num, by norm_num⟩
  let r : I := ⟨3, by norm_num, by norm_num⟩
  have pl : p l = 1 := by simp [p, l]
  have pr : p r = 0 := by simp [p, r]
  have ql : q l = 0 := by simp [q, l]
  have qr : q r = 1 := by norm_num [q, r]
  have hp0 : ∀ t : I, 1 ≤ t.1 → p t = 0 := fun t h =>
    max_eq_right (show 1 - t.1 ≤ 0 by linarith)
  have hq0 : ∀ t : I, t.1 ≤ 2 → q t = 0 := fun t h =>
    max_eq_right (show t.1 - 2 ≤ 0 by linarith)
  have hc1 : ∀ t : I, t.1 ≤ 1 → c t = 1 := fun t h => by
    change max (-1) (min 1 (3 - 2 * t.1)) = 1
    rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
  have hc2 : ∀ t : I, 2 ≤ t.1 → c t = -1 := fun t h => by
    change max (-1) (min 1 (3 - 2 * t.1)) = -1
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  have cp : ∀ t, c t * p t = p t := fun t => by
    rcases le_total t.1 1 with h | h
    · rw [hc1 t h, one_mul]
    · rw [hp0 t h, mul_zero]
  have cq : ∀ t, c t * q t = -q t := fun t => by
    rcases le_total t.1 2 with h | h
    · rw [hq0 t h, mul_zero, neg_zero]
    · rw [hc2 t h, neg_one_mul]
  refine ⟨⟨p, q, fun h => ?_, fun h => ?_, ContinuousMap.ext fun t => ?_⟩,
    p + q, p - q, c, fun h => ?_, ContinuousMap.ext fun t => ?_, ContinuousMap.ext fun t => ?_,
    fun u e hu => ?_⟩
  · simp [h] at pl
  · simp [h] at qr
  · change p t * q t = 0
    rcases le_total t.1 1 with h | h
    · rw [hq0 t (by linarith), mul_zero]
    · rw [hp0 t h, zero_mul]
  · have := DFunLike.congr_fun h l
    change p l + q l = 0 at this
    rw [pl, ql] at this
    norm_num at this
  · change p t - q t = c t * (p t + q t)
    rw [mul_add, cp, cq, sub_eq_add_neg]
  · change p t + q t = c t * (p t - q t)
    rw [mul_sub, cp, cq, sub_neg_eq_add]
  · have ul : p l - q l = u l * (p l + q l) := DFunLike.congr_fun e l
    have ur : p r - q r = u r * (p r + q r) := DFunLike.congr_fun e r
    rw [pl, ql, sub_zero, add_zero, mul_one] at ul
    rw [pr, qr, zero_sub, zero_add, mul_one] at ur
    have : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    obtain ⟨t, -, ht⟩ := isPreconnected_univ.intermediate_value (Set.mem_univ r) (Set.mem_univ l)
      u.continuous.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (u r) (u l) by rw [← ul, ← ur]; constructor <;> norm_num)
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    have hz : u t * v t = 1 := DFunLike.congr_fun hv t
    simp [ht] at hz

/-- `what-follows`: in every integral domain, if `a ≠ 0`, `b = s a` and `a = t b`, then `t s = 1`,
`s` is a unit, and `a` and `b` have the same multiples. It does not follow that `a = b`: take `1`
and `-1` among the integers, with `s = t = -1`. And `s` need not be a unit in a commutative ring
with zero divisors: among the continuous functions on `[0, 3]` two functions can divide each other
although no unit leads from one to the other. -/
theorem what_follows :
    (∀ (R : Type*) [CommRing R] [IsDomain R] (a b s t : R), a ≠ 0 → b = s * a → a = t * b →
      t * s = 1 ∧ IsUnit s ∧ multiples a = multiples b) ∧
    ((1 : ℤ) ≠ 0 ∧ (-1 : ℤ) = -1 * 1 ∧ (1 : ℤ) = -1 * -1 ∧ (1 : ℤ) ≠ -1) ∧
    (¬ ∀ (R : Type) [CommRing R] (a b s t : R), a ≠ 0 → b = s * a → a = t * b → IsUnit s) ∧
    ((∃ x y : C(I, ℝ), x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0) ∧
      ∃ a b s : C(I, ℝ), a ≠ 0 ∧ b = s * a ∧ a = s * b ∧
        ∀ u : C(I, ℝ), b = u * a → ¬ IsUnit u) := by
  refine ⟨fun R _ _ a b s t ha hb hab => ?_, by decide, fun H => ?_, functions⟩
  · have h1 : t * s = 1 := mul_right_cancel₀ ha (by rw [one_mul, mul_assoc, ← hb, ← hab])
    exact ⟨h1, IsUnit.of_mul_eq_one t (by rw [mul_comm, h1]),
      multiples_eq.2 ⟨⟨s, by rw [hb, mul_comm]⟩, ⟨t, by rw [mul_comm, ← hab]⟩⟩⟩
  · obtain ⟨-, a, b, s, ha, hb, hab, hu⟩ := functions
    exact hu s hb (H _ a b s s ha hb hab)

/-- The multiples of `a` contain the multiples of `7`, are not equal to them, and are not the whole
ring of the numbers `a + b √2`. -/
def Between (a : ℤ√2) : Prop :=
  multiples (7 : ℤ√2) ⊆ multiples a ∧ multiples a ≠ multiples 7 ∧ multiples a ≠ Set.univ

/-- `proper-inclusion`: for `3 + √2` and `5 - 3√2` the set of multiples contains that of `7`, is not
equal to it, and is not the whole ring. For `1 + √2` it is the whole ring, for `7 + 7√2` it is the
set of the multiples of `7`, and `√2` does not divide `7`. The products and the values of
`a² - 2b²` in the explanation are right, and the numbers looked for are the divisors of `7` that are
neither units nor `7` times a unit. -/
theorem proper_inclusion :
    (Between (3 + sqrtd) ∧ ¬ Between (1 + sqrtd) ∧ ¬ Between (7 + 7 * sqrtd) ∧
      Between (5 - 3 * sqrtd) ∧ ¬ Between sqrtd) ∧
    (∀ a : ℤ√2, Between a ↔ a ∣ 7 ∧ ¬ IsUnit a ∧ ¬ ∃ u : ℤ√2, IsUnit u ∧ a = 7 * u) ∧
    ((7 : ℤ√2) = (3 + sqrtd) * (3 - sqrtd) ∧ (7 : ℤ√2) = (5 + 3 * sqrtd) * (5 - 3 * sqrtd)) ∧
    (form (3 + sqrtd) = 7 ∧ form (3 - sqrtd) = 7 ∧ form (5 + 3 * sqrtd) = 7 ∧
      form (5 - 3 * sqrtd) = 7) ∧
    multiples (1 + sqrtd : ℤ√2) = Set.univ ∧
    ((7 + 7 * sqrtd : ℤ√2) = 7 * (1 + sqrtd) ∧
      multiples (7 + 7 * sqrtd : ℤ√2) = multiples 7) ∧
    ¬ (sqrtd : ℤ√2) ∣ 7 := by
  have good : ∀ z w : ℤ√2, 7 = z * w → form z = 7 → Between z := by
    intro z w h hz
    refine ⟨multiples_subset.2 ⟨w, h⟩, fun e => ?_, fun e => ?_⟩
    · obtain ⟨c, hc⟩ := (multiples_eq.1 e).2
      have := congrArg form hc
      rw [form_mul, hz, show form 7 = 49 by decide] at this
      omega
    · rw [multiples_univ, isUnit_iff, hz] at e
      omega
  have hw : IsUnit (1 + sqrtd : ℤ√2) := (isUnit_iff _).2 (by decide)
  have h1 : multiples (1 + sqrtd : ℤ√2) = Set.univ := multiples_univ.2 hw
  have h7 : multiples (7 + 7 * sqrtd : ℤ√2) = multiples 7 :=
    multiples_eq.2 ⟨⟨sqrtd - 1, by decide⟩, ⟨1 + sqrtd, by decide⟩⟩
  have h2 : ¬ (sqrtd : ℤ√2) ∣ 7 := by
    rintro ⟨c, hc⟩
    have := congrArg form hc
    rw [form_mul, show form 7 = 49 by decide, show form sqrtd = -2 by decide] at this
    omega
  refine ⟨⟨good _ (3 - sqrtd) (by decide) (by decide), fun h => h.2.2 h1, fun h => h.2.1 h7,
    good _ (5 + 3 * sqrtd) (by decide) (by decide), fun h => h2 (multiples_subset.1 h.1)⟩,
    fun a => ?_, by decide, by decide, h1, ⟨by decide, h7⟩, h2⟩
  rw [Between, multiples_subset, Ne, Ne, multiples_univ]
  refine and_congr_right fun ha => ?_
  rw [and_comm, multiples_eq, and_iff_right ha]
  refine and_congr_right fun _ => not_congr ⟨fun ⟨u, hu⟩ => ⟨u, ?_, hu⟩, fun ⟨u, _, hu⟩ => ⟨u, hu⟩⟩
  obtain ⟨v, hv⟩ := ha
  rw [hu] at hv
  have e := congrArg form hv
  rw [form_mul, form_mul, show form 7 = 49 by decide] at e
  have e1 : form u * form v = 1 := by linarith
  exact (isUnit_iff u).2 (Int.eq_one_or_neg_one_of_mul_eq_one e1)

end Arche.Drills.Items.ForgettingUnits
