import Arche.Lessons.First.W7Extensions.CubeRoots
import Arche.Lessons.First.W7Extensions.FalseQuadratic
import Arche.Lessons.First.W7Extensions.FiniteDomain
import Arche.Lessons.First.W7Extensions.FourNumbers
import Mathlib.Algebra.DualNumber
import Mathlib.Data.Matrix.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.Real.Irrational

set_option autoImplicit false

/-!
Certificates for the drills of
`library/drills/dev.fld.extensions.finite-domain.room-to-divide.yaml`.

`num w x y z` is the real number `w + x√2 + y√3 + z√6`, `cbrt` is the real cube root of `2`, and
`ℚ⟮a⟯` is the smallest field in `ℝ` that contains `ℚ` and `a`.
-/

namespace Arche.Drills.Items.RoomToDivide

open Module IntermediateField Polynomial
open Arche.Lessons.First.W7Extensions
open Arche.Lessons.First.W7Extensions.FourNumbers (Q2 sq2 sq3 root6 compare)

universe u v

noncomputable section

/-- The real number `w + x√2 + y√3 + z√6`. -/
def num (w x y z : ℚ) : ℝ := w + x * √2 + y * √3 + z * √6

/-- The real cube root of `2`. -/
def cbrt : ℝ := CubeRoots.root

/-- The list `v` is a basis of `V` as a vector space over `K`. -/
def IsBasis (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}
    (v : Fin n → V) : Prop :=
  ∃ b : Basis (Fin n) K V, ⇑b = v

theorem sq6 : √(6 : ℝ) ^ 2 = 6 := Real.sq_sqrt (by norm_num)

theorem cbrt_cube : cbrt ^ 3 = 2 := CubeRoots.root_cube

/-- Two numbers of this form are equal only if their coordinates are. -/
theorem num_inj {w x y z w' x' y' z' : ℚ} :
    num w x y z = num w' x' y' z' ↔ w = w' ∧ x = x' ∧ y = y' ∧ z = z' := by
  constructor
  · intro h
    have h0 : FourNumbers.num (w - w') (x - x') (y - y') (z - z') = 0 := by
      unfold num at h
      unfold FourNumbers.num
      push_cast
      linear_combination h
    obtain ⟨h1, h2, h3, h4⟩ := compare h0
    exact ⟨sub_eq_zero.1 h1, sub_eq_zero.1 h2, sub_eq_zero.1 h3, sub_eq_zero.1 h4⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

/-! ### Closed under products? -/

theorem square_sum : (√2 + √3) ^ 2 = 5 + 2 * √(6 : ℝ) := by
  rw [root6]; linear_combination sq2 + sq3

theorem root12 : √(12 : ℝ) = 2 * √3 := by
  rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

/-- Drill `dev.fld.extensions.finite-domain.room-to-divide/coordinates-of-products`. Different
rational coordinates give different numbers. For each of the three products all four coordinates are
found: `5, 0, 0, 2`, then `0, 1, 2, 0`, then `1, 1, -1, -1`. The last conjuncts are the calculations
in the explanation. -/
theorem coordinates_of_products :
    (∀ w x y z w' x' y' z' : ℚ,
      num w x y z = num w' x' y' z' ↔ w = w' ∧ x = x' ∧ y = y' ∧ z = z') ∧
    (∀ w x y z : ℚ, (√2 + √3) ^ 2 = num w x y z ↔ w = 5 ∧ x = 0 ∧ y = 0 ∧ z = 2) ∧
    (∀ w x y z : ℚ, √2 * (1 + √6) = num w x y z ↔ w = 0 ∧ x = 1 ∧ y = 2 ∧ z = 0) ∧
    (∀ w x y z : ℚ, (1 + √2) * (1 - √3) = num w x y z ↔ w = 1 ∧ x = 1 ∧ y = -1 ∧ z = -1) ∧
    (√2 + √3) ^ 2 = 2 + 3 + 2 * √(6 : ℝ) ∧
    √2 * (1 + √6) = √2 + √(12 : ℝ) ∧ √2 + √(12 : ℝ) = √2 + 2 * √3 ∧
    (1 + √2) * (1 - √3) = 1 + √2 - √3 - √(6 : ℝ) := by
  have e2 : √2 * (1 + √6) = √2 + 2 * √(3 : ℝ) := by
    rw [root6]; linear_combination √3 * sq2
  have e3 : (1 + √2) * (1 - √3) = 1 + √2 - √3 - √(6 : ℝ) := by rw [root6]; ring
  refine ⟨fun _ _ _ _ _ _ _ _ => num_inj, fun w x y z => ?_, fun w x y z => ?_,
    fun w x y z => ?_, by rw [square_sum]; ring, by rw [e2, root12], by rw [root12], e3⟩
  · rw [show (√2 + √3) ^ 2 = num 5 0 0 2 by rw [square_sum]; simp [num], num_inj]
    simp only [eq_comm]
  · rw [show √2 * (1 + √6) = num 0 1 2 0 by rw [e2]; simp [num], num_inj]
    simp only [eq_comm]
  · rw [show (1 + √2) * (1 - √3) = num 1 1 (-1) (-1) by rw [e3]; simp [num]; ring, num_inj]
    simp only [eq_comm]

/-- No rational number has the cube `2`. -/
theorem no_rational_cube (q : ℚ) : q ^ 3 ≠ 2 := by
  intro h
  refine irrational_nrt_of_notint_nrt (x := (q : ℝ)) 3 2 (by exact_mod_cast h) ?_ (by norm_num)
    ⟨q, rfl⟩
  rintro ⟨y, hy⟩
  have h' : y ^ 3 = 2 := by
    have : (y : ℝ) ^ 3 = 2 := by rw [← hy]; exact_mod_cast h
    exact_mod_cast this
  rcases le_or_gt y 1 with h1 | h1
  · nlinarith [sq_nonneg y, sq_nonneg (y + 1)]
  · nlinarith [sq_nonneg y, sq_nonneg (y - 1)]

/-- The cube root of `2` is not rational. -/
theorem cbrt_irrational (q : ℚ) : cbrt ≠ q := by
  intro h
  have := cbrt_cube
  rw [h] at this
  exact no_rational_cube q (by exact_mod_cast this)

/-- The square of the cube root of `2` is not `a + b∛2`. -/
theorem cbrt_sq_ne (a b : ℚ) : cbrt ^ 2 ≠ a + b * cbrt := by
  intro h
  have key : ((a + b ^ 2 : ℚ) : ℝ) * cbrt = ((2 - a * b : ℚ) : ℝ) := by
    push_cast
    linear_combination cbrt_cube - (cbrt + b) * h
  by_cases h0 : a + b ^ 2 = 0
  · rw [h0, Rat.cast_zero, zero_mul] at key
    have h1 : 2 - a * b = 0 := by exact_mod_cast key.symm
    exact no_rational_cube (-b) (by linear_combination -h1 - b * h0)
  · refine cbrt_irrational ((2 - a * b) / (a + b ^ 2)) ?_
    rw [Rat.cast_div, eq_div_iff (by exact_mod_cast h0), mul_comm]
    exact key

/-- `1, ∛2, ∛4` are independent over the rational numbers. -/
theorem cbrt_coords {a b c : ℚ} (h : (a : ℝ) + b * cbrt + c * cbrt ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hc : c = 0 := by
    by_contra hc
    have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
    refine cbrt_sq_ne (-a / c) (-b / c) ?_
    push_cast
    field_simp
    linear_combination h
  subst hc
  have hb : b = 0 := by
    by_contra hb
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    refine cbrt_irrational (-a / b) ?_
    push_cast
    field_simp
    push_cast at h
    linear_combination h
  subst hb
  refine ⟨?_, rfl, rfl⟩
  push_cast at h
  have : (a : ℝ) = 0 := by linear_combination h
  exact_mod_cast this

/-- A set of real numbers contains, with any two numbers, also their product. -/
def Closed (S : Set ℝ) : Prop := ∀ s ∈ S, ∀ t ∈ S, s * t ∈ S

/-- Drill `dev.fld.extensions.finite-domain.room-to-divide/which-spans-are-rings`. The first and the
last set are closed under products, the two others are not: `√2·√3 = √6` is not in the second, and
`∛2·∛2 = ∛4` is not in the third. Here `∛4` is the square of `∛2`, a number with the cube `4`.
The last conjuncts are the reasons in the explanation: `1, √2, √3, √6` are independent over `ℚ`;
`r² = a + br` and `r³ = 2` give `2 = ab + (a + b²)r`; `∛2` is not rational; and `2` is not the cube of
a rational number. -/
theorem which_spans_are_rings :
    (Closed {t | ∃ a b : ℚ, t = a + b * √6} ∧
      ¬ Closed {t | ∃ a b c : ℚ, t = a + b * √2 + c * √3} ∧
      ¬ Closed {t | ∃ a b : ℚ, t = a + b * cbrt} ∧
      Closed {t | ∃ a b c : ℚ, t = a + b * cbrt + c * cbrt ^ 2}) ∧
    (cbrt ^ 3 = 2 ∧ (cbrt ^ 2) ^ 3 = 4) ∧
    √6 * √6 = (6 : ℝ) ∧
    (√2 * √3 = √(6 : ℝ) ∧ ∀ a b c : ℚ, √(6 : ℝ) ≠ a + b * √2 + c * √3) ∧
    (∀ a b : ℚ, cbrt * cbrt ≠ a + b * cbrt) ∧
    (cbrt * cbrt = cbrt ^ 2 ∧ cbrt * cbrt ^ 2 = 2 ∧ cbrt ^ 2 * cbrt ^ 2 = 2 * cbrt) ∧
    (∀ w x y z : ℚ, num w x y z = 0 → w = 0 ∧ x = 0 ∧ y = 0 ∧ z = 0) ∧
    (∀ a b r : ℝ, r ^ 3 = 2 → r ^ 2 = a + b * r → 2 = a * b + (a + b ^ 2) * r) ∧
    (∀ q : ℚ, cbrt ≠ q) ∧ (∀ q : ℚ, q ^ 3 ≠ 2) := by
  have n6 (a b c : ℚ) : √(6 : ℝ) ≠ a + b * √2 + c * √3 := by
    intro h
    have : num 0 0 0 1 = num a b c 0 := by simp [num, h]
    exact one_ne_zero (num_inj.1 this).2.2.2
  have n4 (a b : ℚ) : cbrt * cbrt ≠ a + b * cbrt := by rw [← sq]; exact cbrt_sq_ne a b
  refine ⟨⟨?_, fun h => ?_, fun h => ?_, ?_⟩, ⟨cbrt_cube, ?_⟩, by rw [← sq, sq6],
    ⟨root6.symm, n6⟩, n4, ⟨(sq _).symm, ?_, ?_⟩,
    fun w x y z h => num_inj.1 (h.trans (by simp [num])),
    fun a b r h3 h2 => by linear_combination (r + b) * h2 - h3, cbrt_irrational, no_rational_cube⟩
  · rintro _ ⟨a, b, rfl⟩ _ ⟨a', b', rfl⟩
    refine ⟨a * a' + 6 * (b * b'), a * b' + b * a', ?_⟩
    push_cast
    linear_combination ((b : ℝ) * b') * sq6
  · obtain ⟨a, b, c, h⟩ := h √2 ⟨0, 1, 0, by simp⟩ √3 ⟨0, 0, 1, by simp⟩
    exact n6 a b c (root6.trans h)
  · obtain ⟨a, b, h⟩ := h cbrt ⟨0, 1, by simp⟩ cbrt ⟨0, 1, by simp⟩
    exact n4 a b h
  · intro s hs t ht
    exact (CubeRoots.ring cbrt_cube).mul_mem hs ht
  · linear_combination (cbrt ^ 3 + 2) * cbrt_cube
  · linear_combination cbrt_cube
  · linear_combination cbrt * cbrt_cube

/-! ### Which are fields? -/

theorem ns5 : ¬ IsSquare (5 : ℚ) := by norm_num

theorem sq5 : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem sq5' : √(5 : ℝ) ^ 2 = algebraMap ℚ ℝ 5 := by rw [sq5, map_ofNat]

/-- `a + b√5 = 0` with rational `a, b` only for `a = b = 0`. -/
theorem five_coords {a b : ℚ} (h : (a : ℝ) + b * √5 = 0) : a = 0 ∧ b = 0 :=
  Quadratic.coords_zero (Quadratic.not_mem ns5 sq5') h

/-- The numbers `a + b√5` with integers `a, b`, as a ring. -/
def intFive : Subring ℝ where
  carrier := {t | ∃ a b : ℤ, t = a + b * √5}
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨a', b', rfl⟩
    refine ⟨a * a' + 5 * (b * b'), a * b' + b * a', ?_⟩
    push_cast
    linear_combination ((b : ℝ) * b') * sq5
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨a', b', rfl⟩
    exact ⟨a + a', b + b', by push_cast; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨-a, -b, by push_cast; ring⟩

/-- `2` has no inverse among the numbers `a + b√5` with integers `a, b`. -/
theorem half_missing (a b : ℤ) : (2 : ℝ) * (a + b * √5) ≠ 1 := by
  intro h
  have := (five_coords (a := 2 * a - 1) (b := 2 * b) (by push_cast; linear_combination h)).1
  have h' : 2 * a - 1 = 0 := by exact_mod_cast this
  omega

/-- Drill `dev.fld.extensions.finite-domain.room-to-divide/which-are-fields`. The five rings in the
order of the options: the first, the third and the fourth are fields, the two others are not. The
elements of `RatFunc ℚ` are the quotients `f/g` of polynomials with `g ≠ 0`.

Then the explanation. A commutative ring that contains a field `K` with the same `1`, has finite
dimension over `K`, and in which a product is `0` only if a factor is, is a field. In the first ring
the two rational coordinates are determined by the element, and in the third the three.
`diag(1,0)·diag(0,1) = 0`, and neither factor is `0`. If `f ≠ 0`, then `g/f` is the inverse of `f/g`.
The dimension of the quotients over `ℚ` is infinite. In the last ring `2` has no inverse, and the
integers are not a field. -/
theorem which_are_fields :
    ((∃ S : Subalgebra ℚ ℝ, (∀ t, t ∈ S ↔ ∃ a b : ℚ, t = a + b * √5) ∧ IsField S) ∧
      (∃ S : Subalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ),
        (∀ m, m ∈ S ↔ ∃ a b : ℚ, m = Matrix.diagonal ![a, b]) ∧
        (∀ m ∈ S, ∀ n ∈ S, m * n = n * m) ∧ ¬ IsField S) ∧
      (∃ S : Subalgebra ℚ ℝ,
        (∀ t, t ∈ S ↔ ∃ a b c : ℚ, t = a + b * cbrt + c * cbrt ^ 2) ∧ IsField S) ∧
      ((∀ x : RatFunc ℚ, ∃ f g : ℚ[X], g ≠ 0 ∧
        x = algebraMap ℚ[X] (RatFunc ℚ) f / algebraMap ℚ[X] (RatFunc ℚ) g) ∧
        IsField (RatFunc ℚ)) ∧
      (∃ S : Subring ℝ, (∀ t, t ∈ S ↔ ∃ a b : ℤ, t = a + b * √5) ∧ ¬ IsField S)) ∧
    (∀ (K : Type u) (A : Type v) [Field K] [CommRing A] [Algebra K A],
      Function.Injective (algebraMap K A) → FiniteDimensional K A →
      (∀ a b : A, a * b = 0 → a = 0 ∨ b = 0) → IsField A) ∧
    (∀ a b : ℚ, (a : ℝ) + b * √5 = 0 → a = 0 ∧ b = 0) ∧
    (∀ a b c : ℚ, (a : ℝ) + b * cbrt + c * cbrt ^ 2 = 0 → a = 0 ∧ b = 0 ∧ c = 0) ∧
    ((Matrix.diagonal ![1, 0] * Matrix.diagonal ![0, 1] : Matrix (Fin 2) (Fin 2) ℚ) = 0 ∧
      (Matrix.diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℚ) ≠ 0 ∧
      (Matrix.diagonal ![0, 1] : Matrix (Fin 2) (Fin 2) ℚ) ≠ 0) ∧
    (∀ f g : ℚ[X], f ≠ 0 → g ≠ 0 →
      (algebraMap ℚ[X] (RatFunc ℚ) f / algebraMap ℚ[X] (RatFunc ℚ) g) *
        (algebraMap ℚ[X] (RatFunc ℚ) g / algebraMap ℚ[X] (RatFunc ℚ) f) = 1) ∧
    ¬ FiniteDimensional ℚ (RatFunc ℚ) ∧
    (∀ a b : ℤ, (2 : ℝ) * (a + b * √5) ≠ 1) ∧
    ¬ IsField ℤ := by
  have prod : (Matrix.diagonal ![1, 0] * Matrix.diagonal ![0, 1] :
      Matrix (Fin 2) (Fin 2) ℚ) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have left : (Matrix.diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℚ) ≠ 0 :=
    fun h => by simpa using congrFun (congrFun h 0) 0
  have right : (Matrix.diagonal ![0, 1] : Matrix (Fin 2) (Fin 2) ℚ) ≠ 0 :=
    fun h => by simpa using congrFun (congrFun h 1) 1
  have trans : Transcendental ℚ (RatFunc.X : RatFunc ℚ) := by
    convert RatFunc.transcendental_X (K := ℚ)
    exact Subsingleton.elim _ _
  have mem (m : Matrix (Fin 2) (Fin 2) ℚ) :
      m ∈ (Matrix.diagonalAlgHom (n := Fin 2) (α := ℚ) ℚ).range ↔
        ∃ a b : ℚ, m = Matrix.diagonal ![a, b] := by
    constructor
    · rintro ⟨d, rfl⟩
      refine ⟨d 0, d 1, congrArg Matrix.diagonal ?_⟩
      funext i; fin_cases i <;> rfl
    · rintro ⟨a, b, rfl⟩
      exact ⟨![a, b], rfl⟩
  refine ⟨⟨⟨ℚ⟮√(5 : ℝ)⟯.toSubalgebra, Quadratic.mem_iff ns5 sq5', Field.toIsField ℚ⟮√(5 : ℝ)⟯⟩,
    ⟨(Matrix.diagonalAlgHom (n := Fin 2) (α := ℚ) ℚ).range, mem, ?_, fun h => ?_⟩,
    ⟨CubeRoots.ring cbrt_cube, fun _ => Iff.rfl, CubeRoots.step1 cbrt_cube⟩,
    ⟨fun x => ⟨x.num, x.denom, x.denom_ne_zero, x.num_div_denom.symm⟩, Field.toIsField _⟩,
    ⟨intFive, fun _ => Iff.rfl, fun h => ?_⟩⟩,
    fun K A _ _ _ hK _ hz => FiniteDomain.proof_by_multiplication hK hz, fun _ _ => five_coords,
    fun _ _ _ => cbrt_coords, ⟨prod, left, right⟩, fun f g hf hg => ?_,
    fun _ => trans ((Algebra.IsAlgebraic.of_finite ℚ _).isAlgebraic _),
    half_missing, Int.not_isField⟩
  · rintro _ ⟨d, rfl⟩ _ ⟨e, rfl⟩
    rw [← map_mul, mul_comm, map_mul]
  · let x : (Matrix.diagonalAlgHom (n := Fin 2) (α := ℚ) ℚ).range :=
      ⟨_, (mem _).2 ⟨1, 0, rfl⟩⟩
    let y : (Matrix.diagonalAlgHom (n := Fin 2) (α := ℚ) ℚ).range :=
      ⟨_, (mem _).2 ⟨0, 1, rfl⟩⟩
    have hx : x ≠ 0 := fun h0 => left (congrArg Subtype.val h0)
    have hxy : x * y = 0 := Subtype.ext prod
    obtain ⟨z, hz⟩ := h.mul_inv_cancel hx
    have hy : y = 0 := by
      rw [← one_mul y, ← hz, h.mul_comm x z, mul_assoc, hxy, mul_zero]
    exact right (congrArg Subtype.val hy)
  · have h2 : (2 : intFive) ≠ 0 := fun h0 => two_ne_zero (α := ℝ) (congrArg Subtype.val h0)
    obtain ⟨⟨_, a, b, rfl⟩, hb⟩ := h.mul_inv_cancel h2
    exact half_missing a b (congrArg Subtype.val hb)
  · have hf' := RatFunc.algebraMap_ne_zero hf
    have hg' := RatFunc.algebraMap_ne_zero hg
    field_simp

/-- The number `a + bε`, in the ring of dual numbers over the real numbers. -/
def dual (a b : ℝ) : DualNumber ℝ := TrivSqZeroExt.inl a + TrivSqZeroExt.inr b

theorem dual_inj {a b a' b' : ℝ} : dual a b = dual a' b' ↔ a = a' ∧ b = b' := by
  simp [dual, TrivSqZeroExt.ext_iff]

theorem dual_all (u : DualNumber ℝ) : ∃ a b : ℝ, u = dual a b :=
  ⟨u.fst, u.snd, by simp [dual, TrivSqZeroExt.ext_iff]⟩

theorem dual_mul (a b a' b' : ℝ) :
    dual a b * dual a' b' = dual (a * a') (a * b' + b * a') := by
  simp [dual, TrivSqZeroExt.ext_iff]

/-- Drill `dev.fld.extensions.finite-domain.room-to-divide/dual-numbers-fault`. The ring consists of the
`a + bε` with exactly one pair of real `a, b` for each element, with the sums and products of the
question; `ε = dual 0 1`. What the proof wants to show is false: `ε ≠ 0` has no inverse.

Line 0 is right: products commute, and the dimension over the real numbers is `2`. Line 1 is right:
for each `u` the map `v ↦ uv` is linear. In line 2 the first step is right, `u(v - w) = 0`, but not
the second: for `u = ε` it fails for `v = ε`, `w = 0`, and `T` is not injective. Line 3 is right, for
every space of finite dimension over any field. Line 4 follows from line 3: if `T` is surjective,
there is a `v` with `uv = 1`.

Then the explanation. In a commutative ring one may conclude `v = w` from `u(v - w) = 0`, for all
`u ≠ 0` and all `v, w`, exactly when a product is `0` only if a factor is; and for a single `u`
exactly when `uv = 0` only for `v = 0`. Multiplication by `ε` sends `a + bε` to `aε`, so elements with
the same `a` have the same image, and it does not reach `1`. -/
theorem dual_numbers_fault :
    ((∀ u : DualNumber ℝ, ∃ a b : ℝ, u = dual a b) ∧
      (∀ a b a' b' : ℝ, dual a b = dual a' b' ↔ a = a' ∧ b = b') ∧
      (∀ a b a' b' : ℝ, dual a b + dual a' b' = dual (a + a') (b + b')) ∧
      (∀ a b a' b' : ℝ, dual a b * dual a' b' = dual (a * a') (a * b' + b * a')) ∧
      dual 0 0 = 0 ∧ dual 1 0 = 1 ∧ dual 0 1 ^ 2 = 0) ∧
    (dual 0 1 ≠ 0 ∧ ¬ ∃ v, dual 0 1 * v = 1) ∧
    ((∀ u v : DualNumber ℝ, u * v = v * u) ∧ finrank ℝ (DualNumber ℝ) = 2) ∧
    (∀ u : DualNumber ℝ, ∃ T : DualNumber ℝ →ₗ[ℝ] DualNumber ℝ, ∀ v, T v = u * v) ∧
    (∀ u v w : DualNumber ℝ, u * v = u * w → u * (v - w) = 0) ∧
    (dual 0 1 * (dual 0 1 - 0) = 0 ∧ dual 0 1 * dual 0 1 = dual 0 1 * 0 ∧
      ¬ Function.Injective fun v => dual 0 1 * v) ∧
    (∀ (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (S : V →ₗ[K] V), Function.Injective S → Function.Surjective S) ∧
    (∀ u : DualNumber ℝ, (Function.Surjective fun v => u * v) → ∃ v, u * v = 1) ∧
    (∀ (R : Type u) [CommRing R],
      ((∀ r : R, r ≠ 0 → ∀ v w : R, r * (v - w) = 0 → v = w) ↔
        ∀ r v : R, r * v = 0 → r = 0 ∨ v = 0) ∧
      ∀ r : R, (∀ v w : R, r * (v - w) = 0 → v = w) ↔ ∀ v : R, r * v = 0 → v = 0) ∧
    (∀ a b : ℝ, dual 0 1 * dual a b = dual 0 a) := by
  have eps (a b : ℝ) : dual 0 1 * dual a b = dual 0 a := by simp [dual_mul]
  have zero : dual 0 0 = 0 := by simp [dual]
  have one : dual 1 0 = 1 := by simp [dual]
  have ne : dual 0 1 ≠ 0 := by rw [← zero, Ne, dual_inj]; simp
  have sq0 : dual 0 1 * dual 0 1 = 0 := by rw [eps, zero]
  have single (R : Type u) [CommRing R] (r : R) :
      (∀ v w : R, r * (v - w) = 0 → v = w) ↔ ∀ v : R, r * v = 0 → v = 0 :=
    ⟨fun h v hv => h v 0 (by rwa [sub_zero]), fun h v w hv => sub_eq_zero.1 (h _ hv)⟩
  refine ⟨⟨dual_all, fun _ _ _ _ => dual_inj, fun a b a' b' => ?_, dual_mul, zero, one,
      by rw [sq, sq0]⟩, ⟨ne, ?_⟩, ⟨mul_comm, ?_⟩,
    fun u => ⟨⟨⟨fun v => u * v, mul_add u⟩, ?_⟩, fun _ => rfl⟩,
    fun u v w h => by rw [mul_sub, h, sub_self],
    ⟨by rw [sub_zero, sq0], by rw [sq0, mul_zero], fun h => ne (h (by simp [sq0]))⟩,
    fun _ _ _ _ _ _ _ h => LinearMap.injective_iff_surjective.1 h, fun _ h => h 1,
    fun R _ => ⟨⟨fun h r v hv => ?_, fun h r hr => (single R r).2 fun v hv =>
      (h r v hv).resolve_left hr⟩, single R⟩, eps⟩
  · simp [dual, TrivSqZeroExt.ext_iff]
  · rintro ⟨v, hv⟩
    obtain ⟨a, b, rfl⟩ := dual_all v
    rw [eps, ← one, dual_inj] at hv
    exact zero_ne_one hv.1
  · exact (finrank_prod (R := ℝ) (M := ℝ) (M' := ℝ)).trans (by simp)
  · intro c v
    simp [TrivSqZeroExt.ext_iff]
    constructor <;> ring
  · by_cases hr : r = 0
    · exact Or.inl hr
    · exact Or.inr ((single R r).1 (h r hr) v hv)

/-- Drill `dev.fld.extensions.finite-domain.room-to-divide/one-good-element`, for every finite
commutative ring with `1 ≠ 0` and every element `a` such that `av = 0` only for `v = 0`. The answer is
yes: `a` has an inverse. On the way `av = aw` gives `a(v - w) = 0` and `v = w`, and multiplication by
`a` takes every value. A map of any finite set to itself that takes different values at different
elements takes every value. In the example, the integers modulo `6`, exactly `1` and `5` have an
inverse, `av = 0` only for `v = 0` holds for `a = 5`, and `2·3 = 0` with both factors different from
`0`. -/
theorem one_good_element :
    (∀ (R : Type u) [CommRing R] [Finite R], (1 : R) ≠ 0 →
      ∀ a : R, (∀ v : R, a * v = 0 → v = 0) →
        (∃ b : R, a * b = 1) ∧
        (∀ v w : R, a * v = a * w → a * (v - w) = 0 ∧ v = w) ∧ ∀ r : R, ∃ v, a * v = r) ∧
    (∀ (A : Type v) [Finite A] (f : A → A), Function.Injective f → Function.Surjective f) ∧
    ((∀ a : ZMod 6, (∃ b, a * b = 1) ↔ a = 1 ∨ a = 5) ∧
      (∀ v : ZMod 6, 5 * v = 0 → v = 0) ∧
      (2 : ZMod 6) * 3 = 0 ∧ (2 : ZMod 6) ≠ 0 ∧ (3 : ZMod 6) ≠ 0) := by
  refine ⟨fun R _ _ _ a ha => ?_, fun _ _ _ h => Finite.surjective_of_injective h, by decide⟩
  have inj (v w : R) (h : a * v = a * w) : a * (v - w) = 0 ∧ v = w := by
    have h0 : a * (v - w) = 0 := by rw [mul_sub, h, sub_self]
    exact ⟨h0, sub_eq_zero.1 (ha _ h0)⟩
  have sur : ∀ r : R, ∃ v, a * v = r :=
    Finite.surjective_of_injective (f := fun v => a * v) fun v w h => (inj v w h).2
  exact ⟨sur 1, inj, sur⟩

/-! ### A system that must have a solution -/

/-- Drill `dev.fld.extensions.finite-domain.room-to-divide/inverse-coordinates`. The sum of the two
fractions is `w + x√2 + y√3 + z√6` for the whole numbers `-1, -1, 1, 1` and for no others, not even for
other rational numbers. Then the two products in the explanation, and the two fractions. -/
theorem inverse_coordinates :
    (∀ w x y z : ℤ, 5 / (1 + √6) + 1 / (√2 + √3) = (w + x * √2 + y * √3 + z * √6 : ℝ) ↔
      w = -1 ∧ x = -1 ∧ y = 1 ∧ z = 1) ∧
    (∀ w x y z : ℚ, 5 / (1 + √6) + 1 / (√2 + √3) = num w x y z ↔
      w = -1 ∧ x = -1 ∧ y = 1 ∧ z = 1) ∧
    (1 + √6) * (√6 - 1) = (5 : ℝ) ∧ (√3 + √2) * (√3 - √2) = (1 : ℝ) ∧
    5 / (1 + √6) = -1 + √(6 : ℝ) ∧ 1 / (√2 + √3) = √3 - √(2 : ℝ) := by
  have p1 : (1 + √6) * (√6 - 1) = (5 : ℝ) := by linear_combination sq6
  have p2 : (√3 + √2) * (√3 - √2) = (1 : ℝ) := by linear_combination sq3 - sq2
  have f1 : 5 / (1 + √6) = -1 + √(6 : ℝ) := by
    rw [div_eq_iff (by positivity)]; linear_combination -p1
  have f2 : 1 / (√2 + √3) = √3 - √(2 : ℝ) := by
    rw [div_eq_iff (by positivity)]; linear_combination -p2
  have rat (w x y z : ℚ) : 5 / (1 + √6) + 1 / (√2 + √3) = num w x y z ↔
      w = -1 ∧ x = -1 ∧ y = 1 ∧ z = 1 := by
    rw [show 5 / (1 + √6) + 1 / (√2 + √3) = num (-1) (-1) 1 1 by
      rw [f1, f2]; simp [num]; ring, num_inj]
    simp only [eq_comm]
  refine ⟨fun w x y z => ?_, rat, p1, p2, f1, f2⟩
  have := rat w x y z
  simp only [num, Rat.cast_intCast] at this
  rw [this]
  norm_cast

/-! ### What a degree allows -/

/-- Drill `dev.fld.extensions.finite-domain.room-to-divide/degrees-in-a-tower`. `L` is any extension of
a field `K`, and `M` any field between them. "`M = K`" is `M = ⊥` and "`M = L`" is `M = ⊤`. The three
missing numbers are `4`, `3` and `1`, and in the third line `M = L`. The degrees multiply; `[M:K] = 1`
only for `M = K`, and `[L:M] = 1` only for `M = L`. -/
theorem degrees_in_a_tower {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (M : IntermediateField K L) :
    (finrank K L = 12 → finrank K M = 3 → finrank M L = 4) ∧
    (finrank K L = 9 → M ≠ ⊥ → M ≠ ⊤ → finrank K M = 3) ∧
    (finrank K L = 5 → M ≠ ⊥ → finrank M L = 1 ∧ M = ⊤) ∧
    finrank K L = finrank M L * finrank K M ∧
    (finrank K M = 1 ↔ M = ⊥) ∧ (finrank M L = 1 ↔ M = ⊤) := by
  have mul : finrank K L = finrank M L * finrank K M := by
    rw [mul_comm]; exact (finrank_mul_finrank K M L).symm
  have bot : finrank K M = 1 ↔ M = ⊥ := IntermediateField.finrank_eq_one_iff
  have top : finrank M L = 1 ↔ M = ⊤ := IntermediateField.finrank_eq_one_iff_eq_top
  refine ⟨fun h h' => ?_, fun h hb ht => ?_, fun h hb => ?_, mul, bot, top⟩
  · rw [h, h'] at mul
    omega
  · rw [h] at mul
    have hd : finrank K M ∈ Nat.divisors (3 ^ 2) := by
      rw [Nat.mem_divisors]; exact ⟨⟨_, by rw [mul_comm]; exact mul⟩, by norm_num⟩
    rw [Nat.divisors_prime_pow Nat.prime_three] at hd
    have hb' := mt bot.1 hb
    have ht' := mt top.1 ht
    simp only [Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk] at hd
    obtain ⟨i, hi, he⟩ := hd
    interval_cases i <;> norm_num at he <;> rw [← he] at mul hb' ⊢ <;> omega
  · rw [h] at mul
    rcases (Nat.dvd_prime Nat.prime_five).1 ⟨_, mul⟩ with h1 | h5
    · exact ⟨h1, top.1 h1⟩
    · rw [h5] at mul
      exact absurd (bot.1 (by omega)) hb

/-- `L` as an extension of `M = ℚ(√2)`. -/
abbrev Upper : IntermediateField Q2 ℝ := Q2⟮√(3 : ℝ)⟯

/-- The elements of `L` are the numbers `w + x√2 + y√3 + z√6`. -/
theorem mem_upper (t : ℝ) : t ∈ Upper ↔ ∃ w x y z : ℚ, t = num w x y z := by
  rw [Quadratic.mem_iff FourNumbers.ns3' (by rw [sq3, map_ofNat])]
  constructor
  · rintro ⟨⟨p, hp⟩, ⟨q, hq⟩, rfl⟩
    obtain ⟨w, x, rfl⟩ := (Quadratic.mem_iff FourNumbers.ns2 FourNumbers.sq2' _).1 hp
    obtain ⟨y, z, rfl⟩ := (Quadratic.mem_iff FourNumbers.ns2 FourNumbers.sq2' _).1 hq
    refine ⟨w, x, y, z, ?_⟩
    simp only [num, root6, IntermediateField.algebraMap_apply, eq_ratCast]
    ring
  · rintro ⟨w, x, y, z, rfl⟩
    refine ⟨⟨_, (Quadratic.mem_iff FourNumbers.ns2 FourNumbers.sq2' _).2 ⟨w, x, rfl⟩⟩,
      ⟨_, (Quadratic.mem_iff FourNumbers.ns2 FourNumbers.sq2' _).2 ⟨y, z, rfl⟩⟩, ?_⟩
    simp only [num, root6, IntermediateField.algebraMap_apply, eq_ratCast]
    ring

/-- In an extension of degree `2` the elements `1, a` are a basis if `a` is not in the small field. -/
theorem basis_one_a {K L : Type*} [Field K] [Field L] [Algebra K L] (h2 : finrank K L = 2) {a : L}
    (ha : a ∉ Set.range (algebraMap K L)) : IsBasis K ![1, a] :=
  ⟨basisOfLinearIndependentOfCardEqFinrank (Quadratic.independent ha) (by simp [h2]), by simp⟩

/-- Drill `dev.fld.extensions.finite-domain.room-to-divide/basis-over-which-field`. `M` consists of the
numbers `w + x√2`, and `L` of the numbers `w + x√2 + y√3 + z√6`; `r₂, r₃, r₆` are the elements
`√2, √3, √6` of `L`. Over `M` the lists `1, √3` and `1, √6` are bases, and `1, √2` and `1, √2, √3, √6`
are not. The degree of `L` over `M` is `2`; `√2` lies in `M`, but `√3` and `√6` do not, and
`√6/√2 = √3`; every basis over `M` has two elements;
the list `1, √2` is not independent over `M`; and the list of four is a basis over `ℚ`. The last
conjunct is the way in which the explanation puts brackets. -/
theorem basis_over_which_field :
    (∀ t : ℝ, t ∈ Q2 ↔ ∃ w x : ℚ, t = num w x 0 0) ∧
    (∀ t : ℝ, t ∈ Upper ↔ ∃ w x y z : ℚ, t = num w x y z) ∧
    ∃ r₂ r₃ r₆ : Upper, ((r₂ : ℝ) = √2 ∧ (r₃ : ℝ) = √3 ∧ (r₆ : ℝ) = √6) ∧
      (IsBasis Q2 ![1, r₃] ∧ ¬ IsBasis Q2 ![1, r₂] ∧ IsBasis Q2 ![1, r₆] ∧
        ¬ IsBasis Q2 ![1, r₂, r₃, r₆]) ∧
      finrank Q2 Upper = 2 ∧
      (√(2 : ℝ) ∈ Q2 ∧ √(3 : ℝ) ∉ Q2 ∧ √(6 : ℝ) ∉ Q2 ∧ √6 / √2 = √(3 : ℝ)) ∧
      ¬ LinearIndependent Q2 ![1, r₂] ∧
      (∀ (n : ℕ) (v : Fin n → Upper), IsBasis Q2 v → n = 2) ∧
      IsBasis ℚ ![1, r₂, r₃, r₆] ∧
      ∀ w x y z : ℚ, num w x y z = (w + x * √2) + (y + z * √2) * √3 := by
  have m2 : √(2 : ℝ) ∈ Q2 := mem_adjoin_simple_self ℚ _
  have m3 : √(3 : ℝ) ∉ Q2 := FourNumbers.not_mem
  have quot : √6 / √2 = √(3 : ℝ) := by
    rw [root6]; exact mul_div_cancel_left₀ _ (by positivity)
  have m6 : √(6 : ℝ) ∉ Q2 := fun h => m3 (quot ▸ div_mem h m2)
  have deg : finrank Q2 Upper = 2 := by
    obtain ⟨b, -⟩ := FourNumbers.upper
    rw [finrank_eq_card_basis b, Fintype.card_fin]
  have out {t : Upper} (ht : (t : ℝ) ∉ Q2) : t ∉ Set.range (algebraMap Q2 Upper) := by
    rintro ⟨c, rfl⟩
    exact ht c.2
  let r₂ : Upper := ⟨√2, (mem_upper _).2 ⟨0, 1, 0, 0, by simp [num]⟩⟩
  let r₃ : Upper := ⟨√3, (mem_upper _).2 ⟨0, 0, 1, 0, by simp [num]⟩⟩
  let r₆ : Upper := ⟨√6, (mem_upper _).2 ⟨0, 0, 0, 1, by simp [num]⟩⟩
  have dep : ¬ LinearIndependent Q2 ![1, r₂] := by
    intro h
    rw [LinearIndependent.pair_iff] at h
    have := (h ⟨√2, m2⟩ (-1) (Subtype.ext (by simp [r₂, Algebra.smul_def]))).2
    exact one_ne_zero (neg_eq_zero.1 this)
  have two (n : ℕ) (v : Fin n → Upper) : IsBasis Q2 v → n = 2 := by
    rintro ⟨b, -⟩
    rw [← deg, finrank_eq_card_basis b, Fintype.card_fin]
  refine ⟨fun t => ?_, mem_upper, r₂, r₃, r₆, ⟨rfl, rfl, rfl⟩,
    ⟨basis_one_a deg (out m3), fun ⟨b, hb⟩ => dep (hb ▸ b.linearIndependent),
      basis_one_a deg (out m6), fun h => absurd (two _ _ h) (by norm_num)⟩, deg,
    ⟨m2, m3, m6, quot⟩, dep, two, ?_, fun w x y z => by rw [num, root6]; ring⟩
  · rw [Quadratic.mem_iff FourNumbers.ns2 FourNumbers.sq2']
    simp [num]
  · obtain ⟨b, h0, h1, h2, h3⟩ := FourNumbers.basis
    refine ⟨b.map FourNumbers.same.symm, ?_⟩
    funext i
    apply Subtype.ext
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3

/-! ### Which root, which field? -/

/-- `a` and `p + q·a` with rational `p` and `q ≠ 0` give the same field. -/
theorem adjoin_affine {s t : ℝ} (p q : ℚ) (hq : q ≠ 0) (h : t = p + q * s) :
    ℚ⟮t⟯ = ℚ⟮s⟯ := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have rat (F : IntermediateField ℚ ℝ) (c : ℚ) : (c : ℝ) ∈ F := F.algebraMap_mem c
  apply le_antisymm <;> rw [adjoin_simple_le_iff]
  · rw [h]
    exact add_mem (rat _ p) (mul_mem (rat _ q) (mem_adjoin_simple_self ℚ s))
  · rw [show s = (t - p) / q by rw [h]; field_simp; ring]
    exact div_mem (sub_mem (mem_adjoin_simple_self ℚ t) (rat _ p)) (rat _ q)

/-- If `(a - c)² = D k²` with rational `c` and `k ≠ 0`, then `ℚ(a) = ℚ(√D)`. -/
theorem adjoin_of_square {a : ℝ} {D : ℕ} (c k : ℚ) (hk : k ≠ 0)
    (h : (a - c) ^ 2 = D * (k : ℝ) ^ 2) : ℚ⟮a⟯ = ℚ⟮√(D : ℝ)⟯ := by
  have h' : (a - c) ^ 2 = (k * √(D : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg D), h, mul_comm]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h' with h | h
  · exact adjoin_affine c k hk (by linear_combination h)
  · exact adjoin_affine c (-k) (neg_ne_zero.2 hk) (by push_cast; linear_combination h)

/-- A whole number greater than `1` that no square greater than `1` divides. -/
def Reduced (d : ℕ) : Prop := 1 < d ∧ ∀ n : ℕ, 1 < n → ¬ n ^ 2 ∣ d

theorem Reduced.not_square {d : ℕ} (hd : Reduced d) : ¬ IsSquare (d : ℚ) := by
  rw [Rat.isSquare_natCast_iff]
  rintro ⟨n, rfl⟩
  have h1 : 1 < n := by
    by_contra h
    have := hd.1
    interval_cases n <;> omega
  exact hd.2 n h1 ⟨1, by ring⟩

theorem prime_reduced {p : ℕ} (hp : p.Prime) : Reduced p := by
  refine ⟨hp.one_lt, fun n hn h => ?_⟩
  have hu := hp.prime.squarefree n (by rwa [← sq])
  rw [Nat.isUnit_iff] at hu
  omega

/-- If `D` is a prime number, `ℚ(√D)` is `ℚ(√d)` for no other reduced `d`. -/
theorem reduced_unique {p d : ℕ} (hp : p.Prime) (hd : Reduced d)
    (h : ℚ⟮√(p : ℝ)⟯ = ℚ⟮√(d : ℝ)⟯) : d = p := by
  have root (n : ℕ) : √(n : ℝ) ^ 2 = algebraMap ℚ ℝ n := by
    rw [Real.sq_sqrt (Nat.cast_nonneg n), map_natCast]
  have sq := Quadratic.step4 two_ne_zero hd.not_square (prime_reduced hp).not_square
    (root d) (root p) h.symm
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have : IsSquare ((d * p : ℕ) : ℚ) := by
    obtain ⟨c, hc⟩ := sq
    rw [div_eq_iff hp0] at hc
    exact ⟨c * p, by push_cast; rw [hc]; ring⟩
  rw [Rat.isSquare_natCast_iff] at this
  obtain ⟨m, hm⟩ := this
  obtain ⟨k, rfl⟩ : p ∣ m := (hp.dvd_mul.1 (hm ▸ dvd_mul_left p d)).elim id id
  have hdk : d = p * k ^ 2 := by
    refine Nat.eq_of_mul_eq_mul_right hp.pos ?_
    rw [hm]; ring
  have hk : k = 1 := by
    by_contra hk
    rcases Nat.lt_or_ge 1 k with h1 | h1
    · exact hd.2 k h1 ⟨p, by rw [hdk, mul_comm]⟩
    · have : k = 0 := by omega
      have := hd.1
      simp_all
  rw [hdk, hk, one_pow, mul_one]

/-- The two steps together. -/
theorem hidden {a : ℝ} {p : ℕ} (hp : p.Prime) (c k : ℚ) (hk : k ≠ 0)
    (h : (a - c) ^ 2 = p * (k : ℝ) ^ 2) (d : ℕ) :
    (Reduced d ∧ ℚ⟮a⟯ = ℚ⟮√(d : ℝ)⟯) ↔ d = p := by
  have ha := adjoin_of_square c k hk h
  constructor
  · rintro ⟨hd, he⟩
    exact reduced_unique hp hd (ha.symm.trans he)
  · rintro rfl
    exact ⟨prime_reduced hp, ha⟩

/-- Drill `dev.fld.extensions.finite-domain.room-to-divide/hidden-square-root`. For every real solution
`a` of the equation, exactly one whole number `d > 1` that no square greater than `1` divides has
`ℚ(a) = ℚ(√d)`: it is `17`, `2`, `13` and `3`. Each equation has a real solution. Then the four squares
in the explanation. -/
theorem hidden_square_root :
    (∀ a : ℝ, a ^ 2 = a + 4 → ∀ d : ℕ, (Reduced d ∧ ℚ⟮a⟯ = ℚ⟮√(d : ℝ)⟯) ↔ d = 17) ∧
    (∀ a : ℝ, a ^ 2 = 2 * a + 1 → ∀ d : ℕ, (Reduced d ∧ ℚ⟮a⟯ = ℚ⟮√(d : ℝ)⟯) ↔ d = 2) ∧
    (∀ a : ℝ, a ^ 2 = 3 * a + 1 → ∀ d : ℕ, (Reduced d ∧ ℚ⟮a⟯ = ℚ⟮√(d : ℝ)⟯) ↔ d = 13) ∧
    (∀ a : ℝ, a ^ 2 = 4 * a - 1 → ∀ d : ℕ, (Reduced d ∧ ℚ⟮a⟯ = ℚ⟮√(d : ℝ)⟯) ↔ d = 3) ∧
    ((∃ a : ℝ, a ^ 2 = a + 4) ∧ (∃ a : ℝ, a ^ 2 = 2 * a + 1) ∧ (∃ a : ℝ, a ^ 2 = 3 * a + 1) ∧
      ∃ a : ℝ, a ^ 2 = 4 * a - 1) ∧
    (∀ a : ℝ, a ^ 2 = a + 4 → (a - 1 / 2) ^ 2 = 17 / 4) ∧ (17 / 4 : ℚ) = 17 * (1 / 2) ^ 2 ∧
    (∀ a : ℝ, a ^ 2 = 2 * a + 1 → (a - 1) ^ 2 = 2) ∧
    (∀ a : ℝ, a ^ 2 = 3 * a + 1 → (a - 3 / 2) ^ 2 = 13 / 4) ∧
    (∀ a : ℝ, a ^ 2 = 4 * a - 1 → (a - 2) ^ 2 = 3) := by
  have s13 : √(13 : ℝ) ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have s17 : √(17 : ℝ) ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  refine ⟨fun a h => hidden (by norm_num) (1 / 2) (1 / 2) (by norm_num) ?_,
    fun a h => hidden (by norm_num) 1 1 (by norm_num) ?_,
    fun a h => hidden (by norm_num) (3 / 2) (1 / 2) (by norm_num) ?_,
    fun a h => hidden (by norm_num) 2 1 (by norm_num) ?_,
    ⟨⟨(1 + √17) / 2, by linear_combination s17 / 4⟩, ⟨1 + √2, by linear_combination sq2⟩,
      ⟨(3 + √13) / 2, by linear_combination s13 / 4⟩, ⟨2 + √3, by linear_combination sq3⟩⟩,
    fun a h => ?_, by norm_num, fun a h => ?_, fun a h => ?_, fun a h => ?_⟩ <;>
  · push_cast
    linear_combination h

/-- Drill `dev.fld.extensions.finite-domain.room-to-divide/same-field-as-root-six`. The first, the third
and the fourth field are `ℚ(√6)`, the second and the fifth are not. Then the reasons: `24/6 = 2²`;
`12/6 = 2` is not the square of a rational number; `√(2/3) = √6/3`; the square of `√2 + √3` is
`5 + 2√6`; `√2 + √3` is not `a + b√6` with rational `a, b`; and its field contains `ℚ(√6)` properly.
The last conjunct is the rule at the head of the explanation, for the square roots `s, t` of rational
numbers `d, e`, negative ones included, in any field that contains `ℚ`. -/
theorem same_field_as_root_six :
    (ℚ⟮√(24 : ℝ)⟯ = ℚ⟮√(6 : ℝ)⟯ ∧ ℚ⟮√(12 : ℝ)⟯ ≠ ℚ⟮√(6 : ℝ)⟯ ∧
      ℚ⟮√(2 / 3 : ℝ)⟯ = ℚ⟮√(6 : ℝ)⟯ ∧ ℚ⟮5 - 2 * √(6 : ℝ)⟯ = ℚ⟮√(6 : ℝ)⟯ ∧
      ℚ⟮√2 + √(3 : ℝ)⟯ ≠ ℚ⟮√(6 : ℝ)⟯) ∧
    (24 / 6 : ℚ) = 2 ^ 2 ∧ ((12 / 6 : ℚ) = 2 ∧ ¬ IsSquare (2 : ℚ)) ∧
    ((2 / 3 : ℚ) = 6 / 3 ^ 2 ∧ √(2 / 3 : ℝ) = 1 / 3 * √6) ∧
    (√2 + √3) ^ 2 = 5 + 2 * √(6 : ℝ) ∧
    (∀ a b : ℚ, √2 + √(3 : ℝ) ≠ a + b * √6) ∧
    ℚ⟮√(6 : ℝ)⟯ < ℚ⟮√2 + √(3 : ℝ)⟯ ∧
    (∀ (L : Type u) [Field L] [Algebra ℚ L] (d e : ℚ) (s t : L), ¬ IsSquare d → ¬ IsSquare e →
      s ^ 2 = algebraMap ℚ L d → t ^ 2 = algebraMap ℚ L e → (ℚ⟮s⟯ = ℚ⟮t⟯ ↔ IsSquare (d / e))) := by
  have r24 : √(24 : ℝ) = 2 * √6 := by
    rw [show (24 : ℝ) = 2 ^ 2 * 6 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have r23 : √(2 / 3 : ℝ) = 1 / 3 * √6 := by
    rw [show (2 / 3 : ℝ) = (1 / 3) ^ 2 * 6 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have no (a b : ℚ) : √2 + √(3 : ℝ) ≠ a + b * √6 := by
    intro h
    have : num 0 1 1 0 = num a 0 0 b := by simp [num, h]
    exact one_ne_zero (num_inj.1 this).2.1
  have sq6' : √(6 : ℝ) ^ 2 = algebraMap ℚ ℝ 6 := by rw [sq6, map_ofNat]
  have ne : ℚ⟮√2 + √(3 : ℝ)⟯ ≠ ℚ⟮√(6 : ℝ)⟯ := by
    intro h
    obtain ⟨a, b, hab⟩ := (Quadratic.mem_iff FourNumbers.ns6 sq6' _).1
      (h ▸ mem_adjoin_simple_self ℚ (√2 + √(3 : ℝ)))
    exact no a b hab
  have le : ℚ⟮√(6 : ℝ)⟯ ≤ ℚ⟮√2 + √(3 : ℝ)⟯ := by
    have hsq : ℚ⟮(√2 + √(3 : ℝ)) ^ 2⟯ = ℚ⟮√(6 : ℝ)⟯ :=
      adjoin_affine 5 2 two_ne_zero (by rw [square_sum]; norm_num)
    rw [← hsq, adjoin_simple_le_iff]
    exact pow_mem (mem_adjoin_simple_self ℚ _) 2
  refine ⟨⟨adjoin_affine 0 2 two_ne_zero (by rw [r24]; norm_num), fun h => ?_,
    adjoin_affine 0 (1 / 3) (by norm_num) (by rw [r23]; norm_num),
    adjoin_affine 5 (-2) (by norm_num) (by push_cast; ring), ne⟩, by norm_num,
    ⟨by norm_num, FourNumbers.ns2⟩, ⟨by norm_num, r23⟩, square_sum, no,
    lt_of_le_of_ne le ne.symm, fun L _ _ d e s t hd he hs ht =>
      ⟨Quadratic.step4 two_ne_zero hd he hs ht, Quadratic.step3 hd he hs ht⟩⟩
  have h12 : ¬ IsSquare (12 : ℚ) := by norm_num
  have := Quadratic.step4 two_ne_zero h12 FourNumbers.ns6
    (by rw [Real.sq_sqrt (by norm_num), map_ofNat]) sq6' h
  exact FourNumbers.ns2 (by convert this using 1; norm_num)

/-! ### Four elements -/

/-- Drill `dev.fld.extensions.finite-domain.room-to-divide/power-in-four`, for every field that consists
of `0, 1, w, w + 1`, with `1 + 1 = 0` and `w² = w + 1`. Then `w¹⁰⁰ = w`, and this is none of the other
three elements. Also `w³ = w(w + 1) = 1`; the elements other than `0` form a group of order `3`, and `w`
generates it. The last conjunct says that there is such a field. -/
theorem power_in_four :
    (∀ (F : Type u) [Field F] (w : F), (∀ z : F, z = 0 ∨ z = 1 ∨ z = w ∨ z = w + 1) →
      (1 : F) + 1 = 0 → w ^ 2 = w + 1 →
      (w ^ 100 = w ∧ w ^ 100 ≠ 0 ∧ w ^ 100 ≠ 1 ∧ w ^ 100 ≠ w + 1) ∧
      (w ^ 3 = w * (w + 1) ∧ w * (w + 1) = w ^ 2 + w ∧ w ^ 2 + w = 2 * w + 1 ∧
        w + w = 0 ∧ w ^ 3 = 1) ∧
      Nat.card Fˣ = 3 ∧ ∃ g : Fˣ, (g : F) = w ∧ ∀ h : Fˣ, h ∈ Subgroup.zpowers g) ∧
    ∃ (F : Type) (_ : Field F) (w : F), (∀ z : F, z = 0 ∨ z = 1 ∨ z = w ∨ z = w + 1) ∧
      (1 : F) + 1 = 0 ∧ w ^ 2 = w + 1 := by
  constructor
  · intro F _ w all two hw
    have ww : w + w = 0 := by linear_combination w * two
    have cube : w ^ 3 = 1 := by linear_combination (w + 1) * hw + ww
    have w0 : w ≠ 0 := by
      rintro rfl
      simp at cube
    have w1 : w ≠ 1 := by
      rintro rfl
      exact one_ne_zero (α := F) (by linear_combination hw + two)
    have hund : w ^ 100 = w := by
      rw [show 100 = 3 * 33 + 1 by norm_num, pow_succ, pow_mul, cube, one_pow, one_mul]
    let g : Fˣ := Units.mk0 w w0
    have ord : orderOf g = 3 := by
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact orderOf_eq_prime (Units.ext (by simpa [g] using cube))
        (fun h => w1 (by simpa [g] using congrArg Units.val h))
    have gen (h : Fˣ) : h ∈ Subgroup.zpowers g := by
      rcases all h with h0 | h1 | h2 | h3
      · exact absurd h0 h.ne_zero
      · rw [show h = 1 from Units.ext h1]
        exact one_mem _
      · rw [show h = g from Units.ext h2]
        exact Subgroup.mem_zpowers g
      · rw [show h = g ^ 2 from Units.ext (by simp [g, h3, hw])]
        exact pow_mem (Subgroup.mem_zpowers g) 2
    refine ⟨⟨hund, by rwa [hund], by rwa [hund], by rw [hund]; simp⟩,
      ⟨by rw [← hw]; ring, by ring, by linear_combination hw, ww, cube⟩, ?_, g, rfl, gen⟩
    rw [← ord, orderOf_eq_card_of_forall_mem_zpowers gen]
  · exact ⟨FalseQuadratic.L, inferInstance, FalseQuadratic.w, FalseQuadratic.elements,
      by rw [one_add_one_eq_two]; exact FalseQuadratic.two_zero, FalseQuadratic.w_sq⟩

/-- Drill `dev.fld.extensions.finite-domain.room-to-divide/where-two-is-needed`. `K` is any field, `L`
an extension of degree `2`, and `a` an element of `L` that is not in `K`. Options 0 and 1 are true for
all of them, in every characteristic. Options 2 and 3 are not: both fail for the field with the
elements `0, 1, w, w + 1`, where `1 + 1 = 0` and `w² = w + 1`, over the field `0, 1`. There only `0` and
`1` have a square in the small field, and `x² = x + 1` has the two solutions `w` and `w + 1`.
The last conjunct holds in every field: with `a` also `p - a` solves `x² = px + q`, and it is `a` only if `2a = p`. -/
theorem where_two_is_needed :
    (∀ (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L], finrank K L = 2 →
      ∀ a : L, a ∉ Set.range (algebraMap K L) →
        IsBasis K ![1, a] ∧ ∃ p q : K, a ^ 2 = algebraMap K L p * a + algebraMap K L q) ∧
    (¬ ∀ (K L : Type) [Field K] [Field L] [Algebra K L], finrank K L = 2 →
      ∃ s : L, s ∉ Set.range (algebraMap K L) ∧ s ^ 2 ∈ Set.range (algebraMap K L)) ∧
    (¬ ∀ (K L : Type) [Field K] [Field L] [Algebra K L], finrank K L = 2 →
      ∀ a : L, a ∉ Set.range (algebraMap K L) → ∀ p q : K,
        a ^ 2 = algebraMap K L p * a + algebraMap K L q →
        ∀ x : L, x ^ 2 = algebraMap K L p * x + algebraMap K L q → x = a) ∧
    (∃ (L : Type) (_ : Field L) (_ : Algebra (ZMod 2) L) (w : L),
      finrank (ZMod 2) L = 2 ∧ (∀ z : L, z = 0 ∨ z = 1 ∨ z = w ∨ z = w + 1) ∧
      (1 : L) + 1 = 0 ∧ w ^ 2 = w + 1 ∧ w ∉ Set.range (algebraMap (ZMod 2) L) ∧
      (∀ s : L, s ^ 2 ∈ Set.range (algebraMap (ZMod 2) L) ↔ s = 0 ∨ s = 1) ∧
      (∀ x : L, x ^ 2 = x + 1 ↔ x = w ∨ x = w + 1) ∧ w ≠ w + 1) ∧
    ∀ (L : Type v) [Field L] (a p q : L), a ^ 2 = p * a + q →
      (p - a) ^ 2 = p * (p - a) + q ∧ (p - a = a ↔ 2 * a = p) := by
  have w1 : (FalseQuadratic.w + 1) ^ 2 = FalseQuadratic.w + 1 + 1 := by
    rw [FalseQuadratic.w1_sq]
    linear_combination -FalseQuadratic.two_zero
  have sq := FalseQuadratic.four_elements.2.2.2.2.2.2.1
  refine ⟨fun K L _ _ _ h a ha => ⟨basis_one_a h ha, ?_⟩, fun claim => ?_, fun claim => ?_,
    ⟨FalseQuadratic.L, inferInstance, inferInstance, FalseQuadratic.w, FalseQuadratic.degree,
    FalseQuadratic.elements, by rw [one_add_one_eq_two]; exact FalseQuadratic.two_zero,
    FalseQuadratic.w_sq, FalseQuadratic.w_not_mem, sq, fun x => ⟨fun hx => ?_, ?_⟩, by simp⟩,
    fun L _ a p q h => ⟨by linear_combination h, fun e => by linear_combination -e,
      fun e => by linear_combination -e⟩⟩
  · obtain ⟨q, p, h⟩ := Quadratic.spans h ha (a ^ 2)
    exact ⟨p, q, by rw [h, add_comm]⟩
  · obtain ⟨s, hs, hs2⟩ := claim FalseQuadratic.K FalseQuadratic.L FalseQuadratic.degree
    rcases FalseQuadratic.squares s hs2 with rfl | rfl
    · exact hs ⟨0, map_zero _⟩
    · exact hs ⟨1, map_one _⟩
  · have := claim FalseQuadratic.K FalseQuadratic.L FalseQuadratic.degree FalseQuadratic.w
      FalseQuadratic.w_not_mem 1 1 (by rw [map_one, one_mul, FalseQuadratic.w_sq])
      (FalseQuadratic.w + 1) (by rw [map_one, one_mul, w1])
    simp at this
  · rcases FalseQuadratic.elements x with rfl | rfl | h | h
    · simp at hx
    · simp at hx
    · exact Or.inl h
    · exact Or.inr h
  · rintro (rfl | rfl)
    · exact FalseQuadratic.w_sq
    · exact w1

end

end Arche.Drills.Items.RoomToDivide
