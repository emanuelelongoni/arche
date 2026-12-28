import Arche.Lessons.Next.N1Cancel.FourElements
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Order.Positive.Field
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.TheHalfTurn

/-!
Certificates for the drills of
`library/drills/dev.ring.cancel.divisible.the-half-turn.yaml`.

A ring has an identity; it need not commute, and `1 = 0` is allowed. The clock with `n` hours is
`ZMod n`. For an abelian group `A` written additively, "`A` is the addition of a ring" is
`∃ r : Ring A, r.toAddCommGroup = _`, where the right side is the given group. A group that is
written with multiplication is turned into an additive one by `Additive`.
-/

open Arche.Lessons.Next.N1Cancel

/-! ### Is there a product? -/

/-- A product can be carried over from a ring `R` to a group `A` along an isomorphism of `A` with
the additive group of `R`. -/
@[instance_reducible] def carry {A R : Type*} [inst : AddCommGroup A] [Ring R] (e : A ≃+ R) : Ring A :=
  { inst with
    mul := fun x y => e.symm (e x * e y)
    one := e.symm 1
    mul_assoc := fun x y z => by
      change e.symm (e (e.symm (e x * e y)) * e z) = e.symm (e x * e (e.symm (e y * e z)))
      simp [mul_assoc]
    one_mul := fun x => by change e.symm (e (e.symm 1) * e x) = x; simp
    mul_one := fun x => by change e.symm (e x * e (e.symm 1)) = x; simp
    left_distrib := fun x y z => by
      change e.symm (e x * e (y + z)) = e.symm (e x * e y) + e.symm (e x * e z)
      simp [mul_add]
    right_distrib := fun x y z => by
      change e.symm (e (x + y) * e z) = e.symm (e x * e z) + e.symm (e y * e z)
      simp [add_mul]
    zero_mul := fun x => by change e.symm (e 0 * e x) = 0; simp
    mul_zero := fun x => by change e.symm (e x * e 0) = 0; simp }

/-- The positive real numbers. -/
abbrev Pos : Type := {x : ℝ // 0 < x}

/-- The positive real numbers as a group whose addition is the usual multiplication. -/
@[instance_reducible] noncomputable def posGroup : AddCommGroup Pos :=
  inferInstanceAs (AddCommGroup (Additive Pos))

/-- The logarithm carries the multiplication of the positive real numbers to the addition of the
real numbers. -/
noncomputable def logIso : Additive Pos ≃+ ℝ where
  toFun x := Real.log (x.toMul : ℝ)
  invFun t := Additive.ofMul ⟨Real.exp t, Real.exp_pos t⟩
  left_inv x := congrArg Additive.ofMul (Subtype.ext (Real.exp_log x.toMul.2))
  right_inv t := Real.log_exp t
  map_add' x y := Real.log_mul x.toMul.2.ne' y.toMul.2.ne'

/-- `which-additions`. The angles that are fractions of a full turn are `ℚ/ℤ`, here
`AddCircle (1 : ℚ)`; they are not the addition of a ring, since every one is a double and the half
turn, which is not `0`, doubles to `0`. The pairs of fractions are, with the product place by place.
The positive real numbers are, with the product `e ^ (ln x ln y)`. The complex numbers except `0` are
not, since each is a square and `-1 ≠ 1` has the square `1`. Every group with one element is, and in
that ring `1 = 0`. -/
theorem which_additions :
    ((¬ ∃ r : Ring (AddCircle (1 : ℚ)),
        r.toAddCommGroup = (inferInstance : AddCommGroup (AddCircle (1 : ℚ)))) ∧
      (∀ a : AddCircle (1 : ℚ), ∃ u, a = 2 • u) ∧
      ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) ≠ 0 ∧ 2 • ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) = 0) ∧
    (∃ r : Ring (ℚ × ℚ), r.toAddCommGroup = (inferInstance : AddCommGroup (ℚ × ℚ)) ∧
      ∀ x y : ℚ × ℚ, r.mul x y = (x.1 * y.1, x.2 * y.2)) ∧
    (∃ r : Ring (Additive Pos), r.toAddCommGroup = (inferInstance : AddCommGroup (Additive Pos)) ∧
      ∀ x y : Additive Pos, ((r.mul x y).toMul : ℝ) =
        Real.exp (Real.log (x.toMul : ℝ) * Real.log (y.toMul : ℝ))) ∧
    ((¬ ∃ r : Ring (Additive ℂˣ),
        r.toAddCommGroup = (inferInstance : AddCommGroup (Additive ℂˣ))) ∧
      (∀ z : ℂˣ, ∃ w : ℂˣ, z = w ^ 2) ∧ (-1 : ℂˣ) ≠ 1 ∧ (-1 : ℂˣ) ^ 2 = 1) ∧
    ∀ (A : Type*) [inst : AddCommGroup A], Nat.card A = 1 →
      ∃ r : Ring A, r.toAddCommGroup = inst ∧ r.one = r.zero := by
  have halve : ∀ a : AddCircle (1 : ℚ), ∃ u, a = 2 • u := by
    intro a
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
    refine ⟨((x / 2 : ℚ) : AddCircle (1 : ℚ)), ?_⟩
    rw [← AddCircle.coe_nsmul]
    congr 1
    rw [nsmul_eq_mul]; push_cast; ring
  have half_ne : ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) ≠ 0 := by
    intro h
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℚ)).mp h
    rw [zsmul_eq_mul, mul_one] at hk
    have : (2 * k : ℤ) = 1 := by
      have : (2 * k : ℚ) = 1 := by rw [hk]; norm_num
      exact_mod_cast this
    omega
  have half_two : 2 • ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) = 0 := by
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
    exact ⟨1, by norm_num⟩
  have root : ∀ z : ℂˣ, ∃ w : ℂˣ, z = w ^ 2 := by
    intro z
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (z : ℂ) (n := 2) (by norm_num)
    have h0 : w ≠ 0 := by
      rintro rfl
      exact z.ne_zero (by rw [← hw]; norm_num)
    exact ⟨Units.mk0 w h0, Units.ext (by simp [hw])⟩
  have neg_ne : (-1 : ℂˣ) ≠ 1 := by
    intro h
    have h' := congrArg Units.val h
    norm_num at h'
  have neg_sq : (-1 : ℂˣ) ^ 2 = 1 := by simp
  refine ⟨⟨Addition.no_ring halve half_ne half_two, halve, half_ne, half_two⟩,
    ⟨inferInstance, rfl, fun x y => rfl⟩, ⟨carry logIso, rfl, fun x y => rfl⟩,
    ⟨Addition.no_ring (n := 2) (t := Additive.ofMul (-1 : ℂˣ)) (fun a => ?_)
      (fun h => neg_ne (Additive.ofMul.injective h)) (congrArg Additive.ofMul neg_sq),
      root, neg_ne, neg_sq⟩, ?_⟩
  · obtain ⟨w, hw⟩ := root a.toMul
    exact ⟨Additive.ofMul w, congrArg Additive.ofMul hw⟩
  · intro A inst hA
    have : Subsingleton A := (Nat.card_eq_one_iff_unique.mp hA).1
    let e : A ≃+ PUnit.{1} :=
      { toFun := fun _ => 0, invFun := fun _ => 0, left_inv := fun _ => Subsingleton.elim _ _,
        right_inv := fun _ => rfl, map_add' := fun _ _ => rfl }
    exact ⟨carry e, rfl, Subsingleton.elim _ _⟩

/-- `disguised-ring`. On the positive real numbers there is a ring with the sum `x y` and the product
`e ^ (ln x ln y)`. In every such ring the zero is the number `1` and the one is the number `e`; so
none of the other three pairs is right. The number `0` is not positive, `e ≠ 1`, and `x * 1` is `1`
for every `x`. The last two parts are the two equations of the explanation. -/
theorem disguised_ring :
    (∃ r : Ring Pos, (∀ x y : Pos, ((r.add x y : Pos) : ℝ) = x * y) ∧
      ∀ x y : Pos, ((r.mul x y : Pos) : ℝ) = Real.exp (Real.log x * Real.log y)) ∧
    (∀ r : Ring Pos, (∀ x y : Pos, ((r.add x y : Pos) : ℝ) = x * y) →
      (∀ x y : Pos, ((r.mul x y : Pos) : ℝ) = Real.exp (Real.log x * Real.log y)) →
      ((r.zero : Pos) : ℝ) = 1 ∧ ((r.one : Pos) : ℝ) = Real.exp 1 ∧
      ¬ (((r.zero : Pos) : ℝ) = 0 ∧ ((r.one : Pos) : ℝ) = 1) ∧
      ¬ (((r.zero : Pos) : ℝ) = 1 ∧ ((r.one : Pos) : ℝ) = 0) ∧
      ¬ (((r.zero : Pos) : ℝ) = Real.exp 1 ∧ ((r.one : Pos) : ℝ) = 1)) ∧
    (∀ x : Pos, (x : ℝ) ≠ 0) ∧ Real.exp 1 ≠ 1 ∧
    (∀ x : Pos, Real.exp (Real.log x * Real.log 1) = 1) ∧
    (∀ z : Pos, (∀ x : Pos, (x : ℝ) * z = x) ↔ (z : ℝ) = 1) ∧
    ∀ u : Pos, (∀ x : Pos, Real.exp (Real.log x * Real.log u) = x) ↔ (u : ℝ) = Real.exp 1 := by
  have he : Real.exp 1 ≠ 1 := by
    intro h
    rw [Real.exp_eq_one_iff] at h
    exact one_ne_zero h
  have zero_iff : ∀ z : Pos, (∀ x : Pos, (x : ℝ) * z = x) ↔ (z : ℝ) = 1 := by
    intro z
    refine ⟨fun h => ?_, fun h x => by rw [h, mul_one]⟩
    have := h ⟨1, one_pos⟩
    simpa using this
  have one_iff : ∀ u : Pos, (∀ x : Pos, Real.exp (Real.log x * Real.log u) = x) ↔
      (u : ℝ) = Real.exp 1 := by
    intro u
    refine ⟨fun h => ?_, fun h x => by rw [h, Real.log_exp, mul_one, Real.exp_log x.2]⟩
    have := h ⟨Real.exp 1, Real.exp_pos 1⟩
    rwa [Real.log_exp, one_mul, Real.exp_log u.2] at this
  refine ⟨?_, ?_, fun x => x.2.ne', he, fun x => by simp, zero_iff, one_iff⟩
  · -- the additive group of the positive numbers, written without `Additive`
    exact ⟨@carry Pos ℝ posGroup _ logIso, fun x y => rfl, fun x y => rfl⟩
  · intro r hadd hmul
    have h0 : ((r.zero : Pos) : ℝ) = 1 := (zero_iff _).mp fun x => by
      rw [← hadd]; exact congrArg Subtype.val (r.add_zero x)
    have h1 : ((r.one : Pos) : ℝ) = Real.exp 1 := (one_iff _).mp fun x => by
      rw [← hmul]; exact congrArg Subtype.val (r.mul_one x)
    refine ⟨h0, h1, ?_, ?_, ?_⟩
    · rintro ⟨h, -⟩; rw [h0] at h; exact one_ne_zero h
    · rintro ⟨-, h⟩; rw [h1] at h; exact (Real.exp_pos 1).ne' h
    · rintro ⟨-, h⟩; rw [h1] at h; exact he h

/-! ### What the one tells -/

/-- `c` is the characteristic of `R`, in the words of the drills: the least `k ≥ 1` such that `1`
added to itself `k` times is `0`, or `0` if there is no such `k`. -/
def IsChar (R : Type*) [Ring R] (c : ℕ) : Prop :=
  IsLeast {k : ℕ | 1 ≤ k ∧ k • (1 : R) = 0} c ∨ (c = 0 ∧ ∀ k : ℕ, 1 ≤ k → k • (1 : R) ≠ 0)

/-- This is the same as the characteristic in Mathlib: `k 1 = 0` exactly for the multiples `k` of
`c`. -/
theorem isChar_iff {R : Type*} [Ring R] {c : ℕ} : IsChar R c ↔ CharP R c := by
  constructor
  · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨rfl, h⟩)
    · have hd : ringChar R ∣ c := (ringChar.spec R c).mp (by rw [← nsmul_one, h2])
      have hpos : 1 ≤ ringChar R := Nat.pos_of_dvd_of_pos hd h1
      have hle : c ≤ ringChar R := h3 ⟨hpos, by rw [nsmul_one, ringChar.Nat.cast_ringChar]⟩
      rw [Nat.le_antisymm hle (Nat.le_of_dvd h1 hd)]
      exact ringChar.charP R
    · refine ⟨fun k => ⟨fun hk => ?_, fun hk => ?_⟩⟩
      · rcases Nat.eq_zero_or_pos k with rfl | hp
        · exact dvd_rfl
        · exact absurd (by rw [nsmul_one, hk]) (h k hp)
      · rw [Nat.eq_zero_of_zero_dvd hk, Nat.cast_zero]
  · intro hc
    rcases Nat.eq_zero_or_pos c with rfl | hp
    · refine Or.inr ⟨rfl, fun k hk h => ?_⟩
      rw [nsmul_one, CharP.cast_eq_zero_iff R 0] at h
      have := Nat.eq_zero_of_zero_dvd h
      omega
    · refine Or.inl ⟨⟨hp, by rw [nsmul_one, CharP.cast_eq_zero]⟩, ?_⟩
      rintro k ⟨hk, h⟩
      rw [nsmul_one, CharP.cast_eq_zero_iff R c] at h
      exact Nat.le_of_dvd hk h

/-- `find-characteristic`. The four characteristics are `18`, `30`, `5` and `0`. In the two rings of
pairs `k (1, 1) = 0` holds exactly if `k` is a multiple of both numbers of hours; `k` times the
identity matrix vanishes exactly for the multiples of `5`; and no multiple `k 1` with `k ≥ 1` of the
constant polynomial `1` vanishes. -/
theorem find_characteristic :
    IsChar (ZMod 6 × ZMod 9) 18 ∧ IsChar (ZMod 10 × ZMod 15) 30 ∧
    IsChar (Matrix (Fin 2) (Fin 2) (ZMod 5)) 5 ∧ IsChar (Polynomial ℤ) 0 ∧
    (∀ k : ℕ, k • ((1, 1) : ZMod 6 × ZMod 9) = 0 ↔ 6 ∣ k ∧ 9 ∣ k) ∧
    (∀ k : ℕ, k • ((1, 1) : ZMod 10 × ZMod 15) = 0 ↔ 10 ∣ k ∧ 15 ∣ k) ∧
    (∀ k : ℕ, k • (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) = 0 ↔ 5 ∣ k) ∧
    ∀ k : ℕ, 1 ≤ k → k • (Polynomial.C 1 : Polynomial ℤ) ≠ 0 := by
  have pair : ∀ (m n k : ℕ), k • ((1, 1) : ZMod m × ZMod n) = 0 ↔ m ∣ k ∧ n ∣ k := by
    intro m n k
    rw [Prod.smul_mk, Prod.mk_eq_zero, nsmul_one, nsmul_one, ZMod.natCast_eq_zero_iff,
      ZMod.natCast_eq_zero_iff]
  have pairChar : ∀ m n : ℕ, CharP (ZMod m × ZMod n) (Nat.lcm m n) := fun m n =>
    ⟨fun k => by
      rw [← nsmul_one, show (1 : ZMod m × ZMod n) = (1, 1) from rfl, pair]
      exact (Nat.lcm_dvd_iff).symm⟩
  have mat : CharP (Matrix (Fin 2) (Fin 2) (ZMod 5)) 5 := inferInstance
  have pol : IsChar (Polynomial ℤ) 0 := isChar_iff.mpr inferInstance
  refine ⟨isChar_iff.mpr (pairChar 6 9), isChar_iff.mpr (pairChar 10 15), isChar_iff.mpr mat, pol,
    pair 6 9, pair 10 15, fun k => by rw [nsmul_one, CharP.cast_eq_zero_iff _ 5], ?_⟩
  intro k hk h
  rcases pol with ⟨⟨h1, -⟩, -⟩ | ⟨-, h'⟩
  · omega
  · exact h' k hk (by simpa using h)

/-- `characteristic-six`. In every ring of characteristic `6` one has `6 r = 0` for all `r`, and
`1 + 1` and `1 + 1 + 1` are not `0` but have the product `0`. So the first and the fourth statement
always hold. The second fails in every such ring: `1 + 1 + 1` is not `0` and vanishes when it is taken
twice. The third and the fifth fail for the polynomials over the clock with six hours, which have
characteristic `6` and are infinitely many. -/
theorem characteristic_six :
    (∀ (R : Type*) [Ring R], IsChar R 6 →
      (∀ r : R, 6 • r = 0) ∧
      ((1 + 1 : R) ≠ 0 ∧ (1 + 1 + 1 : R) ≠ 0 ∧ (1 + 1 : R) * (1 + 1 + 1) = 0) ∧
      (∃ x y : R, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0) ∧
      IsLeast {k : ℕ | 1 ≤ k ∧ k • (1 + 1 + 1 : R) = 0} 2 ∧
      ¬ ∀ r : R, r ≠ 0 → IsLeast {k : ℕ | 1 ≤ k ∧ k • r = 0} 6) ∧
    IsChar (Polynomial (ZMod 6)) 6 ∧ Infinite (Polynomial (ZMod 6)) ∧
    Nat.card (Polynomial (ZMod 6)) ≠ 6 := by
  have : Nontrivial (ZMod 6) := ⟨0, 1, by decide⟩
  have inf : Infinite (Polynomial (ZMod 6)) := inferInstance
  refine ⟨?_, isChar_iff.mpr inferInstance, inf, by rw [Nat.card_eq_zero_of_infinite]; norm_num⟩
  intro R _ hR
  have hc := isChar_iff.mp hR
  have h6 : ((6 : ℕ) : R) = 0 := CharP.cast_eq_zero R 6
  have h2 : (1 + 1 : R) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : R) = 0 := by rw [← h]; push_cast; norm_num
    rw [CharP.cast_eq_zero_iff R 6] at this
    omega
  have h3 : (1 + 1 + 1 : R) ≠ 0 := by
    intro h
    have : ((3 : ℕ) : R) = 0 := by rw [← h]; push_cast; norm_num
    rw [CharP.cast_eq_zero_iff R 6] at this
    omega
  have hprod : (1 + 1 : R) * (1 + 1 + 1) = 0 := by rw [← h6]; push_cast; norm_num
  have least : IsLeast {k : ℕ | 1 ≤ k ∧ k • (1 + 1 + 1 : R) = 0} 2 := by
    refine ⟨⟨by norm_num, by rw [← h6, nsmul_eq_mul]; push_cast; norm_num⟩, ?_⟩
    rintro k ⟨hk, h⟩
    by_contra hlt
    obtain rfl : k = 1 := by omega
    exact h3 (by rwa [one_nsmul] at h)
  refine ⟨fun r => by rw [nsmul_eq_mul, h6, zero_mul], ⟨h2, h3, hprod⟩, ⟨_, _, h2, h3, hprod⟩,
    least, fun H => ?_⟩
  exact absurd ((H _ h3).unique least) (by norm_num)

/-- The characteristic of a field is `0` or a prime. -/
theorem field_char {K : Type*} [Field K] {c : ℕ} (h : IsChar K c) : c = 0 ∨ c.Prime := by
  have := isChar_iff.mp h
  exact (CharP.char_is_prime_or_zero K c).symm

/-- `fields-and-characteristic`. The characteristic of every field is `0` or a prime, so it is never
`1`, `4` or `9`. The fractions have characteristic `0`, and the clocks with `2` and with `7` hours are
fields of characteristic `2` and `7`. In every ring of characteristic `4` the square of `1 + 1` is
`0`, in every ring of characteristic `9` that of `1 + 1 + 1` is; there `1 + 1` and `1 + 1 + 1` are not
`0`. In every ring of characteristic `1` one has `1 = 0`. -/
theorem fields_and_characteristic :
    (IsChar ℚ 0 ∧ (IsField (ZMod 2) ∧ IsChar (ZMod 2) 2) ∧ IsField (ZMod 7) ∧ IsChar (ZMod 7) 7) ∧
    (∀ (K : Type*) [Field K], ¬ IsChar K 1 ∧ ¬ IsChar K 4 ∧ ¬ IsChar K 9 ∧
      ∀ c : ℕ, IsChar K c → c = 0 ∨ c.Prime) ∧
    (∀ (R : Type*) [Ring R], IsChar R 1 → (1 : R) = 0) ∧
    (∀ (R : Type*) [Ring R], IsChar R 4 → (1 + 1 : R) ≠ 0 ∧ (1 + 1 : R) * (1 + 1) = 0) ∧
    ∀ (R : Type*) [Ring R], IsChar R 9 → (1 + 1 + 1 : R) ≠ 0 ∧ (1 + 1 + 1 : R) ^ 2 = 0 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  refine ⟨⟨isChar_iff.mpr inferInstance, ⟨Field.toIsField _, isChar_iff.mpr (ZMod.charP 2)⟩,
    Field.toIsField _, isChar_iff.mpr (ZMod.charP 7)⟩, ?_, ?_, ?_, ?_⟩
  · intro K _
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun c => field_char⟩ <;>
      · have := field_char h
        norm_num at this
  · intro R _ h
    have := isChar_iff.mp h
    have h1 : ((1 : ℕ) : R) = 0 := CharP.cast_eq_zero R 1
    rwa [Nat.cast_one] at h1
  · intro R _ h
    have := isChar_iff.mp h
    have h4 : ((4 : ℕ) : R) = 0 := CharP.cast_eq_zero R 4
    refine ⟨fun h2 => ?_, by rw [← h4]; push_cast; norm_num⟩
    have : ((2 : ℕ) : R) = 0 := by rw [← h2]; push_cast; norm_num
    rw [CharP.cast_eq_zero_iff R 4] at this
    omega
  · intro R _ h
    have := isChar_iff.mp h
    have h9 : ((9 : ℕ) : R) = 0 := CharP.cast_eq_zero R 9
    refine ⟨fun h3 => ?_, by rw [← h9]; push_cast; norm_num⟩
    have : ((3 : ℕ) : R) = 0 := by rw [← h3]; push_cast; norm_num
    rw [CharP.cast_eq_zero_iff R 9] at this
    omega

/-! ### How many elements? -/

/-- `fifteen-elements`. Every ring with `15` elements, not assumed commutative, is isomorphic to the
clock with `15` hours. It has characteristic `15`, `8` elements with an inverse, `6` elements `x ≠ 0`
with `x y = 0` for some `y ≠ 0`, and `4` solutions of `x ^ 2 = x`. On the clock itself these are the
elements listed in the explanation. -/
theorem fifteen_elements :
    (∀ (R : Type*) [Ring R], Nat.card R = 15 →
      Nonempty (R ≃+* ZMod 15) ∧ IsChar R 15 ∧ Nat.card {x : R // IsUnit x} = 8 ∧
      Nat.card {x : R // x ≠ 0 ∧ ∃ y, y ≠ 0 ∧ x * y = 0} = 6 ∧
      Nat.card {x : R // x ^ 2 = x} = 4) ∧
    (∀ x : ZMod 15, IsUnit x ↔ x ∈ ({1, 2, 4, 7, 8, 11, 13, 14} : Finset (ZMod 15))) ∧
    (∀ x : ZMod 15, (x ≠ 0 ∧ ∃ y, y ≠ 0 ∧ x * y = 0) ↔
      x ∈ ({3, 5, 6, 9, 10, 12} : Finset (ZMod 15))) ∧
    (∀ x : ZMod 15, x ^ 2 = x ↔ x ∈ ({0, 1, 6, 10} : Finset (ZMod 15))) ∧
    Nat.card (ZMod 15) = 15 := by
  have units : ∀ x : ZMod 15, IsUnit x ↔
      x ∈ ({1, 2, 4, 7, 8, 11, 13, 14} : Finset (ZMod 15)) := by
    intro x
    rw [isUnit_iff_exists_inv]
    revert x; decide
  have divs : ∀ x : ZMod 15, (x ≠ 0 ∧ ∃ y, y ≠ 0 ∧ x * y = 0) ↔
      x ∈ ({3, 5, 6, 9, 10, 12} : Finset (ZMod 15)) := by decide
  have idem : ∀ x : ZMod 15, x ^ 2 = x ↔ x ∈ ({0, 1, 6, 10} : Finset (ZMod 15)) := by decide
  refine ⟨?_, units, divs, idem, Nat.card_zmod 15⟩
  intro R _ hR
  obtain ⟨⟨f, -⟩, -⟩ := Addition.squarefree.1 15 (by norm_num) (fun q hq h => by
    have h2 := hq.two_le
    have : q ≤ 3 := by have := Nat.le_of_dvd (by norm_num) h; nlinarith
    interval_cases q <;> omega) R hR
  -- a property that the isomorphism respects is counted on the clock
  have count : ∀ (P : R → Prop) (s : Finset (ZMod 15)), (∀ x, P (f x) ↔ x ∈ s) →
      Nat.card {x : R // P x} = s.card := by
    intro P s h
    rw [← Nat.card_congr (f.toEquiv.subtypeEquiv (p := fun x => x ∈ s) fun x => (h x).symm)]
    simp
  refine ⟨⟨f.symm⟩, isChar_iff.mpr ?_, ?_, ?_, ?_⟩
  · exact (RingHom.charP_iff f.toRingHom f.injective 15).mp (ZMod.charP 15)
  · rw [count _ _ fun x => (MulEquiv.isUnit_map f).trans (units x)]; decide
  · rw [count _ {3, 5, 6, 9, 10, 12} fun x => ?_]
    · decide
    · rw [← divs x, map_ne_zero_iff f f.injective]
      refine and_congr_right fun _ => ⟨?_, ?_⟩
      · rintro ⟨y, hy, h⟩
        obtain ⟨z, rfl⟩ := f.surjective y
        rw [← map_mul, map_eq_zero_iff f f.injective] at h
        exact ⟨z, fun h0 => hy (by rw [h0, map_zero]), h⟩
      · rintro ⟨y, hy, h⟩
        exact ⟨f y, (map_ne_zero_iff f f.injective).mpr hy, by rw [← map_mul, h, map_zero]⟩
  · rw [count _ {0, 1, 6, 10} fun x => ?_]
    · decide
    · rw [← idem x, ← map_pow, f.injective.eq_iff]

/-- If no square of a prime divides `n`, a ring with `n` elements is the clock with `n` hours. -/
theorem clock {n : ℕ} (hn : 1 ≤ n) (hsq : ∀ q : ℕ, q.Prime → ¬ q ^ 2 ∣ n) (R : Type*) [Ring R]
    (hR : Nat.card R = n) : Nonempty (R ≃+* ZMod n) := by
  obtain ⟨⟨f, -⟩, -⟩ := Addition.squarefree.1 n hn hsq R hR
  exact ⟨f.symm⟩

/-- `which-sizes`. If no square of a prime divides `n ≥ 1`, every ring with `n` elements is isomorphic
to the clock with `n` hours; so any two rings with `n` elements are isomorphic for `n = 1`, `21` and
`30`. The clock with `12` hours and the pairs from the clocks with `2` and `6` hours both have `12`
elements and are not isomorphic: `6 · 1 = 0` holds only for the pairs. For `25` the same is true of
the clock with `25` hours and the pairs from two clocks with `5` hours, with `5 · 1`. -/
theorem which_sizes :
    (∀ n : ℕ, 1 ≤ n → (∀ q : ℕ, q.Prime → ¬ q ^ 2 ∣ n) →
      ∀ (R : Type*) [Ring R], Nat.card R = n → Nonempty (R ≃+* ZMod n)) ∧
    (∀ n ∈ ({1, 21, 30} : Finset ℕ), ∀ (R S : Type*) [Ring R] [Ring S],
      Nat.card R = n → Nat.card S = n → Nonempty (R ≃+* S)) ∧
    (Nat.card (ZMod 12) = 12 ∧ Nat.card (ZMod 2 × ZMod 6) = 12 ∧
      6 • (1 : ZMod 2 × ZMod 6) = 0 ∧ 6 • (1 : ZMod 12) ≠ 0 ∧
      ¬ Nonempty (ZMod 12 ≃+* ZMod 2 × ZMod 6)) ∧
    (Nat.card (ZMod 25) = 25 ∧ Nat.card (ZMod 5 × ZMod 5) = 25 ∧
      5 • (1 : ZMod 5 × ZMod 5) = 0 ∧ 5 • (1 : ZMod 25) ≠ 0 ∧
      ¬ Nonempty (ZMod 25 ≃+* ZMod 5 × ZMod 5)) := by
  have sq : ∀ n ∈ ({1, 21, 30} : Finset ℕ), 1 ≤ n ∧ ∀ q : ℕ, q.Prime → ¬ q ^ 2 ∣ n := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    refine ⟨by omega, fun q hq h => ?_⟩
    have h2 := hq.two_le
    have : q ≤ 5 := by have := Nat.le_of_dvd (by omega) h; have : n ≤ 30 := by omega
                       nlinarith
    rcases hn with rfl | rfl | rfl <;> interval_cases q <;> omega
  have differ : ∀ (R S : Type) [Ring R] [Ring S] (k : ℕ), k • (1 : S) = 0 → k • (1 : R) ≠ 0 →
      ¬ Nonempty (R ≃+* S) := by
    rintro R S _ _ k hS hR ⟨f⟩
    apply hR
    apply f.injective
    rw [map_nsmul, map_one, hS, map_zero]
  refine ⟨fun n hn hsq R _ hR => clock hn hsq R hR, ?_, ⟨Nat.card_zmod 12, by rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod],
    by decide, by decide, differ _ _ 6 (by decide) (by decide)⟩, Nat.card_zmod 25,
    by rw [Nat.card_prod, Nat.card_zmod], by decide, by decide,
    differ _ _ 5 (by decide) (by decide)⟩
  intro n hn R S _ _ hR hS
  obtain ⟨h1, h2⟩ := sq n hn
  obtain ⟨f⟩ := clock h1 h2 R hR
  obtain ⟨g⟩ := clock h1 h2 S hS
  exact ⟨f.trans g.symm⟩

end Arche.Drills.Items.TheHalfTurn
