import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
Certificates for the drills of
`library/drills/dev.ring.quotient.kill.polynomial-ring.yaml`.

`R[X]` is Mathlib's ring of polynomials, in which two polynomials are equal exactly if all their
coefficients are. `p.eval x` is the value of `p` at `x`, and `p.map σ` is `p` with `σ` applied to each
coefficient. `ℤ[X, Y]` is `MvPolynomial (Fin 2) ℤ`, with `X 0` for `X` and `X 1` for `Y`. Ring maps `→+*`
send `1` to `1`, and a `Subring` contains the `1` of the whole ring.
-/

set_option autoImplicit false

namespace Arche.Drills.Items.PolynomialRing

open Polynomial

/-! ### Zero, or only zero everywhere? -/

/-- What the question asks: the value is `0` at all three elements, and the polynomial is not `0`. -/
def OnlyZeroValues (p : (ZMod 3)[X]) : Prop := (∀ x, p.eval x = 0) ∧ p ≠ 0

/-- `dev.ring.quotient.kill.polynomial-ring/zero-at-three-elements`. The first, third and fifth polynomial
have only the value `0` and are not `0`. The second has the value `-1`, which is not `0`, at `0`, and the
fourth is the polynomial `0`. Also the reasons: `x³ = x` for the three elements, `2x + x = 3x = 0`,
`X⁴ - X²` is `X` times the first polynomial, and `3 = 6 = 0`. -/
theorem zero_at_three_elements :
    (OnlyZeroValues (X ^ 3 - X) ∧ ¬ OnlyZeroValues (X ^ 2 - 1) ∧ OnlyZeroValues (2 * X ^ 3 + X) ∧
      ¬ OnlyZeroValues (3 * X ^ 2 + 6 * X) ∧ OnlyZeroValues (X ^ 4 - X ^ 2)) ∧
    (∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2) ∧ (∀ x : ZMod 3, x ^ 3 = x) ∧
    (∀ x : ZMod 3, 2 * x ^ 3 + x = 2 * x + x ∧ 2 * x + x = 3 * x ∧ 3 * x = 0) ∧
    (X ^ 4 - X ^ 2 : (ZMod 3)[X]) = X * (X ^ 3 - X) ∧
    (X ^ 2 - 1 : (ZMod 3)[X]).eval 0 = -1 ∧ (-1 : ZMod 3) ≠ 0 ∧
    (3 : ZMod 3) = 0 ∧ (6 : ZMod 3) = 0 ∧ (3 * X ^ 2 + 6 * X : (ZMod 3)[X]) = 0 := by
  have z : (3 * X ^ 2 + 6 * X : (ZMod 3)[X]) = 0 := by
    have h : (3 : (ZMod 3)[X]) = 0 := by
      have := congrArg (C : ZMod 3 → (ZMod 3)[X]) (by decide : (3 : ZMod 3) = 0)
      rwa [map_ofNat, map_zero] at this
    linear_combination (X ^ 2 + 2 * X) * h
  have e : (X ^ 2 - 1 : (ZMod 3)[X]).eval 0 = -1 := by simp
  refine ⟨⟨⟨fun x => ?_, fun h => ?_⟩, fun h => ?_, ⟨fun x => ?_, fun h => ?_⟩, fun h => h.2 z,
    ⟨fun x => ?_, fun h => ?_⟩⟩, by decide, by decide, by decide, by ring, e, by decide, by decide,
    by decide, z⟩
  · simp only [eval_sub, eval_pow, eval_X]
    revert x; decide
  · have := congrArg (fun p : (ZMod 3)[X] => p.coeff 3) h
    simp [coeff_X] at this
  · have := h.1 0
    rw [e] at this
    exact absurd this (by decide)
  · simp only [eval_add, eval_mul, eval_ofNat, eval_pow, eval_X]
    revert x; decide
  · have := congrArg (fun p : (ZMod 3)[X] => p.coeff 1) h
    simp [coeff_X, coeff_ofNat_mul, coeff_X_pow] at this
  · simp only [eval_sub, eval_pow, eval_X]
    revert x; decide
  · have := congrArg (fun p : (ZMod 3)[X] => p.coeff 4) h
    simp [coeff_X_pow] at this

/-! ### A test for integer roots -/

/-- The polynomial `p`, with its coefficients taken modulo `m`, has no root in `ℤ/m`. -/
def NoRootMod (m : ℕ) (p : ℤ[X]) : Prop :=
  ∀ x : ZMod m, (p.map (Int.castRingHom (ZMod m))).eval x ≠ 0

/-- The value modulo `m` at an integer is the value at the integer, taken modulo `m`. -/
theorem value_mod (m : ℕ) (p : ℤ[X]) (n : ℤ) :
    (p.map (Int.castRingHom (ZMod m))).eval (n : ZMod m) = ((p.eval n : ℤ) : ZMod m) := by
  simp

/-- Modulo `2` the two values at `0` and `1` decide. -/
theorem noRootMod_two (p : ℤ[X]) :
    NoRootMod 2 p ↔ ((p.eval 0 : ℤ) : ZMod 2) = 1 ∧ ((p.eval 1 : ℤ) : ZMod 2) = 1 := by
  have h0 := value_mod 2 p 0
  have h1 := value_mod 2 p 1
  rw [← h0, ← h1]
  have two : ∀ y : ZMod 2, y ≠ 0 ↔ y = 1 := by decide
  rw [← two, ← two]
  refine ⟨fun h => ⟨h _, h _⟩, fun h x => ?_⟩
  have : x = ((0 : ℤ) : ZMod 2) ∨ x = ((1 : ℤ) : ZMod 2) := by revert x; decide
  rcases this with rfl | rfl
  · exact h.1
  · exact h.2

/-- `dev.ring.quotient.kill.polynomial-ring/no-root-modulo-two`. The first, third and fifth polynomial have
no root modulo `2`; their values at `0` and `1` are those of the explanation, and all are `1` modulo `2`. The
second has the root `1` modulo `2` and the fourth the root `0`, and yet these two have no integer root. For
every polynomial with integer coefficients and every `m`: if there is no root modulo `m`, there is no integer
root. -/
theorem no_root_modulo_two :
    (NoRootMod 2 (X ^ 2 + X + 3) ∧ ¬ NoRootMod 2 (X ^ 2 + 1) ∧ NoRootMod 2 (X ^ 3 + X + 5) ∧
      ¬ NoRootMod 2 (X ^ 2 - 6) ∧ NoRootMod 2 (3 * X ^ 2 + X + 7)) ∧
    (∀ (m : ℕ) (p : ℤ[X]), NoRootMod m p → ∀ n : ℤ, p.eval n ≠ 0) ∧
    ((X ^ 2 + X + 3 : ℤ[X]).eval 0 = 3 ∧ (X ^ 2 + X + 3 : ℤ[X]).eval 1 = 5 ∧
      (X ^ 3 + X + 5 : ℤ[X]).eval 0 = 5 ∧ (X ^ 3 + X + 5 : ℤ[X]).eval 1 = 7 ∧
      (3 * X ^ 2 + X + 7 : ℤ[X]).eval 0 = 7 ∧ (3 * X ^ 2 + X + 7 : ℤ[X]).eval 1 = 11) ∧
    ((3 : ZMod 2) = 1 ∧ (5 : ZMod 2) = 1 ∧ (7 : ZMod 2) = 1 ∧ (11 : ZMod 2) = 1) ∧
    ((X ^ 2 + 1 : ℤ[X]).map (Int.castRingHom (ZMod 2))).eval 1 = 0 ∧
    ((X ^ 2 - 6 : ℤ[X]).map (Int.castRingHom (ZMod 2))).eval 0 = 0 ∧
    (∀ n : ℤ, (X ^ 2 + 1 : ℤ[X]).eval n ≠ 0) ∧ (∀ n : ℤ, (X ^ 2 - 6 : ℤ[X]).eval n ≠ 0) := by
  have a : ((X ^ 2 + 1 : ℤ[X]).map (Int.castRingHom (ZMod 2))).eval 1 = 0 := by
    simp; decide
  have b : ((X ^ 2 - 6 : ℤ[X]).map (Int.castRingHom (ZMod 2))).eval 0 = 0 := by
    simp; decide
  refine ⟨⟨?_, fun h => h 1 a, ?_, fun h => h 0 b, ?_⟩, fun m p h n hn => ?_, by norm_num,
    by decide, a, b, fun n => ?_, fun n hn => ?_⟩
  · rw [noRootMod_two]; norm_num; decide
  · rw [noRootMod_two]; norm_num; decide
  · rw [noRootMod_two]; norm_num; decide
  · refine h n ?_
    rw [value_mod, hn, Int.cast_zero]
  · simp only [eval_add, eval_pow, eval_X, eval_one]
    positivity
  · simp only [eval_sub, eval_pow, eval_X, eval_ofNat] at hn
    have h1 : n < 3 := by nlinarith
    have h2 : -3 < n := by nlinarith
    interval_cases n <;> omega

/-! ### Choose freely -/

/-- A ring map from `ℤ[X]` to a commutative ring is the choice of the image of `X`. -/
noncomputable def oneVariable (S : Type*) [CommRing S] : (ℤ[X] →+* S) ≃ S where
  toFun f := f X
  invFun s := eval₂RingHom (Int.castRingHom S) s
  left_inv f := ringHom_ext' (RingHom.ext_int _ _) (by simp)
  right_inv s := by simp

/-- A ring map from `ℤ[X, Y]` to a commutative ring is the choice of the images of `X` and `Y`. -/
noncomputable def twoVariables (S : Type*) [CommRing S] :
    (MvPolynomial (Fin 2) ℤ →+* S) ≃ (Fin 2 → S) where
  toFun f i := f (MvPolynomial.X i)
  invFun s := MvPolynomial.eval₂Hom (Int.castRingHom S) s
  left_inv f := MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) (by simp)
  right_inv s := by ext; simp

/-- There is no ring map from `ℤ/4` to `ℤ/6`. -/
theorem no_map : IsEmpty (ZMod 4 →+* ZMod 6) := ⟨fun f => by
  have h : f (1 + 1 + 1 + 1) = 1 + 1 + 1 + 1 := by simp only [map_add, map_one]
  rw [(by decide : (1 + 1 + 1 + 1 : ZMod 4) = 0), map_zero] at h
  exact absurd h (by decide)⟩

/-- `dev.ring.quotient.kill.polynomial-ring/count-choices`. The four numbers are 6, 9, 4 and 0. Also the
reasons: from `ℤ` there is exactly one ring map to every ring; for every commutative ring and all values
chosen for the variables there is exactly one ring map from `ℤ[X]` and from `ℤ[X, Y]` with these values; the
sum of four ones is `0` in `ℤ/4` and is `4`, not `0`, in `ℤ/6`; and so there is no ring map from `ℤ/4` to
`ℤ/6`, and none from `(ℤ/4)[X]`. -/
theorem count_choices :
    (Nat.card (ℤ[X] →+* ZMod 6) = 6 ∧ Nat.card (MvPolynomial (Fin 2) ℤ →+* ZMod 3) = 9 ∧
      Nat.card (ℤ[X] →+* ZMod 2 × ZMod 2) = 4 ∧ Nat.card ((ZMod 4)[X] →+* ZMod 6) = 0) ∧
    (∀ (S : Type*) [Ring S], ∃! _f : ℤ →+* S, True) ∧
    (∀ (S : Type*) [CommRing S] (s t : S), (∃! f : ℤ[X] →+* S, f X = s) ∧
      ∃! f : MvPolynomial (Fin 2) ℤ →+* S, f (.X 0) = s ∧ f (.X 1) = t) ∧
    (1 + 1 + 1 + 1 : ZMod 4) = 0 ∧ (1 + 1 + 1 + 1 : ZMod 6) = 4 ∧ (4 : ZMod 6) ≠ 0 ∧
    IsEmpty (ZMod 4 →+* ZMod 6) ∧ IsEmpty ((ZMod 4)[X] →+* ZMod 6) := by
  have none : IsEmpty ((ZMod 4)[X] →+* ZMod 6) := ⟨fun f => no_map.false (f.comp C)⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun S _ => ⟨Int.castRingHom S, trivial, fun _ _ => RingHom.ext_int _ _⟩,
    fun S _ s t => ⟨?_, ?_⟩, by decide, by decide, by decide, no_map, none⟩
  · rw [Nat.card_congr (oneVariable _), Nat.card_zmod]
  · rw [Nat.card_congr (twoVariables _), Nat.card_eq_fintype_card]
    simp
  · rw [Nat.card_congr (oneVariable _), Nat.card_prod, Nat.card_zmod]
  · exact Nat.card_of_isEmpty
  · exact (oneVariable S).bijective.existsUnique s
  · obtain ⟨f, hf, u⟩ := (twoVariables S).bijective.existsUnique ![s, t]
    refine ⟨f, ⟨congrFun hf 0, congrFun hf 1⟩, fun g hg => u g ?_⟩
    ext i
    fin_cases i
    · exact hg.1
    · exact hg.2

/-- If two elements of any ring commute, some ring map from `ℤ[X, Y]` has them as the values at `X` and
`Y`. -/
theorem exists_of_commute {S : Type*} [Ring S] {a b : S} (h : a * b = b * a) :
    ∃ f : MvPolynomial (Fin 2) ℤ →+* S, f (.X 0) = a ∧ f (.X 1) = b := by
  let s : Set S := {a, b}
  have comm : s.Pairwise Commute := by
    rintro x (rfl | rfl) y (rfl | rfl) _
    · rfl
    · exact h
    · exact h.symm
    · rfl
  let _ : CommRing (Subring.closure s) :=
    { (inferInstance : Ring (Subring.closure s)) with
      mul_comm := (Subring.isMulCommutative_closure comm).is_comm.comm }
  let v : Fin 2 → Subring.closure s :=
    ![⟨a, Subring.subset_closure (Or.inl rfl)⟩, ⟨b, Subring.subset_closure (Or.inr rfl)⟩]
  exact ⟨(Subring.closure s).subtype.comp
    (MvPolynomial.eval₂Hom (Int.castRingHom (Subring.closure s)) v),
    congrArg Subtype.val (MvPolynomial.eval₂Hom_X' _ v 0),
    congrArg Subtype.val (MvPolynomial.eval₂Hom_X' _ v 1)⟩

/-- `dev.ring.quotient.kill.polynomial-ring/two-matrices`. No: such a ring map does not exist for all integer
`2 × 2` matrices `A` and `B`. For each pair it exists exactly when `AB = BA`. For the two matrices of the
explanation `AB` has its single `1` in the upper left corner and `BA` in the lower right one, so for them there
is none. With one variable there is always such a ring map. -/
theorem two_matrices :
    (¬ ∀ A B : Matrix (Fin 2) (Fin 2) ℤ,
      ∃ f : MvPolynomial (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) ℤ, f (.X 0) = A ∧ f (.X 1) = B) ∧
    (∀ A B : Matrix (Fin 2) (Fin 2) ℤ,
      (∃ f : MvPolynomial (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) ℤ, f (.X 0) = A ∧ f (.X 1) = B) ↔
        A * B = B * A) ∧
    ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ) * !![0, 0; 1, 0] = !![1, 0; 0, 0] ∧
      (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) * !![0, 1; 0, 0] = !![0, 0; 0, 1] ∧
      (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ) ≠ !![0, 0; 0, 1]) ∧
    (∀ A : Matrix (Fin 2) (Fin 2) ℤ, ∃ f : ℤ[X] →+* Matrix (Fin 2) (Fin 2) ℤ, f X = A) := by
  have key : ∀ A B : Matrix (Fin 2) (Fin 2) ℤ,
      (∃ f : MvPolynomial (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) ℤ, f (.X 0) = A ∧ f (.X 1) = B) ↔
        A * B = B * A := by
    refine fun A B => ⟨?_, exists_of_commute⟩
    rintro ⟨f, rfl, rfl⟩
    rw [← map_mul, mul_comm, map_mul]
  have calc3 : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ) * !![0, 0; 1, 0] = !![1, 0; 0, 0] ∧
      (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) * !![0, 1; 0, 0] = !![0, 0; 0, 1] ∧
      (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ) ≠ !![0, 0; 0, 1] := by decide
  refine ⟨fun all => ?_, key, calc3, fun A => ?_⟩
  · have := (key _ _).1 (all !![0, 1; 0, 0] !![0, 0; 1, 0])
    rw [calc3.1, calc3.2.1] at this
    exact calc3.2.2 this
  · exact ⟨eval₂RingHom' (Int.castRingHom _) A fun n => Int.cast_commute n A, by simp⟩

/-! ### Is it reached? -/

/-- The elements of `ℤ[1/6]` are the fractions that can be written with a power of `6` as denominator. -/
theorem mem_sixth (q : ℚ) :
    q ∈ Subring.closure {(1 / 6 : ℚ)} ↔ ∃ (m : ℤ) (n : ℕ), q = m / 6 ^ n := by
  constructor
  · intro h
    induction h using Subring.closure_induction with
    | mem x hx => exact ⟨1, 1, by rw [hx]; norm_num⟩
    | zero => exact ⟨0, 0, by norm_num⟩
    | one => exact ⟨1, 0, by norm_num⟩
    | add x y _ _ hx hy =>
      obtain ⟨m, n, rfl⟩ := hx
      obtain ⟨k, l, rfl⟩ := hy
      exact ⟨m * 6 ^ l + k * 6 ^ n, n + l, by push_cast; rw [pow_add]; field_simp⟩
    | neg x _ hx =>
      obtain ⟨m, n, rfl⟩ := hx
      exact ⟨-m, n, by push_cast; ring⟩
    | mul x y _ _ hx hy =>
      obtain ⟨m, n, rfl⟩ := hx
      obtain ⟨k, l, rfl⟩ := hy
      exact ⟨m * k, n + l, by push_cast; rw [pow_add]; field_simp⟩
  · rintro ⟨m, n, rfl⟩
    have := mul_mem (intCast_mem (Subring.closure {(1 / 6 : ℚ)}) m)
      (pow_mem (Subring.subset_closure (Set.mem_singleton (1 / 6 : ℚ))) n)
    rwa [div_pow, one_pow, mul_one_div] at this

/-- `5` divides no power of `6`. -/
theorem five_not_dvd (n : ℕ) : ¬ (5 : ℤ) ∣ 6 ^ n := fun h => by
  have := (by norm_num : Prime (5 : ℤ)).dvd_of_dvd_pow h
  omega

/-- `dev.ring.quotient.kill.polynomial-ring/one-sixth`. The numbers 1/2, 5/9, 7/12 and 1/8 lie in the subring
of `ℚ` generated by 1/6, and 1/5 and 3/10 do not. Also the reasons: the elements are exactly the fractions
`m / 6ⁿ`; the four ways of writing; `1/5 = m/6ⁿ` gives `6ⁿ = 5m`, and `3/10 = m/6ⁿ` gives `3 · 6ⁿ = 10m`,
but `5` divides neither `6ⁿ` nor `3 · 6ⁿ`. -/
theorem one_sixth :
    ((1 / 2 : ℚ) ∈ Subring.closure {(1 / 6 : ℚ)} ∧ (5 / 9 : ℚ) ∈ Subring.closure {(1 / 6 : ℚ)} ∧
      (1 / 5 : ℚ) ∉ Subring.closure {(1 / 6 : ℚ)} ∧ (7 / 12 : ℚ) ∈ Subring.closure {(1 / 6 : ℚ)} ∧
      (3 / 10 : ℚ) ∉ Subring.closure {(1 / 6 : ℚ)} ∧ (1 / 8 : ℚ) ∈ Subring.closure {(1 / 6 : ℚ)}) ∧
    (∀ q : ℚ, q ∈ Subring.closure {(1 / 6 : ℚ)} ↔ ∃ (m : ℤ) (n : ℕ), q = m / 6 ^ n) ∧
    ((1 / 2 : ℚ) = 3 / 6 ∧ (5 / 9 : ℚ) = 20 / 36 ∧ (7 / 12 : ℚ) = 21 / 36 ∧ (1 / 8 : ℚ) = 27 / 216 ∧
      (36 : ℚ) = 6 ^ 2 ∧ (216 : ℚ) = 6 ^ 3) ∧
    (∀ (m : ℤ) (n : ℕ), ((1 / 5 : ℚ) = m / 6 ^ n → (6 : ℤ) ^ n = 5 * m) ∧
      ((3 / 10 : ℚ) = m / 6 ^ n → 3 * (6 : ℤ) ^ n = 10 * m)) ∧
    (∀ n : ℕ, ¬ (5 : ℤ) ∣ 6 ^ n ∧ ¬ (5 : ℤ) ∣ 3 * 6 ^ n) := by
  have eqs : ∀ (m : ℤ) (n : ℕ), ((1 / 5 : ℚ) = m / 6 ^ n → (6 : ℤ) ^ n = 5 * m) ∧
      ((3 / 10 : ℚ) = m / 6 ^ n → 3 * (6 : ℤ) ^ n = 10 * m) := by
    refine fun m n => ⟨fun h => ?_, fun h => ?_⟩
    · rw [div_eq_div_iff (by norm_num) (by positivity)] at h
      have h' : (6 : ℚ) ^ n = 5 * m := by linarith
      exact_mod_cast h'
    · rw [div_eq_div_iff (by norm_num) (by positivity)] at h
      have h' : 3 * (6 : ℚ) ^ n = 10 * m := by linarith
      exact_mod_cast h'
  have no : ∀ n : ℕ, ¬ (5 : ℤ) ∣ 6 ^ n ∧ ¬ (5 : ℤ) ∣ 3 * 6 ^ n := fun n =>
    ⟨five_not_dvd n, fun h => by
      rcases (by norm_num : Prime (5 : ℤ)).dvd_or_dvd h with h | h
      · omega
      · exact five_not_dvd n h⟩
  refine ⟨⟨(mem_sixth _).2 ⟨3, 1, by norm_num⟩, (mem_sixth _).2 ⟨20, 2, by norm_num⟩, fun h => ?_,
    (mem_sixth _).2 ⟨21, 2, by norm_num⟩, fun h => ?_, (mem_sixth _).2 ⟨27, 3, by norm_num⟩⟩,
    mem_sixth, by norm_num, eqs, no⟩
  · obtain ⟨m, n, e⟩ := (mem_sixth _).1 h
    exact (no n).1 ⟨m, (eqs m n).1 e⟩
  · obtain ⟨m, n, e⟩ := (mem_sixth _).1 h
    exact (no n).2 ⟨2 * m, by rw [(eqs m n).2 e]; ring⟩

/-- The pairs of integers whose entries differ by an even number, as a subring of `ℤ × ℤ`. -/
def sameParity : Subring (ℤ × ℤ) where
  carrier := {p | Even (p.2 - p.1)}
  mul_mem' {p q} hp hq := by
    obtain ⟨k, hk⟩ := hp
    obtain ⟨l, hl⟩ := hq
    refine ⟨k * q.2 + p.1 * l, ?_⟩
    simp only [Prod.fst_mul, Prod.snd_mul]
    linear_combination q.2 * hk + p.1 * hl
  one_mem' := ⟨0, rfl⟩
  add_mem' {p q} hp hq := by
    obtain ⟨k, hk⟩ := hp
    obtain ⟨l, hl⟩ := hq
    refine ⟨k + l, ?_⟩
    simp only [Prod.fst_add, Prod.snd_add]
    linear_combination hk + hl
  zero_mem' := ⟨0, rfl⟩
  neg_mem' {p} hp := by
    obtain ⟨k, hk⟩ := hp
    refine ⟨-k, ?_⟩
    simp only [Prod.fst_neg, Prod.snd_neg]
    linear_combination -hk

/-- The subring generated by `(1, 3)` consists of the pairs whose entries differ by an even number. -/
theorem closure_eq : Subring.closure {((1, 3) : ℤ × ℤ)} = sameParity := by
  apply le_antisymm
  · rw [Subring.closure_le]
    rintro _ rfl
    exact ⟨1, rfl⟩
  · rintro ⟨a, c⟩ ⟨k, hk⟩
    have g := Subring.subset_closure (Set.mem_singleton ((1, 3) : ℤ × ℤ))
    have := add_mem (zsmul_mem (one_mem (Subring.closure {((1, 3) : ℤ × ℤ)})) a)
      (zsmul_mem (sub_mem g (one_mem _)) k)
    convert this using 1
    ext
    · simp
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, Prod.snd_one, smul_eq_mul]
      change c - a = k + k at hk
      linarith

/-- `dev.ring.quotient.kill.polynomial-ring/one-and-three`. The pairs (0, 2), (5, 1) and (0, -4) lie in the
subring of `ℤ × ℤ` generated by (1, 3), and (1, 0) and (2, 3) do not. Also the reasons:
`(1, 3) - (1, 1) = (0, 2)` and `a(1, 1) + b(0, 2) = (a, a + 2b)`; the subring consists of exactly these pairs,
that is, of the pairs whose entries differ by an even number; and entry by entry the products of numbers of the
same parity have the same parity. -/
theorem one_and_three :
    (((1, 0) : ℤ × ℤ) ∉ Subring.closure {((1, 3) : ℤ × ℤ)} ∧
      ((0, 2) : ℤ × ℤ) ∈ Subring.closure {((1, 3) : ℤ × ℤ)} ∧
      ((5, 1) : ℤ × ℤ) ∈ Subring.closure {((1, 3) : ℤ × ℤ)} ∧
      ((2, 3) : ℤ × ℤ) ∉ Subring.closure {((1, 3) : ℤ × ℤ)} ∧
      ((0, -4) : ℤ × ℤ) ∈ Subring.closure {((1, 3) : ℤ × ℤ)}) ∧
    ((1, 3) - (1, 1) : ℤ × ℤ) = (0, 2) ∧
    (∀ a b : ℤ, a • ((1, 1) : ℤ × ℤ) + b • ((0, 2) : ℤ × ℤ) = (a, a + 2 * b)) ∧
    (∀ p : ℤ × ℤ, (p ∈ Subring.closure {((1, 3) : ℤ × ℤ)} ↔ Even (p.2 - p.1)) ∧
      (p ∈ Subring.closure {((1, 3) : ℤ × ℤ)} ↔ ∃ a b : ℤ, p = (a, a + 2 * b))) ∧
    (∀ a a' b b' : ℤ, Even (a' - a) → Even (b' - b) → Even (a' * b' - a * b)) := by
  have mem : ∀ p : ℤ × ℤ, p ∈ Subring.closure {((1, 3) : ℤ × ℤ)} ↔ Even (p.2 - p.1) := fun p => by
    rw [closure_eq]; rfl
  refine ⟨?_, by decide, fun a b => ?_, fun p => ⟨mem p, ?_⟩, fun a a' b b' h k => ?_⟩
  · simp only [mem]
    decide
  · ext
    · simp
    · simp [mul_comm]
  · rw [mem]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨p.1, k, Prod.ext rfl (by change p.2 = p.1 + 2 * k; linarith)⟩
    · rintro ⟨a, b, rfl⟩
      exact ⟨b, by ring⟩
  · exact sameParity.mul_mem (x := (a, a')) (y := (b, b')) h k

end Arche.Drills.Items.PolynomialRing
