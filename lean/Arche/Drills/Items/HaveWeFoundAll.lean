import Mathlib
import Arche.Developments.HaveWeFoundAll.Claim4
import Arche.Drills.Items.WhatOrdinaryIntegersKnow
import Arche.Lessons.First.W8Whole.CubicFields
import Arche.Lessons.First.W8Whole.QuadraticDiscriminant

/-! Certificates for the fixed drills of `dev.nt.whole.discriminant.have-we-found-all`.

`IsIntegral ℤ z` is what the drills call *whole* (`WhichNumbersAreWhole.whole_def`). `ℚ⟮a⟯` is the field
`ℚ(a)`, and `gen ℚ a` is the number `a` as an element of it. `√` is the real square root.
`TraceForm.disc b` is the determinant of the matrix of the traces `Tr(bᵢ bⱼ)`, for a list `b` of any
length `n` in a number field. -/

set_option autoImplicit false

namespace Arche.Drills.Items.HaveWeFoundAll

open Polynomial IntermediateField
open IntermediateField.AdjoinSimple (gen)
open Arche.Drills.Items.WhichNumbersAreWhole (quad_whole whole_rat not_rat sq_root)
open Arche.Drills.Items.WhatOrdinaryIntegersKnow (quad_norm gen_sq sqrt_basis not_sq)
open Arche.Lessons.First.W8Whole.TraceForm Arche.Lessons.First.W8Whole.IntegralBasis
open Arche.Lessons.First.W8Whole.Index Arche.Lessons.First.W8Whole.CubicFields

/-! ### A determinant of traces -/

/-- The discriminant of a list of two numbers, the determinant of the four traces. -/
noncomputable def disc2 {E : Type*} [Field E] [Algebra ℚ E] (b₁ b₂ : E) : ℚ :=
  !![Algebra.trace ℚ E (b₁ * b₁), Algebra.trace ℚ E (b₁ * b₂);
     Algebra.trace ℚ E (b₂ * b₁), Algebra.trace ℚ E (b₂ * b₂)].det

section Two
variable {E : Type*} [Field E] [CharZero E] {a : E} {d : ℚ}

/-- The traces of the products of `x + y a` and `z + w a`, where `a² = d`. -/
theorem trace_mul (ha : a ^ 2 = d) (hd : ∀ r : ℚ, r ^ 2 ≠ d) (x y z w : ℚ) :
    Algebra.trace ℚ ℚ⟮a⟯ (((x : ℚ⟮a⟯) + y * gen ℚ a) * (z + w * gen ℚ a)) =
      2 * (x * z + d * y * w) := by
  have : ((x : ℚ⟮a⟯) + y * gen ℚ a) * (z + w * gen ℚ a) =
      ((x * z + d * y * w : ℚ) : ℚ⟮a⟯) + ((x * w + y * z : ℚ) : ℚ⟮a⟯) * gen ℚ a := by
    push_cast; linear_combination (y * w : ℚ⟮a⟯) * gen_sq ha
  rw [this, (quad_norm ha hd _ _).2]

/-- In `ℚ(a)` with `a² = d` the discriminant of `x + y a`, `z + w a` is `4d (xw - yz)²`. -/
theorem disc2_eq (ha : a ^ 2 = d) (hd : ∀ r : ℚ, r ^ 2 ≠ d) (x y z w : ℚ) :
    disc2 ((x : ℚ⟮a⟯) + y * gen ℚ a) (z + w * gen ℚ a) = 4 * d * (x * w - y * z) ^ 2 := by
  rw [disc2, Matrix.det_fin_two_of, trace_mul ha hd, trace_mul ha hd, trace_mul ha hd,
    trace_mul ha hd]
  ring

/-- Every element of `ℚ(a)` is `x + y a`. -/
theorem exists_coords (ha : a ^ 2 = d) (hd : ∀ r : ℚ, r ^ 2 ≠ d) (α : ℚ⟮a⟯) :
    ∃ x y : ℚ, α = x + y * gen ℚ a := by
  obtain ⟨b, h0, h1⟩ := sqrt_basis ha hd
  exact ⟨b.repr α 0, b.repr α 1, by
    conv_lhs => rw [← b.sum_repr α, Fin.sum_univ_two, h0, h1]
    simp [Rat.smul_def]⟩

/-- The discriminant of a list of two is zero exactly if one member is a rational multiple of the
other. -/
theorem disc2_zero (ha : a ^ 2 = d) (hd : ∀ r : ℚ, r ^ 2 ≠ d) (b₁ b₂ : ℚ⟮a⟯) :
    disc2 b₁ b₂ = 0 ↔ (∃ r : ℚ, b₂ = r * b₁) ∨ ∃ r : ℚ, b₁ = r * b₂ := by
  obtain ⟨x, y, rfl⟩ := exists_coords ha hd b₁
  obtain ⟨z, w, rfl⟩ := exists_coords ha hd b₂
  have d0 : d ≠ 0 := fun h => hd 0 (by rw [h]; norm_num)
  constructor
  · rw [disc2_eq ha hd]
    intro h
    have h : x * w - y * z = 0 := by simpa [d0] using h
    by_cases hx : x = 0
    · by_cases hy : y = 0
      · exact .inr ⟨0, by simp [hx, hy]⟩
      · refine .inl ⟨w / y, ?_⟩
        have hz : z = w / y * x := by field_simp; linear_combination -h
        have hw : w = w / y * y := by field_simp
        have hz' := congrArg (Rat.cast (K := ℚ⟮a⟯)) hz
        have hw' := congrArg (Rat.cast (K := ℚ⟮a⟯)) hw
        push_cast at hz' hw' ⊢
        linear_combination hz' + gen ℚ a * hw'
    · refine .inl ⟨z / x, ?_⟩
      have hz : z = z / x * x := by field_simp
      have hw : w = z / x * y := by field_simp; linear_combination h
      have hz' := congrArg (Rat.cast (K := ℚ⟮a⟯)) hz
      have hw' := congrArg (Rat.cast (K := ℚ⟮a⟯)) hw
      push_cast at hz' hw' ⊢
      linear_combination hz' + gen ℚ a * hw'
  · rintro (⟨r, h⟩ | ⟨r, h⟩)
    · rw [h, show (r : ℚ⟮a⟯) * (x + y * gen ℚ a) = ((r * x : ℚ) : ℚ⟮a⟯) +
        ((r * y : ℚ) : ℚ⟮a⟯) * gen ℚ a by push_cast; ring, disc2_eq ha hd]
      ring
    · rw [h, show (r : ℚ⟮a⟯) * (z + w * gen ℚ a) = ((r * z : ℚ) : ℚ⟮a⟯) +
        ((r * w : ℚ) : ℚ⟮a⟯) * gen ℚ a by push_cast; ring, disc2_eq ha hd]
      ring

/-- A list of two is linearly independent over `ℚ` exactly if no member is a rational multiple of the
other. -/
theorem independent_iff (b₁ b₂ : E) :
    LinearIndependent ℚ ![b₁, b₂] ↔ ¬ ((∃ r : ℚ, b₂ = r * b₁) ∨ ∃ r : ℚ, b₁ = r * b₂) := by
  rw [LinearIndependent.pair_iff]
  constructor
  · rintro h (⟨r, hr⟩ | ⟨r, hr⟩)
    · have := (h r (-1) (by rw [hr]; simp [Rat.smul_def])).2
      norm_num at this
    · have := (h (-1) r (by rw [hr]; simp [Rat.smul_def])).1
      norm_num at this
  · intro h s t e
    rw [Rat.smul_def, Rat.smul_def] at e
    by_cases ht : t = 0
    · refine ⟨?_, ht⟩
      by_contra hs
      have hs' : (s : E) ≠ 0 := Rat.cast_ne_zero.mpr hs
      refine h (.inr ⟨0, ?_⟩)
      have : (s : E) * b₁ = 0 := by simpa [ht] using e
      simpa using (mul_eq_zero.mp this).resolve_left hs'
    · have ht' : (t : E) ≠ 0 := Rat.cast_ne_zero.mpr ht
      refine absurd (.inl ⟨-s / t, ?_⟩) h
      push_cast
      field_simp
      linear_combination e

end Two

theorem s7 : √(7 : ℝ) ^ 2 = (7 : ℚ) := by push_cast; exact Real.sq_sqrt (by norm_num)
theorem s2 : √(2 : ℝ) ^ 2 = (2 : ℚ) := by push_cast; exact Real.sq_sqrt (by norm_num)
theorem s13 : √(13 : ℝ) ^ 2 = (13 : ℚ) := by push_cast; exact Real.sq_sqrt (by norm_num)
theorem i13 : Irrational √(13 : ℝ) := by
  exact_mod_cast (show Nat.Prime 13 by norm_num).irrational_sqrt
theorem n7 (r : ℚ) : r ^ 2 ≠ 7 := by
  exact_mod_cast not_sq (n := 7) (by exact_mod_cast (show Nat.Prime 7 by norm_num).irrational_sqrt) r
theorem n2 (r : ℚ) : r ^ 2 ≠ 2 := by
  exact_mod_cast not_sq (n := 2) (by exact_mod_cast Nat.prime_two.irrational_sqrt) r
theorem n13 (r : ℚ) : r ^ 2 ≠ 13 := by exact_mod_cast not_sq (n := 13) (by exact_mod_cast i13) r

/-- In `ℚ(√7)` the trace is `Tr(x + y√7) = 2x`, the discriminant of `1, √7` is `28` and the one of
`2, 3√7` is `1008`. The four traces of the first list are `2, 0, 0, 14`; those of the second are
`8, 0, 0, 126`, with `8 · 126 = 1008`. The second list comes from the first by a matrix with the
determinant `6`, and `6² · 28 = 1008`. -/
theorem two_discriminants (s : ℚ⟮√(7 : ℝ)⟯) (hs : s = gen ℚ √(7 : ℝ)) :
    (∀ x y : ℚ, Algebra.trace ℚ ℚ⟮√(7 : ℝ)⟯ (x + y * s) = 2 * x) ∧
    disc2 1 s = 28 ∧ disc2 2 (3 * s) = 1008 ∧
    (Algebra.trace ℚ ℚ⟮√(7 : ℝ)⟯ (1 * 1) = 2 ∧ Algebra.trace ℚ ℚ⟮√(7 : ℝ)⟯ (1 * s) = 0 ∧
      Algebra.trace ℚ ℚ⟮√(7 : ℝ)⟯ (s * 1) = 0 ∧ Algebra.trace ℚ ℚ⟮√(7 : ℝ)⟯ (s * s) = 14) ∧
    (Algebra.trace ℚ ℚ⟮√(7 : ℝ)⟯ (2 * 2) = 8 ∧ Algebra.trace ℚ ℚ⟮√(7 : ℝ)⟯ (2 * (3 * s)) = 0 ∧
      Algebra.trace ℚ ℚ⟮√(7 : ℝ)⟯ (3 * s * 2) = 0 ∧
      Algebra.trace ℚ ℚ⟮√(7 : ℝ)⟯ (3 * s * (3 * s)) = 126) ∧
    ((2 : ℚ⟮√(7 : ℝ)⟯) = ((!![2, 0; 0, 3] : Matrix _ _ ℚ) 0 0 : ℚ) * 1 +
        ((!![2, 0; 0, 3] : Matrix _ _ ℚ) 1 0 : ℚ) * s ∧
      3 * s = ((!![2, 0; 0, 3] : Matrix _ _ ℚ) 0 1 : ℚ) * 1 +
        ((!![2, 0; 0, 3] : Matrix _ _ ℚ) 1 1 : ℚ) * s ∧
      (!![2, 0; 0, 3] : Matrix _ _ ℚ).det = 6) ∧
    (6 : ℚ) ^ 2 * 28 = 1008 ∧ (8 : ℚ) * 126 = 1008 := by
  subst hs
  have t := trace_mul s7 n7
  have e1 : (1 : ℚ⟮√(7 : ℝ)⟯) = ((1 : ℚ) : ℚ⟮√(7 : ℝ)⟯) + ((0 : ℚ) : ℚ⟮√(7 : ℝ)⟯) * gen ℚ √7 := by simp
  have e2 : (2 : ℚ⟮√(7 : ℝ)⟯) = ((2 : ℚ) : ℚ⟮√(7 : ℝ)⟯) + ((0 : ℚ) : ℚ⟮√(7 : ℝ)⟯) * gen ℚ √7 := by simp
  have es : gen ℚ √(7 : ℝ) = ((0 : ℚ) : ℚ⟮√(7 : ℝ)⟯) + ((1 : ℚ) : ℚ⟮√(7 : ℝ)⟯) * gen ℚ √7 := by simp
  have e3 : 3 * gen ℚ √(7 : ℝ) =
      ((0 : ℚ) : ℚ⟮√(7 : ℝ)⟯) + ((3 : ℚ) : ℚ⟮√(7 : ℝ)⟯) * gen ℚ √7 := by simp
  have a1 := t 1 0 1 0
  have a2 := t 1 0 0 1
  have a3 := t 0 1 1 0
  have a4 := t 0 1 0 1
  have b1 := t 2 0 2 0
  have b2 := t 2 0 0 3
  have b3 := t 0 3 2 0
  have b4 := t 0 3 0 3
  rw [← e1] at a1
  rw [← e1, ← es] at a2 a3
  rw [← es] at a4
  rw [← e2] at b1
  rw [← e2, ← e3] at b2 b3
  rw [← e3] at b4
  norm_num at a1 a2 a3 a4 b1 b2 b3 b4
  refine ⟨fun x y => (quad_norm s7 n7 x y).2, ?_, ?_, ⟨?_, ?_, ?_, a4⟩, ⟨?_, b2, b3, b4⟩,
    ⟨by simp, by simp, by norm_num [Matrix.det_fin_two_of]⟩, by norm_num, by norm_num⟩
  · rw [disc2, Matrix.det_fin_two_of]; norm_num [a1, a2, a3, a4]
  · rw [disc2, Matrix.det_fin_two_of]; norm_num [b1, b2, b3, b4]
  · simpa using a1
  · simpa using a2
  · simpa using a3
  · norm_num [b1]

/-- In `ℚ(√2)` the discriminants of the four lists are `8`, `0`, `32` and `0`. The discriminant of any
list of two is `0` exactly if the list is not a basis over `ℚ`, and exactly if one member is a rational
multiple of the other. The two multiples of the explanation are proved, and the third list is
independent. -/
theorem which_vanish (s : ℚ⟮√(2 : ℝ)⟯) (hs : s = gen ℚ √(2 : ℝ)) :
    (disc2 1 s = 8 ∧ disc2 (1 + s) (2 + 2 * s) = 0 ∧ disc2 (1 + s) (1 - s) = 32 ∧
      disc2 s (3 * s) = 0) ∧
    (∀ b₁ b₂ : ℚ⟮√(2 : ℝ)⟯,
      (disc2 b₁ b₂ = 0 ↔
        ¬ (LinearIndependent ℚ ![b₁, b₂] ∧ Submodule.span ℚ (Set.range ![b₁, b₂]) = ⊤)) ∧
      (disc2 b₁ b₂ = 0 ↔ (∃ r : ℚ, b₂ = r * b₁) ∨ ∃ r : ℚ, b₁ = r * b₂)) ∧
    2 + 2 * s = 2 * (1 + s) ∧ s = (1 / 3 : ℚ) * (3 * s) ∧
    LinearIndependent ℚ ![1 + s, 1 - s] := by
  subst hs
  have D := disc2_eq s2 n2
  have h1 := D 1 0 0 1
  have h2 := D 1 1 2 2
  have h3 := D 1 1 1 (-1)
  have h4 := D 0 1 0 3
  have Z := disc2_zero s2 n2
  obtain ⟨B, -⟩ := sqrt_basis s2 n2
  have dim : Module.finrank ℚ ℚ⟮√(2 : ℝ)⟯ = 2 := by simpa using Module.finrank_eq_card_basis B
  have := Module.Finite.of_basis B
  have V3 : disc2 (1 + gen ℚ √(2 : ℝ)) (1 - gen ℚ √(2 : ℝ)) = 32 := by
    norm_num at h3
    simpa [sub_eq_add_neg] using h3
  refine ⟨⟨?_, ?_, V3, ?_⟩, fun b₁ b₂ => ⟨?_, Z b₁ b₂⟩, by ring, by push_cast; ring, ?_⟩
  · norm_num at h1; exact h1
  · norm_num at h2; exact h2
  · norm_num at h4; exact h4
  · have : (LinearIndependent ℚ ![b₁, b₂] ∧ Submodule.span ℚ (Set.range ![b₁, b₂]) = ⊤) ↔
        LinearIndependent ℚ ![b₁, b₂] :=
      ⟨And.left, fun h => ⟨h, h.span_eq_top_of_card_eq_finrank' (by simp [dim])⟩⟩
    rw [this, independent_iff, not_not, Z]
  · rw [independent_iff, ← Z, V3]; norm_num

/-! ### The square of an index -/

/-- An integer `d` with `2160 = f² d` exists for `f = 2` (it is `540`) and for `f = 12` (it is `15`), and
not for `5`, `8` and `9`. For any natural number `f` it exists exactly if `f` divides `12`. In every
number field with a basis of whole numbers of the discriminant `2160` the index satisfies the formula,
and so it divides `12`; and there is such a field with such a basis. -/
theorem possible_indices :
    ((2160 : ℤ) = 2 ^ 4 * 3 ^ 3 * 5) ∧
    ((2160 : ℤ) = 2 ^ 2 * 540 ∧ (¬ ∃ d : ℤ, 2160 = 5 ^ 2 * d) ∧ (¬ ∃ d : ℤ, 2160 = 8 ^ 2 * d) ∧
      (¬ ∃ d : ℤ, 2160 = 9 ^ 2 * d) ∧ (2160 : ℤ) = 12 ^ 2 * 15) ∧
    (∀ f : ℕ, (∃ d : ℤ, 2160 = (f : ℤ) ^ 2 * d) ↔ f ∣ 12) ∧
    (∀ (K : Type*) [Field K] [NumberField K] (n : ℕ), Module.finrank ℚ K = n →
      ∀ b : Fin n → K, IsBasis b → (∀ i, IsIntegral ℤ (b i)) → disc b = 2160 →
        (∃ d : ℤ, (2160 : ℤ) = ((combos b).relIndex (wholes K) : ℤ) ^ 2 * d) ∧
        (combos b).relIndex (wholes K) ∣ 12) ∧
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (b : Fin 2 → K), Module.finrank ℚ K = 2 ∧
      IsBasis b ∧ (∀ i, IsIntegral ℤ (b i)) ∧ disc b = 2160 := by
  have all : ∀ f : ℕ, (∃ d : ℤ, 2160 = (f : ℤ) ^ 2 * d) ↔ f ∣ 12 := by
    intro f
    constructor
    · rintro ⟨d, hd⟩
      have h : f ^ 2 ∣ 2160 := by exact_mod_cast Dvd.intro _ hd.symm
      have : f ≤ 46 := by have := Nat.le_of_dvd (by norm_num) h; nlinarith
      interval_cases f <;> revert h <;> decide
    · rintro ⟨k, hk⟩
      have hk : (12 : ℤ) = f * k := by exact_mod_cast hk
      exact ⟨15 * k ^ 2, by linear_combination 15 * (12 + (f : ℤ) * k) * hk⟩
  refine ⟨by norm_num, ⟨by norm_num, by omega, by omega, by omega, by norm_num⟩, all, ?_, ?_⟩
  · intro K _ _ n hn b hb hi hd
    have h := (index hn hb hi).2.2.1
    have : ∃ d : ℤ, (2160 : ℤ) = ((combos b).relIndex (wholes K) : ℤ) ^ 2 * d :=
      ⟨fieldDisc K, by rw [hd] at h; exact_mod_cast h⟩
    exact ⟨this, (all _).mp this⟩
  · have no : ¬ IsSquare (540 : ℤ) := by
      rintro ⟨r, hr⟩
      have h1 : r < 24 := by nlinarith
      have h2 : -24 < r := by nlinarith
      interval_cases r <;> omega
    have : Fact (¬ IsSquare (540 : ℤ)) := ⟨no⟩
    have hd := (Arche.Lessons.First.W8Whole.QuadraticDiscriminant.two_bases 540).1
    have deg : Module.finrank ℚ (Arche.Lessons.QuadraticIdeals.Integers.K 540) = 2 :=
      QuadraticAlgebra.finrank_eq_two _ _
    obtain ⟨σ⟩ := exists_images deg
    refine ⟨Arche.Lessons.QuadraticIdeals.Integers.K 540, inferInstance, inferInstance, _, deg,
      (trace_form deg σ _).1.mp (by rw [hd]; norm_num), fun i => ?_, by rw [hd]; norm_num⟩
    fin_cases i
    · exact isIntegral_one
    · refine IsIntegral.of_pow two_pos ?_
      change IsIntegral ℤ (Arche.Lessons.First.W8Whole.QuadraticDiscriminant.root 540 ^ 2)
      rw [Arche.Lessons.First.W8Whole.QuadraticDiscriminant.root_sq]
      exact isIntegral_algebraMap (x := (540 : ℤ))

/-- Let `ω` be a basis of a number field of degree 3 with the discriminant `D`. If `ω₁` is replaced by
`ω₁/2 + ω₂ + ω₃/3`, the discriminant is `D/4`, and this is none of `D/2`, `D/36`, `D/9`. The new list is
again a basis. The matrix that writes the new list in terms of the old one has the determinant `1/2`.
With any rational coordinates `y₁, y₂, y₃` the factor is `y₁²`, so `y₂` and `y₃` do not matter. -/
theorem new_member {K : Type*} [Field K] [NumberField K] (hn : Module.finrank ℚ K = 3)
    (ω : Fin 3 → K) (hω : IsBasis ω) (C : Matrix (Fin 3) (Fin 3) ℚ)
    (hC : C = !![1 / 2, 0, 0; 1, 1, 0; 1 / 3, 0, 1]) (new : Fin 3 → K)
    (hnew : new = ![(1 / 2 : ℚ) • ω 0 + ω 1 + (1 / 3 : ℚ) • ω 2, ω 1, ω 2]) :
    disc new = 1 / 4 * disc ω ∧
    disc new ≠ 1 / 2 * disc ω ∧ disc new ≠ 1 / 36 * disc ω ∧ disc new ≠ 1 / 9 * disc ω ∧
    IsBasis new ∧
    (∀ j, new j = ∑ i, C i j • ω i) ∧ C.det = 1 / 2 ∧ disc new = C.det ^ 2 * disc ω ∧
    ∀ y : Fin 3 → ℚ, disc ![y 0 • ω 0 + y 1 • ω 1 + y 2 • ω 2, ω 1, ω 2] = y 0 ^ 2 * disc ω := by
  have gen3 (y : Fin 3 → ℚ) :
      disc ![y 0 • ω 0 + y 1 • ω 1 + y 2 • ω 2, ω 1, ω 2] = y 0 ^ 2 * disc ω := by
    rw [← disc_exchange ω y 0]
    congr 1
    funext i
    fin_cases i <;> simp [Fin.sum_univ_three]
  have hd : disc new = 1 / 4 * disc ω := by
    have := gen3 ![1 / 2, 1, 1 / 3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_smul] at this
    rw [hnew, this]; norm_num
  have h0 := disc_ne_zero hω
  have hdet : C.det = 1 / 2 := by rw [hC, Matrix.det_fin_three]; simp
  obtain ⟨σ⟩ := exists_images hn
  have ne (c : ℚ) (hc : c ≠ 1 / 4) : disc new ≠ c * disc ω := by
    rw [hd]; exact fun h => hc (mul_right_cancel₀ h0 h).symm
  refine ⟨hd, ne _ (by norm_num), ne _ (by norm_num), ne _ (by norm_num),
    (trace_form hn σ new).1.mp (by rw [hd]; exact mul_ne_zero (by norm_num) h0), ?_, hdet,
    by rw [hd, hdet]; norm_num, gen3⟩
  intro j
  rw [hnew, hC]
  fin_cases j <;> simp [Fin.sum_univ_three]

/-! ### From the polynomial alone -/

/-- The discriminant of `1, θ, θ²` for a root `θ` of a polynomial of degree 3 is the discriminant of the
polynomial. -/
theorem disc_eq_discr {K : Type*} [Field K] [NumberField K] {θ : K}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (hn : Module.finrank ℚ K = 3) {f : ℤ[X]}
    (mon : f.Monic) (deg : f.natDegree = 3) (hm : minpoly ℚ θ = f.map (algebraMap ℤ ℚ)) :
    disc (powers θ) = f.discr := by
  obtain ⟨σ⟩ := exists_images hn
  have hp := (minpoly_eq_prod hn σ hθ).2
  have h3 : f.coeff 3 = 1 := deg ▸ mon.coeff_natDegree
  have ev (w : ℂ) : (f.coeff 0 : ℂ) + f.coeff 1 * w + f.coeff 2 * w ^ 2 + w ^ 3 =
      (w - σ 0 θ) * (w - σ 1 θ) * (w - σ 2 θ) := by
    have := congrArg (eval w) hp
    rw [hm, Polynomial.map_map, eval_map, eval₂_eq_sum_range, deg, Fin.prod_univ_three] at this
    simpa [Finset.sum_range_succ, h3] using this
  have e0 := ev 0
  have e1 := ev 1
  have e2 := ev (-1)
  have c0 : (f.coeff 0 : ℂ) = -(σ 0 θ * σ 1 θ * σ 2 θ) := by linear_combination e0
  have c2 : (f.coeff 2 : ℂ) = -(σ 0 θ + σ 1 θ + σ 2 θ) := by
    linear_combination (e1 + e2) / 2 - e0
  have c1 : (f.coeff 1 : ℂ) = σ 0 θ * σ 1 θ + (σ 0 θ + σ 1 θ) * σ 2 θ := by
    linear_combination (e1 - e2) / 2
  have : ((disc (powers θ) : ℚ) : ℂ) = ((f.discr : ℤ) : ℂ) := by
    rw [discr_of_degree_eq_three ((degree_eq_iff_natDegree_eq_of_pos (by norm_num)).mpr deg), h3]
    unfold powers
    rw [disc_powers σ θ, Fin.prod_univ_three, show Finset.Ioi (0 : Fin 3) = {1, 2} by decide,
      show Finset.Ioi (1 : Fin 3) = {2} by decide, show Finset.Ioi (2 : Fin 3) = ∅ by decide,
      Finset.prod_pair (by decide), Finset.prod_singleton, Finset.prod_empty]
    push_cast
    rw [c0, c1, c2]
    ring
  exact_mod_cast this

/-- The test of the drill: `f` is irreducible over `ℚ`, and no square of a prime divides its
discriminant. -/
def Applies (f : ℤ[X]) : Prop :=
  Irreducible (f.map (algebraMap ℤ ℚ)) ∧ ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 2 ∣ f.discr

/-- The rule that the question states, for every polynomial of degree 3. -/
theorem rule {K : Type*} [Field K] [NumberField K] {θ : K}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {f : ℤ[X]} (mon : f.Monic) (deg : f.natDegree = 3)
    (hf : Applies f) (root : aeval θ f = 0) : IsIntegralBasis (powers θ) := by
  obtain ⟨hm, hn, hb⟩ := generator hθ (mon.map (algebraMap ℤ ℚ)) hf.1
    (by rwa [aeval_map_algebraMap]) ((mon.natDegree_map _).trans deg)
  have hi : ∀ i, IsIntegral ℤ (powers θ i) := fun i => IsIntegral.pow ⟨f, mon, root⟩ _
  refine isIntegralBasis_of_eq hb ((index hn hb hi).2.2.2.2.1 ?_)
  rintro p hp ⟨z, hz⟩
  change disc (powers θ) = _ at hz
  rw [disc_eq_discr hθ hn mon deg hm] at hz
  exact hf.2 p hp ⟨z, by exact_mod_cast hz⟩

/-- `X³ + pX + q`. -/
noncomputable def cubic (p q : ℤ) : ℤ[X] := X ^ 3 + C p * X + C q

theorem cubic_natDegree (p q : ℤ) : (cubic p q).natDegree = 3 := by unfold cubic; compute_degree!

theorem cubic_monic (p q : ℤ) : (cubic p q).Monic := by unfold cubic; monicity!

theorem cubic_aeval (p q : ℤ) (r : ℚ) : aeval r (cubic p q) = r ^ 3 + p * r + q := by
  simp [cubic]

/-- The formula for the discriminant. -/
theorem cubic_discr (p q : ℤ) : (cubic p q).discr = -4 * p ^ 3 - 27 * q ^ 2 := by
  rw [discr_of_degree_eq_three
    ((degree_eq_iff_natDegree_eq_of_pos (by norm_num)).mpr (cubic_natDegree p q))]
  have c0 : (cubic p q).coeff 0 = q := by
    simp only [cubic, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]; norm_num
  have c1 : (cubic p q).coeff 1 = p := by
    simp only [cubic, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]; norm_num
  have c2 : (cubic p q).coeff 2 = 0 := by
    simp only [cubic, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]; norm_num
  have c3 : (cubic p q).coeff 3 = 1 := by
    simp only [cubic, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]; norm_num
  rw [c0, c1, c2, c3]
  ring

theorem cubic_irreducible {p q : ℤ} (no : ∀ r : ℚ, r ^ 3 + p * r + q ≠ 0) :
    Irreducible ((cubic p q).map (algebraMap ℤ ℚ)) := by
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ fun r hr => no r ?_
  · rw [(cubic_monic p q).natDegree_map, cubic_natDegree]; decide
  · simpa [cubic] using hr

/-- If `q = 1`, a rational root is `1` or `-1`. -/
theorem no_root {p : ℤ} (h1 : p ≠ -2) (h2 : p ≠ 0) (r : ℚ) : r ^ 3 + p * r + (1 : ℤ) ≠ 0 := by
  intro h
  obtain ⟨z, -, hz⟩ := root_integer p 1 h
  have : z * (-z ^ 2 - p) = 1 := by linear_combination -hz
  rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ this) with rfl | rfl <;> omega

/-- The numbers of a prime discriminant have no square of a prime as a divisor. -/
theorem no_square {q : ℕ} (hq : q.Prime) (p : ℕ) (hp : p.Prime) : ¬ (p : ℤ) ^ 2 ∣ -(q : ℤ) := by
  rw [dvd_neg]
  intro h
  have h : p ^ 2 ∣ q := by exact_mod_cast h
  have e : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp ((dvd_pow_self p two_ne_zero).trans h)
  subst e
  have := Nat.le_of_dvd hp.pos h
  nlinarith [hp.two_le]

/-- The rule holds: if a polynomial `f` of degree 3 with integer coefficients and leading coefficient 1
is irreducible over `ℚ` and no square of a prime divides its discriminant, then `1, θ, θ²` is an
integral basis of every field `ℚ(θ)` with a root `θ` of `f`. It applies to `X³ + X + 1` and
`X³ + 2X + 1`, and not to `X³ - X + 2` and `X³ - 2X + 1`. The discriminants are `-31`, `-104`, `-59` and
`5`; `4` divides `-104 = -2³ · 13`; the last polynomial has the root `1` and is not irreducible, although
no square of a prime divides `5`; the first and the third have no rational root; `31` and `59` are
prime. -/
theorem nothing_missing :
    (∀ (K : Type*) [Field K] [NumberField K] (θ : K), IntermediateField.adjoin ℚ {θ} = ⊤ →
      ∀ f : ℤ[X], f.natDegree = 3 → f.leadingCoeff = 1 → Applies f → aeval θ f = 0 →
        IsIntegralBasis (fun j : Fin 3 => θ ^ (j : ℕ))) ∧
    (∀ p q : ℤ, (cubic p q).discr = -4 * p ^ 3 - 27 * q ^ 2) ∧
    (Applies (cubic 1 1) ∧ ¬ Applies (cubic (-1) 2) ∧ Applies (cubic 2 1) ∧
      ¬ Applies (cubic (-2) 1)) ∧
    ((cubic 1 1).discr = -31 ∧ (cubic (-1) 2).discr = -104 ∧ (cubic 2 1).discr = -59 ∧
      (cubic (-2) 1).discr = 5) ∧
    ((-104 : ℤ) = -2 ^ 3 * 13 ∧ (4 : ℤ) ∣ -104) ∧
    (aeval (1 : ℚ) (cubic (-2) 1) = 0 ∧
      ¬ Irreducible ((cubic (-2) 1).map (algebraMap ℤ ℚ)) ∧
      ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 2 ∣ (cubic (-2) 1).discr) ∧
    (∀ r : ℚ, aeval r (cubic 1 1) ≠ 0 ∧ aeval r (cubic 2 1) ≠ 0) ∧
    Nat.Prime 31 ∧ Nat.Prime 59 := by
  have d1 : (cubic 1 1).discr = -31 := by rw [cubic_discr]; norm_num
  have d2 : (cubic (-1) 2).discr = -104 := by rw [cubic_discr]; norm_num
  have d3 : (cubic 2 1).discr = -59 := by rw [cubic_discr]; norm_num
  have d4 : (cubic (-2) 1).discr = 5 := by rw [cubic_discr]; norm_num
  have p31 : Nat.Prime 31 := by norm_num
  have p59 : Nat.Prime 59 := by norm_num
  have r1 : aeval (1 : ℚ) (cubic (-2) 1) = 0 := by rw [cubic_aeval]; norm_num
  have red : ¬ Irreducible ((cubic (-2) 1).map (algebraMap ℤ ℚ)) := by
    intro h
    have : natDegree _ = 1 := natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root h (x := 1)
      (by simpa only [IsRoot, eval_map_algebraMap] using r1))
    rw [(cubic_monic _ _).natDegree_map, cubic_natDegree] at this
    omega
  refine ⟨fun K _ _ θ hθ f deg mon hf hr => rule hθ mon deg hf hr, cubic_discr,
    ⟨⟨cubic_irreducible (no_root (by norm_num) (by norm_num)), ?_⟩, ?_,
      ⟨cubic_irreducible (no_root (by norm_num) (by norm_num)), ?_⟩, fun h => red h.1⟩,
    ⟨d1, d2, d3, d4⟩, ⟨by norm_num, by norm_num⟩, ⟨r1, red, ?_⟩, fun r => ⟨?_, ?_⟩, p31, p59⟩
  · rw [d1]; exact no_square p31
  · intro h
    refine h.2 2 Nat.prime_two ?_
    rw [d2]; norm_num
  · rw [d3]; exact no_square p59
  · rw [d4]
    intro p hp h
    exact no_square Nat.prime_five p hp ((dvd_neg).mpr h)
  · rw [cubic_aeval]; exact no_root (by norm_num) (by norm_num) r
  · rw [cubic_aeval]; exact no_root (by norm_num) (by norm_num) r

/-- `X³ - 4X + 1` has exactly three real roots and `X³ - X + 1` exactly one. The discriminants
`-4p³ - 27q²` are `229 > 0` and `-23 < 0`. For three different complex roots of a polynomial of degree 3
with real coefficients and leading coefficient 1, the product of the squares of the differences is a
real number, positive if all three roots are real and negative otherwise; and for `X³ + pX + q` this
product is `-4p³ - 27q²`. -/
theorem real_roots :
    {x : ℝ | x ^ 3 - 4 * x + 1 = 0}.ncard = 3 ∧ {x : ℝ | x ^ 3 - x + 1 = 0}.ncard = 1 ∧
    (-4 * (-4) ^ 3 - 27 * 1 ^ 2 = (256 - 27 : ℤ) ∧ (256 - 27 : ℤ) = 229 ∧ (229 : ℤ) > 0) ∧
    (-4 * (-1) ^ 3 - 27 * 1 ^ 2 = (4 - 27 : ℤ) ∧ (4 - 27 : ℤ) = -23 ∧ (-23 : ℤ) < 0) ∧
    (∀ f : ℝ[X], f.natDegree = 3 → f.leadingCoeff = 1 → ∀ x y z : ℂ, x ≠ y → x ≠ z → y ≠ z →
      aeval x f = 0 → aeval y f = 0 → aeval z f = 0 →
      ∃ r : ℝ, (x - y) ^ 2 * (x - z) ^ 2 * (y - z) ^ 2 = r ∧
        (0 < r ↔ x.im = 0 ∧ y.im = 0 ∧ z.im = 0) ∧
        (r < 0 ↔ ¬ (x.im = 0 ∧ y.im = 0 ∧ z.im = 0))) ∧
    (∀ p q x y z : ℂ, X ^ 3 + C p * X + C q = (X - C x) * (X - C y) * (X - C z) →
      (x - y) ^ 2 * (x - z) ^ 2 * (y - z) ^ 2 = -4 * p ^ 3 - 27 * q ^ 2) := by
  refine ⟨?_, ?_, by norm_num, by norm_num, fun f deg mon x y z a b c hx hy hz =>
    Developments.HaveWeFoundAll.Claim4.sign mon deg a b c hx hy hz,
    Developments.HaveWeFoundAll.Claim4.formulas.1⟩
  · have cont (S : Set ℝ) : ContinuousOn (fun x : ℝ => x ^ 3 - 4 * x + 1) S := by fun_prop
    obtain ⟨a, ⟨a1, a2⟩, ha⟩ : (0 : ℝ) ∈ (fun x : ℝ => x ^ 3 - 4 * x + 1) '' Set.Icc (-3) (-2) :=
      intermediate_value_Icc (by norm_num) (cont _) ⟨by norm_num, by norm_num⟩
    obtain ⟨b, ⟨b1, b2⟩, hb⟩ : (0 : ℝ) ∈ (fun x : ℝ => x ^ 3 - 4 * x + 1) '' Set.Icc 0 1 :=
      intermediate_value_Icc' (by norm_num) (cont _) ⟨by norm_num, by norm_num⟩
    obtain ⟨c, ⟨c1, c2⟩, hc⟩ : (0 : ℝ) ∈ (fun x : ℝ => x ^ 3 - 4 * x + 1) '' Set.Icc 1 2 :=
      intermediate_value_Icc (by norm_num) (cont _) ⟨by norm_num, by norm_num⟩
    have ha : a ^ 3 - 4 * a + 1 = 0 := ha
    have hb : b ^ 3 - 4 * b + 1 = 0 := hb
    have hc : c ^ 3 - 4 * c + 1 = 0 := hc
    have b3 : b ≠ 1 := by rintro rfl; norm_num at hb
    have hab : a ≠ b := by intro h; linarith
    have hac : a ≠ c := by intro h; linarith
    have hbc : b ≠ c := by intro h; exact b3 (by linarith)
    have q1 : a ^ 2 + a * b + b ^ 2 = 4 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr hab); linear_combination ha - hb
    have q2 : a ^ 2 + a * c + c ^ 2 = 4 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr hac); linear_combination ha - hc
    have sum : a + b + c = 0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr hbc); linear_combination q1 - q2
    refine Set.ncard_eq_three.mpr ⟨a, b, c, hab, hac, hbc, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      have : (x - a) * ((x - b) * (x - c)) = 0 := by
        obtain rfl : c = -a - b := by linarith
        linear_combination hx - ha + (a - x) * q1
      rcases mul_eq_zero.mp this with h | h
      · exact .inl (sub_eq_zero.mp h)
      · rcases mul_eq_zero.mp h with h | h
        · exact .inr (.inl (sub_eq_zero.mp h))
        · exact .inr (.inr (sub_eq_zero.mp h))
    · rintro (rfl | rfl | rfl) <;> assumption
  · obtain ⟨x, hx, uniq⟩ := Developments.HaveWeFoundAll.Claim4.one_root
    have hx : x ^ 3 - x - 1 = 0 := hx
    refine Set.ncard_eq_one.mpr ⟨-x, ?_⟩
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hy
      have := uniq (-y) (by linear_combination -hy)
      linarith
    · rintro rfl
      linear_combination -hx

/-! ### A finite search -/

/-- A number of degree 2 is whole exactly if its trace and its norm are integers. -/
theorem degree_two (z : ℂ) (hz : (minpoly ℚ z).natDegree = 2) :
    IsIntegral ℤ z ↔ (∃ u : ℤ, Algebra.trace ℚ ℚ⟮z⟯ (gen ℚ z) = u) ∧
      ∃ v : ℤ, Algebra.norm ℚ (gen ℚ z) = v := by
  have hi : IsIntegral ℚ z := by
    by_contra h
    rw [minpoly.eq_zero h] at hz
    simp at hz
  have hN : Algebra.norm ℚ (gen ℚ z) = (minpoly ℚ z).coeff 0 := by
    have := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (adjoin.powerBasis hi)
    rw [adjoin.powerBasis_gen, minpoly_gen, adjoin.powerBasis_dim, hz] at this
    simpa using this
  have hT : Algebra.trace ℚ ℚ⟮z⟯ (gen ℚ z) = -(minpoly ℚ z).coeff 1 := by
    have := PowerBasis.trace_gen_eq_nextCoeff_minpoly (adjoin.powerBasis hi)
    rw [adjoin.powerBasis_gen, minpoly_gen, nextCoeff_of_natDegree_pos (by rw [hz]; norm_num),
      hz] at this
    exact this
  refine quad_whole ?_ ?_
  · have h := minpoly.aeval ℚ z
    have h2 : (minpoly ℚ z).coeff 2 = 1 := hz ▸ (minpoly.monic hi).coeff_natDegree
    rw [aeval_eq_sum_range, hz] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h2, Rat.smul_def] at h
    rw [hN, hT]
    push_cast at h ⊢
    linear_combination h
  · rintro r rfl
    have : minpoly ℚ (r : ℂ) = X - C r := by
      rw [← eq_ratCast (algebraMap ℚ ℂ), minpoly.eq_X_sub_C]
    rw [this, natDegree_X_sub_C] at hz
    omega

/-- Of the five numbers exactly the third and the fourth are whole. A rational number is whole exactly
if it is an integer; a number of degree 2 is whole exactly if its trace and its norm (in the field that
it generates) are integers. The norms in `ℚ(√13)` are `1/4`, `-13/4`, `-3`, `-1`, `-9/4`, the traces of
the third and the fourth number are `1` and `3`, and the square of the second is `13/4`. -/
theorem halves (s : ℚ⟮√(13 : ℝ)⟯) (hs : s = gen ℚ √(13 : ℝ)) :
    (¬ IsIntegral ℤ (1 / 2 : ℂ) ∧ ¬ IsIntegral ℤ ((√13 : ℝ) / 2 : ℂ) ∧
      IsIntegral ℤ ((1 + (√13 : ℝ)) / 2 : ℂ) ∧ IsIntegral ℤ ((3 + (√13 : ℝ)) / 2 : ℂ) ∧
      ¬ IsIntegral ℤ ((2 + (√13 : ℝ)) / 2 : ℂ)) ∧
    (∀ r : ℚ, IsIntegral ℤ (r : ℂ) ↔ ∃ n : ℤ, r = n) ∧
    (∀ z : ℂ, (minpoly ℚ z).natDegree = 2 →
      (IsIntegral ℤ z ↔ (∃ u : ℤ, Algebra.trace ℚ ℚ⟮z⟯ (gen ℚ z) = u) ∧
        ∃ v : ℤ, Algebra.norm ℚ (gen ℚ z) = v)) ∧
    ((s : ℝ) = √13 ∧ Algebra.norm ℚ (1 / 2 : ℚ⟮√(13 : ℝ)⟯) = 1 / 4 ∧
      Algebra.norm ℚ (s / 2) = -13 / 4 ∧
      Algebra.norm ℚ ((1 + s) / 2) = (1 - 13) / 4 ∧ ((1 - 13) / 4 : ℚ) = -3 ∧
      Algebra.norm ℚ ((3 + s) / 2) = (9 - 13) / 4 ∧ ((9 - 13) / 4 : ℚ) = -1 ∧
      Algebra.norm ℚ ((2 + s) / 2) = (4 - 13) / 4 ∧ ((4 - 13) / 4 : ℚ) = -9 / 4) ∧
    (Algebra.trace ℚ ℚ⟮√(13 : ℝ)⟯ ((1 + s) / 2) = 1 ∧
      Algebra.trace ℚ ℚ⟮√(13 : ℝ)⟯ ((3 + s) / 2) = 3) ∧
    (√(13 : ℝ) / 2) ^ 2 = 13 / 4 := by
  have h13 : ((√13 : ℝ) : ℂ) ^ 2 = 13 := by exact_mod_cast sq_root (d := 13) (by norm_num)
  have Q {z : ℂ} {x : ℚ} (hz : z = x + (1 / 2 : ℚ) * ((√13 : ℝ) : ℂ)) :
      IsIntegral ℤ z ↔ (∃ u : ℤ, 2 * x = u) ∧ ∃ n : ℤ, x ^ 2 - 13 / 4 = n := by
    refine quad_whole ?_ fun r => ?_
    · rw [hz]; push_cast; linear_combination h13 / 4
    · rw [hz]; exact not_rat i13 x (by norm_num) r
  have N {α : ℚ⟮√(13 : ℝ)⟯} (x y : ℚ) (h : α = x + y * s) :
      Algebra.norm ℚ α = x ^ 2 - 13 * y ^ 2 ∧ Algebra.trace ℚ ℚ⟮√(13 : ℝ)⟯ α = 2 * x := by
    rw [h, hs]; exact quad_norm s13 n13 x y
  have m1 := N (α := 1 / 2) (1 / 2) 0 (by push_cast; ring)
  have m2 := N (α := s / 2) 0 (1 / 2) (by push_cast; ring)
  have m3 := N (α := (1 + s) / 2) (1 / 2) (1 / 2) (by push_cast; ring)
  have m4 := N (α := (3 + s) / 2) (3 / 2) (1 / 2) (by push_cast; ring)
  have m5 := N (α := (2 + s) / 2) 1 (1 / 2) (by push_cast; ring)
  have notint {x : ℚ} (hx : x.den ≠ 1) : ¬ ∃ n : ℤ, x = n := by
    rintro ⟨n, rfl⟩; exact hx (Rat.den_intCast n)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, whole_rat, degree_two, ⟨by rw [hs]; rfl, m1.1.trans (by norm_num),
    m2.1.trans (by norm_num), m3.1.trans (by norm_num), by norm_num, m4.1.trans (by norm_num),
    by norm_num, m5.1.trans (by norm_num), by norm_num⟩, ⟨m3.2.trans (by norm_num),
    m4.2.trans (by norm_num)⟩, ?_⟩
  · have := whole_rat (1 / 2)
    push_cast at this
    rw [this]
    exact notint (by norm_num)
  · rw [Q (x := 0) (by push_cast; ring)]
    exact fun h => notint (by norm_num) h.2
  · rw [Q (x := 1 / 2) (by push_cast; ring)]
    exact ⟨⟨1, by norm_num⟩, -3, by norm_num⟩
  · rw [Q (x := 3 / 2) (by push_cast; ring)]
    exact ⟨⟨3, by norm_num⟩, -1, by norm_num⟩
  · rw [Q (x := 1) (by push_cast; ring)]
    exact fun h => notint (by norm_num) h.2
  · rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- Let `b₁, …, bₙ` be a basis of a number field and `p` a prime. There are `pⁿ` lists of numerators in
`{0, …, p - 1}`, different lists give different numbers `(a₁b₁ + ⋯ + aₙbₙ)/p`, and exactly `pⁿ - 1`
numbers come from lists that are not all `0`: `26` for `n = 3`, `p = 3` and `24` for `n = 2`, `p = 5`. -/
theorem how_many_candidates {K : Type*} [Field K] [NumberField K] {n p : ℕ} (hp : p.Prime)
    (b : Fin n → K) (hb : IsBasis b) (candidates : Set K)
    (hc : candidates = {α | ∃ a : Fin n → ℕ, (∀ i, a i ∈ Finset.range p) ∧ (∃ i, a i ≠ 0) ∧
      α = (∑ i, (a i : K) * b i) / p}) :
    (n = 3 → p = 3 → candidates.ncard = 26) ∧ (n = 2 → p = 5 → candidates.ncard = 24) ∧
    candidates.ncard = p ^ n - 1 ∧ {a : Fin n → ℕ | ∀ i, a i ∈ Finset.range p}.ncard = p ^ n ∧
    (∀ a a' : Fin n → ℕ,
      (∑ i, (a i : K) * b i) / p = (∑ i, (a' i : K) * b i) / p → a = a') ∧
    3 ^ 3 - 1 = 26 ∧ 5 ^ 2 - 1 = 24 := by
  have p0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have inj : ∀ a a' : Fin n → ℕ,
      (∑ i, (a i : K) * b i) / p = (∑ i, (a' i : K) * b i) / p → a = a' := by
    intro a a' h
    have h := (div_left_inj₀ p0).mp h
    have := Fintype.linearIndependent_iff.mp hb.1 (fun i => (a i : ℚ) - a' i) (by
      simp only [Rat.smul_def]
      push_cast
      simp only [sub_mul, Finset.sum_sub_distrib, h, sub_self])
    funext i
    exact_mod_cast sub_eq_zero.mp (this i)
  have lists : {a : Fin n → ℕ | ∀ i, a i ∈ Finset.range p} =
      (Fintype.piFinset fun _ : Fin n => Finset.range p : Finset (Fin n → ℕ)) := by
    ext a; simp
  have card : {a : Fin n → ℕ | ∀ i, a i ∈ Finset.range p}.ncard = p ^ n := by
    rw [lists, Set.ncard_coe_finset, Fintype.card_piFinset]; simp
  have img : candidates = (fun a : Fin n → ℕ => (∑ i, (a i : K) * b i) / p) ''
      ({a : Fin n → ℕ | ∀ i, a i ∈ Finset.range p} \ {0}) := by
    rw [hc]
    ext α
    constructor
    · rintro ⟨a, h1, ⟨i, hi⟩, rfl⟩
      exact ⟨a, ⟨h1, fun h0 => hi (congrFun h0 i)⟩, rfl⟩
    · rintro ⟨a, ⟨h1, h0⟩, rfl⟩
      exact ⟨a, h1, Function.ne_iff.mp h0, rfl⟩
  have main : candidates.ncard = p ^ n - 1 := by
    rw [img, Set.ncard_image_of_injective _ fun a a' h => inj a a' h,
      Set.ncard_sdiff_singleton_of_mem (by simp [hp.pos]), card]
  exact ⟨by rintro rfl rfl; exact main, by rintro rfl rfl; exact main, main, card, inj, by norm_num,
    by norm_num⟩

end Arche.Drills.Items.HaveWeFoundAll
