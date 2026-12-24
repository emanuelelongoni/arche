import Mathlib.Analysis.Convex.Side
import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.PointsWithoutOrigin

/-!
Certificates for the drills of
`library/drills/dev.grp.actions.torsor.points-without-origin.yaml`.

`P` is an affine space for the real vector space `V` of shifts (`AddTorsor V P`). Mathlib writes
`Q -ᵥ P` for the shift from `P` to `Q`, and `v +ᵥ P` for the point to which the shift `v` takes `P`.
A person with the origin `O` computes `l₁P₁ + ⋯ + lₙPₙ` as the point
`O + l₁(P₁ - O) + ⋯ + lₙ(Pₙ - O)`. This is `comb O l p`, and `combShift O l p` is the same without the
first `O`. A result is "the same for everybody" if it does not depend on `O`.
-/

section Combinations

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

/-- The shift `l₁(P₁ - O) + ⋯ + lₙ(Pₙ - O)` that a person with the origin `O` finds. -/
def combShift {n : ℕ} (O : P) (l : Fin n → ℝ) (p : Fin n → P) : V :=
  ∑ i, l i • (p i -ᵥ O)

/-- The point `O + l₁(P₁ - O) + ⋯ + lₙ(Pₙ - O)` that a person with the origin `O` finds. -/
def comb {n : ℕ} (O : P) (l : Fin n → ℝ) (p : Fin n → P) : P :=
  combShift O l p +ᵥ O

/-- Two people find shifts that differ by the sum of the weights times the shift between their
origins. -/
theorem combShift_sub {n : ℕ} (O O' : P) (l : Fin n → ℝ) (p : Fin n → P) :
    combShift O' l p - combShift O l p = -((∑ i, l i) • (O' -ᵥ O)) := by
  simp only [combShift, ← Finset.sum_sub_distrib, ← smul_sub, vsub_sub_vsub_cancel_left,
    ← Finset.sum_smul]
  rw [← smul_neg, neg_vsub_eq_vsub_rev]

/-- The calculation in the reading: two people find points that differ by `(1 - (l₁ + ⋯ + lₙ))` times
the shift between their origins. -/
theorem comb_vsub_comb {n : ℕ} (O O' : P) (l : Fin n → ℝ) (p : Fin n → P) :
    comb O' l p -ᵥ comb O l p = (1 - ∑ i, l i) • (O' -ᵥ O) := by
  have h := combShift_sub O O' l p
  rw [comb, comb, vadd_vsub_vadd_comm, h, sub_smul, one_smul]
  abel

/-- With the sum of weights `1` everybody finds the same point. -/
theorem comb_same {n : ℕ} {l : Fin n → ℝ} (h : ∑ i, l i = 1) (p : Fin n → P) (O O' : P) :
    comb O l p = comb O' l p := by
  rw [← vsub_eq_zero_iff_eq, comb_vsub_comb, h, sub_self, zero_smul]

/-- With another sum any two people with different origins find different points. -/
theorem comb_ne {n : ℕ} {l : Fin n → ℝ} (h : ∑ i, l i ≠ 1) (p : Fin n → P) {O O' : P}
    (hO : O ≠ O') : comb O l p ≠ comb O' l p := by
  rw [← vsub_ne_zero, comb_vsub_comb]
  exact smul_ne_zero (sub_ne_zero.2 h.symm) (vsub_ne_zero.2 hO)

end Combinations

/-- A map between affine spaces is affine, or respects averages, if
`f(l₁P₁ + ⋯ + lₙPₙ) = l₁f(P₁) + ⋯ + lₙf(Pₙ)` for all points and all weights with the sum `1`, whatever
origins `O` and `O'` are used to compute the two sides. -/
def RespectsAverages {V P W Q : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    [AddCommGroup W] [Module ℝ W] [AddTorsor W Q] (f : P → Q) : Prop :=
  ∀ (n : ℕ) (l : Fin n → ℝ) (p : Fin n → P), ∑ i, l i = 1 →
    ∀ (O : P) (O' : Q), f (comb O l p) = comb O' l (fun i => f (p i))

/-! ### Two scales -/

/-- The number in Fahrenheit for the number `c` in Celsius. -/
noncomputable def toF (c : ℝ) : ℝ := 9 / 5 * c + 32

/-- Drill `dev.grp.actions.torsor.points-without-origin/mean-in-both`. `5` and `25` degrees Celsius are
`41` and `77` in Fahrenheit, with the mean `59`. The mean in Celsius is `15`, which is `59` in
Fahrenheit. The added `32` appears twice in the sum and once in the mean, and so for any two
temperatures the mean may be taken in either scale. -/
theorem mean_in_both :
    (toF 5 = 41 ∧ toF 25 = 77 ∧ (toF 5 + toF 25) / 2 = 59 ∧ toF ((5 + 25) / 2) = 59) ∧
    ((9 / 5 * 5 : ℝ) = 9 ∧ (9 / 5 * 25 : ℝ) = 45 ∧ ((5 + 25) / 2 : ℝ) = 15 ∧
      (9 / 5 * 15 : ℝ) = 27) ∧
    (∀ x y, toF x + toF y = 9 / 5 * (x + y) + 2 * 32) ∧
    (∀ x y, (toF x + toF y) / 2 = toF ((x + y) / 2)) := by
  unfold toF
  refine ⟨by norm_num, by norm_num, fun x y => by ring, fun x y => by ring⟩

/-- Drill `dev.grp.actions.torsor.points-without-origin/which-agree`. The variables are numbers in
Celsius. Options 1 and 2 are true in Celsius exactly when they are true in Fahrenheit, for all
temperatures: "the rise from `y` to `z` is twice the rise from `x` to `y`", and "`y` is the mean of `x`
and `z`". Option 0, "`y` is twice `x`", is true in Celsius and false in Fahrenheit for `10` and `20`
degrees Celsius; option 3, "the sum is `0`", for three days with `0` degrees Celsius. A difference is
multiplied by `9/5`, so a rise is a rise in both scales; and `x` is the mean of `y` and `z` exactly
when `z - x = x - y`. -/
theorem which_agree :
    (¬ (∀ x y : ℝ, y = 2 * x ↔ toF y = 2 * toF x) ∧
      (∀ x y z : ℝ, z - y = 2 * (y - x) ↔ toF z - toF y = 2 * (toF y - toF x)) ∧
      (∀ x y z : ℝ, y = (x + z) / 2 ↔ toF y = (toF x + toF z) / 2) ∧
      ¬ (∀ x y z : ℝ, x + y + z = 0 ↔ toF x + toF y + toF z = 0)) ∧
    (((20 : ℝ) = 2 * 10 ∧ toF 20 ≠ 2 * toF 10) ∧
      ((0 : ℝ) + 0 + 0 = 0 ∧ toF 0 + toF 0 + toF 0 ≠ 0)) ∧
    (∀ x y, toF y - toF x = 9 / 5 * (y - x)) ∧
    (∀ x y, 0 < y - x ↔ 0 < toF y - toF x) ∧
    (∀ x y z : ℝ, x = 1 / 2 * (y + z) ↔ z - x = x - y) := by
  have h0 : (20 : ℝ) = 2 * 10 ∧ toF 20 ≠ 2 * toF 10 := by unfold toF; norm_num
  have h3 : (0 : ℝ) + 0 + 0 = 0 ∧ toF 0 + toF 0 + toF 0 ≠ 0 := by unfold toF; norm_num
  refine ⟨⟨fun h => h0.2 ((h _ _).1 h0.1), ?_, ?_, fun h => h3.2 ((h _ _ _).1 h3.1)⟩,
    ⟨h0, h3⟩, ?_, ?_, ?_⟩
  · intro x y z; unfold toF; constructor <;> intro h <;> linarith
  · intro x y z; unfold toF; constructor <;> intro h <;> linarith
  · intro x y; unfold toF; ring
  · intro x y; unfold toF; constructor <;> intro h <;> linarith
  · intro x y z; constructor <;> intro h <;> linarith

/-! ### Point, shift or neither? -/

/-- Drill `dev.grp.actions.torsor.points-without-origin/which-points`, for points of any real affine
space, in particular of a plane.
Options 0 and 1: `½A + ½B` and `3A - 2B` are the same point for every origin.
Option 2: computed as a point, `A + B - 2C` is different for any two different origins; but the shift
is the same for every origin, namely `(A - C) + (B - C)`.
Option 3: `A + B + C` is different for any two different origins, as a point and as a shift; divided
by `3` it is the same point for everybody.
The sums of the weights are `1`, `1`, `0`, `3`. The shift from `B` to `3A - 2B` is three times the shift
from `B` to `A`, and if `A ≠ B`, then `A` lies strictly between `B` and `3A - 2B`. -/
theorem which_points {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P] (A B C : P) :
    ((∀ O O' : P, comb O ![1 / 2, 1 / 2] ![A, B] = comb O' ![1 / 2, 1 / 2] ![A, B]) ∧
      (∀ O O' : P, comb O ![3, -2] ![A, B] = comb O' ![3, -2] ![A, B]) ∧
      (∀ O O' : P, O ≠ O' → comb O ![1, 1, -2] ![A, B, C] ≠ comb O' ![1, 1, -2] ![A, B, C]) ∧
      (∀ O O' : P, O ≠ O' → comb O ![1, 1, 1] ![A, B, C] ≠ comb O' ![1, 1, 1] ![A, B, C])) ∧
    (∀ O : P, combShift O ![1, 1, -2] ![A, B, C] = (A -ᵥ C) + (B -ᵥ C)) ∧
    (∀ O O' : P, O ≠ O' →
      combShift O ![1, 1, 1] ![A, B, C] ≠ combShift O' ![1, 1, 1] ![A, B, C]) ∧
    (∀ O O' : P, comb O ![1 / 3, 1 / 3, 1 / 3] ![A, B, C] =
      comb O' ![1 / 3, 1 / 3, 1 / 3] ![A, B, C]) ∧
    ((1 / 2 + 1 / 2 : ℝ) = 1 ∧ (3 + -2 : ℝ) = 1 ∧ (1 + 1 + -2 : ℝ) = 0 ∧ (1 + 1 + 1 : ℝ) = 3) ∧
    (∀ O : P, comb O ![3, -2] ![A, B] -ᵥ B = (3 : ℝ) • (A -ᵥ B) ∧
      (A ≠ B → Sbtw ℝ B A (comb O ![3, -2] ![A, B]))) := by
  have e : ∀ O : P, comb O ![3, -2] ![A, B] = (3 : ℝ) • (A -ᵥ B) +ᵥ B := by
    intro O
    rw [comb_same (by norm_num [Fin.sum_univ_succ]) _ O B]
    simp [comb, combShift, Fin.sum_univ_succ]
  refine ⟨⟨fun O O' => comb_same (by norm_num [Fin.sum_univ_succ]) _ _ _,
    fun O O' => comb_same (by norm_num [Fin.sum_univ_succ]) _ _ _,
    fun O O' h => comb_ne (by norm_num [Fin.sum_univ_succ]) _ h,
    fun O O' h => comb_ne (by norm_num [Fin.sum_univ_succ]) _ h⟩, fun O => ?_, fun O O' h => ?_,
    fun O O' => comb_same (by norm_num [Fin.sum_univ_succ]) _ _ _, by norm_num, fun O => ⟨?_, ?_⟩⟩
  · rw [← vsub_sub_vsub_cancel_right A C O, ← vsub_sub_vsub_cancel_right B C O]
    simp only [combShift, Fin.sum_univ_three, Matrix.cons_val]
    module
  · rw [ne_comm, ← sub_ne_zero, combShift_sub]
    refine neg_ne_zero.2 (smul_ne_zero (by norm_num [Fin.sum_univ_succ]) (vsub_ne_zero.2 h.symm))
  · rw [e, vadd_vsub]
  · intro hAB
    have hv : A -ᵥ B ≠ (0 : V) := vsub_ne_zero.2 hAB
    refine ⟨⟨1 / 3, by norm_num, ?_⟩, hAB, ?_⟩
    · rw [e, AffineMap.lineMap_apply, vadd_vsub, smul_smul]; norm_num
    · rw [e, ← vsub_ne_zero, vsub_vadd_eq_vsub_sub]
      have : A -ᵥ B - (3 : ℝ) • (A -ᵥ B) = (-2 : ℝ) • (A -ᵥ B) := by module
      rw [this]
      exact smul_ne_zero (by norm_num) hv

/-- The coordinates that Ben, whose origin is at Ann's `(1, 1)`, gives to the point with Ann's
coordinates `p`. -/
def ben (p : ℝ × ℝ) : ℝ × ℝ := p - (1, 1)

/-- Drill `dev.grp.actions.torsor.points-without-origin/two-people`. Ann finds
`A + B - C = (3, 6)`. Ben's coordinates of `A`, `B`, `C` are `(0, 1)`, `(4, 3)`, `(2, -1)`, and he
finds `(2, 5)`. This is his name for the point that Ann calls `(3, 6)`, and the two agree in this way
for any three points. -/
theorem two_people :
    let A : ℝ × ℝ := (1, 2)
    let B : ℝ × ℝ := (5, 4)
    let C : ℝ × ℝ := (3, 0)
    (A + B - C = (3, 6) ∧ ben A + ben B - ben C = (2, 5)) ∧
    (ben A = (0, 1) ∧ ben B = (4, 3) ∧ ben C = (2, -1)) ∧
    ben (3, 6) = (2, 5) ∧
    (∀ X Y Z : ℝ × ℝ, ben X + ben Y - ben Z = ben (X + Y - Z)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, fun X Y Z => by unfold ben; abel⟩ <;>
    norm_num [ben, Prod.ext_iff]

/-! ### Put masses together -/

/-- Drill `dev.grp.actions.torsor.points-without-origin/balance-point`. The balance point of masses is
the point `S` for which the masses times the shifts from `S` add up to `0`. For the masses `1` at `0`
and `2` at `6` it is `4` and nothing else; with the mass `3` at `12` added it is `8` and nothing else.
The mass `3` at `4` in place of the first two gives `8` as well. -/
theorem balance_point :
    ((∀ S : ℝ, 1 * (0 - S) + 2 * (6 - S) = 0 ↔ S = 4) ∧
      (∀ S : ℝ, 1 * (0 - S) + 2 * (6 - S) + 3 * (12 - S) = 0 ↔ S = 8)) ∧
    (∀ S : ℝ, 3 * (4 - S) + 3 * (12 - S) = 0 ↔ S = 8) ∧
    ((0 + 2 * 6) / 3 = (4 : ℝ) ∧ (4 + 12) / 2 = (8 : ℝ) ∧ (0 + 12 + 36) / 6 = (8 : ℝ)) := by
  refine ⟨⟨fun S => ?_, fun S => ?_⟩, fun S => ?_, by norm_num⟩ <;>
    constructor <;> intro h <;> linarith

/-- Drill `dev.grp.actions.torsor.points-without-origin/mean-of-means`. `M` is the midpoint of `A` and
`B`, and `N` the midpoint of `M` and `C`, in any real affine space.
Option 1: `¼A + ¼B + ½C` is `N`, for every origin.
Option 0: `⅓A + ⅓B + ⅓C` is `N` only if `C` is the midpoint of `A` and `B`, so never for a triangle. It is
the average of `M` with weight `⅔` and `C` with weight `⅓`.
Options 2 and 3: the weights add up to `3/2` and `3/4`, and any two different origins give different
points; so in a space with more than one point these are not `N` for everybody. -/
theorem mean_of_means {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P] (A B C : P) :
    let M := midpoint ℝ A B
    let N := midpoint ℝ M C
    ((∀ O : P, comb O ![1 / 3, 1 / 3, 1 / 3] ![A, B, C] = N ↔ C = M) ∧
      (∀ O : P, comb O ![1 / 4, 1 / 4, 1 / 2] ![A, B, C] = N) ∧
      (Nontrivial P → ¬ ∀ O : P, comb O ![1 / 2, 1 / 2, 1 / 2] ![A, B, C] = N) ∧
      (Nontrivial P → ¬ ∀ O : P, comb O ![1 / 4, 1 / 4, 1 / 4] ![A, B, C] = N)) ∧
    (AffineIndependent ℝ ![A, B, C] → C ≠ M) ∧
    (∀ O : P, comb O ![1 / 2, 1 / 2] ![M, C] = N ∧
      comb O ![2 / 3, 1 / 3] ![M, C] = comb O ![1 / 3, 1 / 3, 1 / 3] ![A, B, C]) ∧
    ((1 / 2 + 1 / 2 + 1 / 2 : ℝ) = 3 / 2 ∧ (1 / 4 + 1 / 4 + 1 / 4 : ℝ) = 3 / 4) ∧
    (∀ O O' : P, O ≠ O' →
      comb O ![1 / 2, 1 / 2, 1 / 2] ![A, B, C] ≠ comb O' ![1 / 2, 1 / 2, 1 / 2] ![A, B, C] ∧
      comb O ![1 / 4, 1 / 4, 1 / 4] ![A, B, C] ≠ comb O' ![1 / 4, 1 / 4, 1 / 4] ![A, B, C]) := by
  intro M N
  have hM : ∀ O : P, M -ᵥ O = (1 / 2 : ℝ) • (A -ᵥ O) + (1 / 2 : ℝ) • (B -ᵥ O) := by
    intro O
    have : M = midpoint ℝ ((A -ᵥ O) +ᵥ O) ((B -ᵥ O) +ᵥ O) := by simp [M]
    rw [this, midpoint, AffineMap.lineMap_apply, vadd_vadd, vadd_vsub, vadd_vsub_vadd_cancel_right]
    simp only [invOf_eq_inv]
    module
  have hN : ∀ O : P, N -ᵥ O =
      (1 / 4 : ℝ) • (A -ᵥ O) + (1 / 4 : ℝ) • (B -ᵥ O) + (1 / 2 : ℝ) • (C -ᵥ O) := by
    intro O
    have : N = midpoint ℝ ((M -ᵥ O) +ᵥ O) ((C -ᵥ O) +ᵥ O) := by simp [N]
    rw [this, midpoint, AffineMap.lineMap_apply, vadd_vadd, vadd_vsub, vadd_vsub_vadd_cancel_right,
      hM]
    simp only [invOf_eq_inv]
    module
  have key : ∀ (O X Y : P), X = Y ↔ X -ᵥ O = Y -ᵥ O := fun O X Y => vsub_left_cancel_iff.symm
  have ne2 : ∀ O O' : P, O ≠ O' →
      comb O ![1 / 2, 1 / 2, 1 / 2] ![A, B, C] ≠ comb O' ![1 / 2, 1 / 2, 1 / 2] ![A, B, C] :=
    fun O O' h => comb_ne (by norm_num [Fin.sum_univ_succ]) _ h
  have ne3 : ∀ O O' : P, O ≠ O' →
      comb O ![1 / 4, 1 / 4, 1 / 4] ![A, B, C] ≠ comb O' ![1 / 4, 1 / 4, 1 / 4] ![A, B, C] :=
    fun O O' h => comb_ne (by norm_num [Fin.sum_univ_succ]) _ h
  refine ⟨⟨fun O => ?_, fun O => ?_, ?_, ?_⟩, ?_, fun O => ⟨?_, ?_⟩, by norm_num,
    fun O O' h => ⟨ne2 O O' h, ne3 O O' h⟩⟩
  · rw [key O, hN, key O C, hM, comb, vadd_vsub]
    simp only [combShift, Fin.sum_univ_three, Matrix.cons_val]
    constructor <;> intro h
    · linear_combination (norm := module) (-6 : ℝ) • h
    · linear_combination (norm := module) (-1 / 6 : ℝ) • h
  · rw [key O, hN, comb, vadd_vsub]
    simp [combShift, Fin.sum_univ_three]
  · rintro ⟨O, O', h⟩ hN
    exact ne2 O O' h ((hN O).trans (hN O').symm)
  · rintro ⟨O, O', h⟩ hN
    exact ne3 O O' h ((hN O).trans (hN O').symm)
  · intro h hC
    have h' : ¬ Collinear ℝ {A, B, C} := affineIndependent_iff_not_collinear_set.1 h
    apply h'
    have := (wbtw_midpoint ℝ A B).collinear
    rw [hC, Set.pair_comm B]
    exact this
  · rw [key O, hN, comb, vadd_vsub]
    simp only [combShift, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hM]
    module
  · rw [key O, comb, comb, vadd_vsub, vadd_vsub]
    simp only [combShift, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.cons_val, hM]
    module

/-! ### Three weights -/

/-- Drill `dev.grp.actions.torsor.points-without-origin/find-triple`. For `A = (0, 0)`, `B = (4, 0)`,
`C = (0, 4)`, `P = (1, 2)` the only weights with the sum `1` and `P = aA + bB + cC` are `a = ¼`, `b = ¼`,
`c = ½`, so that `4a = 1`, `4b = 1`, `4c = 2`. Without the condition on the sum `b` and `c` are the same
and `a` may be any number. -/
theorem find_triple :
    let A : ℝ × ℝ := (0, 0)
    let B : ℝ × ℝ := (4, 0)
    let C : ℝ × ℝ := (0, 4)
    let P : ℝ × ℝ := (1, 2)
    (∀ a b c : ℝ, (P = a • A + b • B + c • C ∧ a + b + c = 1) ↔
      4 * a = 1 ∧ 4 * b = 1 ∧ 4 * c = 2) ∧
    (∀ a b c : ℝ, (4 * a = 1 ∧ 4 * b = 1 ∧ 4 * c = 2) ↔ a = 1 / 4 ∧ b = 1 / 4 ∧ c = 1 / 2) ∧
    (∀ a b c : ℝ, P = a • A + b • B + c • C ↔ 1 = 4 * b ∧ 2 = 4 * c) ∧
    (1 - 1 / 4 - 1 / 2 : ℝ) = 1 / 4 := by
  intro A B C P
  have h : ∀ a b c : ℝ, P = a • A + b • B + c • C ↔ 1 = 4 * b ∧ 2 = 4 * c := by
    intro a b c
    simp [A, B, C, P, Prod.ext_iff, mul_comm]
  refine ⟨fun a b c => ?_, fun a b c => ?_, h, by norm_num⟩
  · rw [h]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; refine ⟨?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨h1, h2, h3⟩; refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith
  · constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The weights tell where a point of the plane of a triangle `ABC` lies. If `a + b + c = 1`, then
`aA + bB + cC` is inside the triangle exactly when all three weights are positive, on the line `BC`
exactly when `a = 0`, strictly on the same side of it as `A` exactly when `a > 0`, and strictly on the
other side exactly when `a < 0`. -/
theorem signs {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P] (A B C : P)
    (h : AffineIndependent ℝ ![A, B, C]) (O : P) (a b c : ℝ) (habc : a + b + c = 1) :
    let X := comb O ![a, b, c] ![A, B, C]
    let triangle : Affine.Triangle ℝ P := ⟨![A, B, C], h⟩
    (X ∈ triangle.interior ↔ 0 < a ∧ 0 < b ∧ 0 < c) ∧
    (X ∈ line[ℝ, B, C] ↔ a = 0) ∧
    (line[ℝ, B, C].SSameSide A X ↔ 0 < a) ∧
    (line[ℝ, B, C].SOppSide A X ↔ a < 0) := by
  intro X triangle
  have hsum : ∑ i, ![a, b, c] i = 1 := by simpa [Fin.sum_univ_three] using habc
  have hA : A ∉ line[ℝ, B, C] := by
    intro hA
    apply affineIndependent_iff_not_collinear_set.1 h
    exact collinear_insert_of_mem_affineSpan_pair hA
  have hB : B ∈ line[ℝ, B, C] := left_mem_affineSpan_pair ℝ B C
  have hQ : c • (C -ᵥ B) +ᵥ B ∈ line[ℝ, B, C] :=
    AffineMap.lineMap_mem_affineSpan_pair c B C
  have hX : X = a • (A -ᵥ B) +ᵥ (c • (C -ᵥ B) +ᵥ B) := by
    simp only [X]
    rw [comb_same hsum _ O B, vadd_vadd]
    simp [comb, combShift, Fin.sum_univ_three]
  have pos : 0 < a → line[ℝ, B, C].SSameSide A X := fun ha => by
    rw [hX]; exact AffineSubspace.sSameSide_smul_vsub_vadd_right hA hB hQ ha
  have neg : a < 0 → line[ℝ, B, C].SOppSide A X := fun ha => by
    rw [hX]; exact AffineSubspace.sOppSide_smul_vsub_vadd_right hA hB hQ ha
  have zero : a = 0 → X ∈ line[ℝ, B, C] := fun ha => by
    rw [hX, ha, zero_smul, zero_vadd]; exact hQ
  refine ⟨?_, ⟨fun hx => ?_, zero⟩, ⟨fun hx => ?_, pos⟩, ⟨fun hx => ?_, neg⟩⟩
  · have hc : X = Finset.univ.affineCombination ℝ triangle.points ![a, b, c] := by
      rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hsum O,
        Finset.weightedVSubOfPoint_apply]
      rfl
    rw [hc, Affine.Simplex.affineCombination_mem_interior_iff hsum]
    simp only [Fin.forall_fin_succ, Set.mem_Ioo]
    simp
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1.1, h2.1, h3.1⟩
    · rintro ⟨h1, h2, h3⟩; refine ⟨⟨h1, ?_⟩, ⟨h2, ?_⟩, h3, ?_⟩ <;> linarith
  · rcases lt_trichotomy a 0 with ha | ha | ha
    · exact absurd hx (neg ha).2.2
    · exact ha
    · exact absurd hx (pos ha).2.2
  · rcases lt_trichotomy a 0 with ha | ha | ha
    · exact absurd hx (neg ha).not_sSameSide
    · exact absurd (zero ha) hx.2.2
    · exact ha
  · rcases lt_trichotomy a 0 with ha | ha | ha
    · exact ha
    · exact absurd (zero ha) hx.2.2
    · exact absurd hx (pos ha).not_sOppSide

/-- Drill `dev.grp.actions.torsor.points-without-origin/where-is-it`. For every triangle `ABC` whose
corners are not on one line, in a plane or any real affine space, and every origin, the point
`D = -A + B + C` is not inside the triangle (option 0), not on the line `BC` (option 1), strictly on the
other side of this line from `A` (option 2), and not on the same side as `A` (option 3). It is the same
for every origin. `ABDC` is a parallelogram: the shift from `C` to `D` is that from `A` to `B`, and the
shift from `B` to `D` is that from `A` to `C`. The midpoint of `BC` is the midpoint of `AD`. The last part
is what the notes say: inside the triangle all weights are positive, on `BC` the weight of `A` is `0`,
on the side of `A` it is positive, and beyond `BC` negative. -/
theorem where_is_it {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P] (A B C : P)
    (h : AffineIndependent ℝ ![A, B, C]) (O : P) :
    let D := comb O ![-1, 1, 1] ![A, B, C]
    let triangle : Affine.Triangle ℝ P := ⟨![A, B, C], h⟩
    (D ∉ triangle.interior ∧ D ∉ line[ℝ, B, C] ∧ line[ℝ, B, C].SOppSide A D ∧
      ¬ line[ℝ, B, C].SSameSide A D) ∧
    (∀ O' : P, comb O' ![-1, 1, 1] ![A, B, C] = D) ∧
    (D -ᵥ C = B -ᵥ A ∧ D -ᵥ B = C -ᵥ A ∧ midpoint ℝ B C = midpoint ℝ A D) ∧
    (∀ a b c : ℝ, a + b + c = 1 →
      let X := comb O ![a, b, c] ![A, B, C]
      (X ∈ triangle.interior ↔ 0 < a ∧ 0 < b ∧ 0 < c) ∧ (X ∈ line[ℝ, B, C] ↔ a = 0) ∧
      (line[ℝ, B, C].SSameSide A X ↔ 0 < a) ∧ (line[ℝ, B, C].SOppSide A X ↔ a < 0)) := by
  intro D triangle
  obtain ⟨h1, h2, h3, h4⟩ := signs A B C h O (-1) 1 1 (by norm_num)
  have hs : ∑ i, ![(-1 : ℝ), 1, 1] i = 1 := by norm_num [Fin.sum_univ_succ]
  have hD : D = (B -ᵥ A) +ᵥ C := by
    simp only [D]
    rw [comb_same hs _ O C]
    simp [comb, combShift, Fin.sum_univ_three, add_comm (C -ᵥ A)]
  have hDC : D -ᵥ C = B -ᵥ A := by rw [hD, vadd_vsub]
  have hDB : D -ᵥ B = C -ᵥ A := by
    rw [hD, vadd_vsub_assoc, add_comm, vsub_add_vsub_cancel]
  refine ⟨⟨fun hx => ?_, fun hx => ?_, h4.2 (by norm_num), fun hx => ?_⟩,
    fun O' => comb_same hs _ _ _, ⟨hDC, hDB, ?_⟩, fun a b c => signs A B C h O a b c⟩
  · exact absurd (h1.1 hx).1 (by norm_num)
  · exact absurd (h2.1 hx) (by norm_num)
  · exact absurd (h3.1 hx) (by norm_num)
  · rw [midpoint_eq_midpoint_iff_vsub_eq_vsub, hDC]

/-! ### Known from two points -/

/-- On the real line an average is the sum of the weights times the numbers. -/
theorem comb_real {n : ℕ} {l : Fin n → ℝ} (h : ∑ i, l i = 1) (p : Fin n → ℝ) (O : ℝ) :
    comb O l p = ∑ i, l i * p i := by
  rw [comb_same h p O 0]
  simp [comb, combShift]

/-- Every map `x ↦ Lx + t` of the real line respects averages. -/
theorem respectsAverages_linear_add (L t : ℝ) : RespectsAverages fun x : ℝ => L * x + t := by
  intro n l p h O O'
  rw [comb_real h, comb_real h]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h, one_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- For averages of two numbers. -/
theorem RespectsAverages.two {f : ℝ → ℝ} (hf : RespectsAverages f) (a b x y : ℝ) (h : a + b = 1) :
    f (a * x + b * y) = a * f x + b * f y := by
  have hs : ∑ i, ![a, b] i = 1 := by simpa [Fin.sum_univ_two] using h
  have := hf 2 ![a, b] ![x, y] hs 0 0
  rw [comb_real hs, comb_real hs] at this
  simpa [Fin.sum_univ_two] using this

/-- Drill `dev.grp.actions.torsor.points-without-origin/two-values`. If `f` respects averages,
`f(1) = 5` and `f(3) = 9`, then `f(2) = 7`, `f(0) = 3` and `f(10) = 23`. In all `f(x) = 2x + 3`, a shift by
`v` becomes a shift by `2v`, and `f(0) ≠ 0`. There is such a map. `2` is the midpoint of `1` and `3`, and
`0 = 3/2 · 1 - 1/2 · 3`. -/
theorem two_values :
    (∀ f : ℝ → ℝ, RespectsAverages f → f 1 = 5 → f 3 = 9 →
      (f 2 = 7 ∧ f 0 = 3 ∧ f 10 = 23) ∧ (∀ x, f x = 2 * x + 3) ∧
      (∀ x v, f (x + v) = f x + 2 * v) ∧ f 0 ≠ 0 ∧ f 0 = 3 / 2 * f 1 - 1 / 2 * f 3) ∧
    (∃ f : ℝ → ℝ, RespectsAverages f ∧ f 1 = 5 ∧ f 3 = 9) ∧
    ((2 : ℝ) = (1 + 3) / 2 ∧ (0 : ℝ) = 3 / 2 * 1 - 1 / 2 * 3 ∧ (15 / 2 - 9 / 2 : ℝ) = 3) := by
  refine ⟨fun f hf h1 h3 => ?_,
    ⟨fun x => 2 * x + 3, respectsAverages_linear_add 2 3, by norm_num, by norm_num⟩, by norm_num⟩
  have h : ∀ x, f x = 2 * x + 3 := by
    intro x
    have := hf.two ((3 - x) / 2) ((x - 1) / 2) 1 3 (by ring)
    rw [h1, h3, show (3 - x) / 2 * 1 + (x - 1) / 2 * 3 = x by ring] at this
    linarith
  refine ⟨⟨?_, ?_, ?_⟩, h, fun x v => ?_, ?_, ?_⟩ <;> simp only [h] <;> first | norm_num; done | ring

/-- Drill `dev.grp.actions.torsor.points-without-origin/which-affine`. `x ↦ 7 - x` and `x ↦ 5` respect
all averages, as every map `x ↦ Lx + t` does; `L` is `-1` and `0`. `x ↦ |x|` and `x ↦ x²` do not: both
send `-1` and `1` to `1`, but their midpoint `0` to `0`. -/
theorem which_affine :
    ((RespectsAverages fun x : ℝ => 7 - x) ∧ (¬ RespectsAverages fun x : ℝ => |x|) ∧
      (RespectsAverages fun _ : ℝ => (5 : ℝ)) ∧ ¬ RespectsAverages fun x : ℝ => x ^ 2) ∧
    (∀ L t : ℝ, RespectsAverages fun x : ℝ => L * x + t) ∧
    (∀ x : ℝ, 7 - x = -1 * x + 7 ∧ (5 : ℝ) = 0 * x + 5) ∧
    ((-1 + 1) / 2 = (0 : ℝ) ∧ (|(-1 : ℝ)| = 1 ∧ |(1 : ℝ)| = 1 ∧ |(0 : ℝ)| = 0) ∧
      ((-1 : ℝ) ^ 2 = 1 ∧ (1 : ℝ) ^ 2 = 1 ∧ (0 : ℝ) ^ 2 = 0)) := by
  refine ⟨⟨?_, fun h => ?_, ?_, fun h => ?_⟩, respectsAverages_linear_add,
    fun x => ⟨by ring, by ring⟩, by norm_num⟩
  · convert respectsAverages_linear_add (-1) 7 using 2; ring
  · have := h.two (1 / 2) (1 / 2) (-1) 1 (by norm_num)
    norm_num at this
  · convert respectsAverages_linear_add 0 5 using 2; ring
  · have := h.two (1 / 2) (1 / 2) (-1) 1 (by norm_num)
    norm_num at this

/-! ### The account -/

/-- Drill `dev.grp.actions.torsor.points-without-origin/solutions`. `T` is any linear map between real
vector spaces, and `b ≠ 0`. For all solutions `x`, `y`, `z` of `T(x) = b`, options 1 and 3,
`x + y - z` and `⅓(x + y + z)`, are solutions, and options 0 and 2, `x + y` and `x - y`, are not: not
only not always, but never. `T` of a combination is `b` times the sum of the weights, and `x - y` solves
the equation with `0` on the right. The last part says that such an equation can have solutions. -/
theorem solutions :
    (∀ (V W : Type*) [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
      (T : V →ₗ[ℝ] W) (b : W), b ≠ 0 → ∀ x y z : V, T x = b → T y = b → T z = b →
        (T (x + y) ≠ b ∧ T (x + y - z) = b ∧ T (x - y) ≠ b ∧
          T ((1 / 3 : ℝ) • (x + y + z)) = b) ∧
        (∀ k l m : ℝ, T (k • x + l • y + m • z) = (k + l + m) • b) ∧
        T (x + y) = (2 : ℝ) • b ∧ T (x - y) = 0) ∧
    ((1 + 1 : ℝ) = 2 ∧ (1 + 1 - 1 : ℝ) = 1 ∧ (1 - 1 : ℝ) = 0 ∧ (1 / 3 + 1 / 3 + 1 / 3 : ℝ) = 1) ∧
    (∃ (T : ℝ →ₗ[ℝ] ℝ) (b x : ℝ), b ≠ 0 ∧ T x = b) := by
  refine ⟨?_, by norm_num, LinearMap.id, 1, 1, one_ne_zero, rfl⟩
  intro V W _ _ _ _ T b hb x y z hx hy hz
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun k l m => ?_, ?_, ?_⟩
  · rw [map_add, hx, hy]; simpa using hb
  · rw [map_sub, map_add, hx, hy, hz]; abel
  · rw [map_sub, hx, hy, sub_self]; exact hb.symm
  · rw [map_smul, map_add, map_add, hx, hy, hz]; module
  · simp only [map_add, map_smul, hx, hy, hz]; module
  · rw [map_add, hx, hy]; module
  · rw [map_sub, hx, hy, sub_self]

end Arche.Drills.Items.PointsWithoutOrigin
