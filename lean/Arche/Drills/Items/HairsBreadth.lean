import Arche.Lessons.First.W5Operators.ClosedKernel
import Arche.Lessons.First.W5Operators.FiniteDimension
import Arche.Lessons.First.W5Operators.PointValue
import Arche.Lessons.First.W5Operators.PolynomialSlope
import Arche.Lessons.First.W5Operators.RowSums
import Mathlib.Analysis.PSeries
import Mathlib.RingTheory.Polynomial.DegreeLT

set_option autoImplicit false

namespace Arche.Drills.Items.HairsBreadth

/-!
Certificates for the drills of `library/drills/dev.ana.operators.bounded.hairs-breadth.yaml`.

A length on a real vector space `V` is a function `N : V → ℝ` with the laws `IsNorm ℝ N`. `Bounded`
says that a linear map has a factor, `opNorm` is its norm, and `ContinuousFor` is continuity for the
distance `N (x - y)`, all from `W5Operators.Continuous`. The length of a polynomial is
`PolynomialSlope.maxNorm`, that of a continuous function on `[0,1]` is `PointValue.maxNorm`, and those
of a row of `n` numbers are `RowSums.maxNorm` and `RowSums.sumNorm`. A row with only finitely many
entries that are not `0` is an element of `ℕ →₀ ℝ`. Its places are numbered from `0`, so the place `n`
here is the place `n + 1` of the drills.
-/

open Polynomial Set
open Arche.Lessons.First.W5Near.NormMetric (IsNorm)
open Arche.Lessons.First.W5Operators.Continuous
open Arche.Lessons.First.W5Operators

/-- The norm of a map with a factor is its least factor. -/
theorem least {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] {N : V → ℝ}
    {N' : W → ℝ} (h : IsNorm ℝ N) (h' : IsNorm ℝ N') {T : V →ₗ[ℝ] W} {C : ℝ}
    (s : Serves N N' T C) (e : opNorm N N' T = C) : IsLeast {C | Serves N N' T C} C := by
  have := opNorm_isLeast h h' ⟨C, s⟩
  rwa [e] at this

/-! ### Is there a factor? -/

/-- The linear map `p ↦ p(a)`. -/
noncomputable def valueAt (a : ℝ) : ℝ[X] →ₗ[ℝ] ℝ := leval a

theorem valueAt_apply (a : ℝ) (p : ℝ[X]) : valueAt a p = p.eval a := rfl

/-- If the values at short vectors have no bound, there is no factor. -/
theorem not_bounded {V : Type*} [AddCommGroup V] [Module ℝ V] {N : V → ℝ} {f : V →ₗ[ℝ] ℝ}
    (y : ℕ → V) (hy : ∀ n, N (y n) ≤ 1) (hf : ∀ n : ℕ, (n : ℝ) ≤ f (y n)) :
    ¬ Bounded N (fun t => ‖t‖) f := by
  rintro ⟨C, h0, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have a := (hf n).trans ((le_abs_self _).trans (hC (y n)))
  have b := mul_le_of_le_one_right h0 (hy n)
  linarith

/-- The linear map `p ↦ p'(0)`. -/
noncomputable def slopeAtZero : ℝ[X] →ₗ[ℝ] ℝ := (leval 0).comp derivative

theorem slopeAtZero_apply (p : ℝ[X]) : slopeAtZero p = (derivative p).eval 0 := rfl

/-- The polynomial `x(1 - x)ⁿ`. -/
noncomputable def bump (n : ℕ) : ℝ[X] := X * (1 - X) ^ n

/-- The polynomial `x(1 - x)ⁿ` has the slope `1` at `0`. -/
theorem bump_slope (n : ℕ) : slopeAtZero (bump n) = 1 := by
  simp [slopeAtZero_apply, bump, derivative_mul]

/-- For `n ≥ 1` the length of `x(1 - x)ⁿ` is less than `1/n`. -/
theorem bump_length {n : ℕ} (hn : 1 ≤ n) : PolynomialSlope.maxNorm (bump n) < 1 / n := by
  obtain ⟨⟨x, hx, ex⟩, -⟩ := PolynomialSlope.maxNorm_isGreatest (bump n)
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hx1 : 0 ≤ 1 - x := sub_nonneg.2 hx.2
  rw [← ex, lt_div_iff₀ n0]
  simp only [bump, eval_mul, eval_X, eval_pow, eval_sub, eval_one]
  rw [abs_of_nonneg (mul_nonneg hx.1 (pow_nonneg hx1 n))]
  rcases hx.2.eq_or_lt with rfl | lt
  · simp [Nat.one_le_iff_ne_zero.1 hn]
  · have pos : 0 < (1 - x) ^ n := pow_pos (sub_pos.2 lt) n
    have bern : 1 + (n : ℝ) * x ≤ (1 + x) ^ n :=
      one_add_mul_le_pow (by linarith [hx.1]) n
    have le : (1 - x) ^ n * (1 + x) ^ n ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg hx1 (by linarith [hx.1])) (by nlinarith [sq_nonneg x])
    nlinarith [mul_le_mul_of_nonneg_left bern pos.le]

theorem slopeAtZero_not_bounded :
    ¬ Bounded PolynomialSlope.maxNorm (fun t => ‖t‖) slopeAtZero := by
  refine not_bounded (fun n => ((n + 1 : ℕ) : ℝ) • bump (n + 1)) (fun n => ?_) fun n => ?_
  · have pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [PolynomialSlope.maxNorm_isNorm.smul, Real.norm_of_nonneg pos.le]
    have := bump_length (Nat.le_add_left 1 n)
    rw [lt_div_iff₀ pos] at this
    linarith
  · rw [map_smul, bump_slope]; simp

/-- Drill `dev.ana.operators.bounded.hairs-breadth/which-factor`. For the largest height on `[0,1]` as
length, `p ↦ p(1/2)` and `p ↦ p(0) - p(1)` are continuous, `p ↦ p(2)` and `p ↦ p'(0)` are not: they have
no factor. If the length of `p` is at most `1`, then `p(1/2)` is between `-1` and `1`, and `p(0) - p(1)`
between `-2` and `2`. The polynomial `xⁿ` has the length `1` and the value `2ⁿ` at `2`, and these values
have no bound. For `n ≥ 1` the polynomial `x(1 - x)ⁿ` has the slope `1` at `0` and a length less than
`1/n`. -/
theorem which_factor :
    (ContinuousFor PolynomialSlope.maxNorm_isNorm (valueAt (1 / 2)) ∧
      ContinuousFor PolynomialSlope.maxNorm_isNorm (valueAt 0 - valueAt 1) ∧
      ¬ ContinuousFor PolynomialSlope.maxNorm_isNorm (valueAt 2) ∧
      ¬ ContinuousFor PolynomialSlope.maxNorm_isNorm slopeAtZero) ∧
    (¬ Bounded PolynomialSlope.maxNorm (fun t => ‖t‖) (valueAt 2) ∧
      ¬ Bounded PolynomialSlope.maxNorm (fun t => ‖t‖) slopeAtZero) ∧
    ((∀ (a : ℝ) (p : ℝ[X]), valueAt a p = p.eval a) ∧
      ∀ p : ℝ[X], slopeAtZero p = (derivative p).eval 0) ∧
    (∀ p : ℝ[X], PolynomialSlope.maxNorm p ≤ 1 →
      p.eval (1 / 2) ∈ Icc (-1 : ℝ) 1 ∧ p.eval 0 - p.eval 1 ∈ Icc (-2 : ℝ) 2) ∧
    (∀ n : ℕ, PolynomialSlope.maxNorm (X ^ n) = 1 ∧ (X ^ n : ℝ[X]).eval 2 = 2 ^ n) ∧
    (∀ C : ℝ, ∃ n : ℕ, C < 2 ^ n) ∧
    ∀ n : ℕ, 1 ≤ n → (derivative (X * (1 - X) ^ n : ℝ[X])).eval 0 = 1 ∧
      PolynomialSlope.maxNorm (X * (1 - X) ^ n) < 1 / n := by
  have val : ∀ (p : ℝ[X]) {a : ℝ}, a ∈ Icc (0 : ℝ) 1 → |p.eval a| ≤ PolynomialSlope.maxNorm p :=
    fun p _ ha => PolynomialSlope.le_maxNorm p ha
  have h2 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have big : ∀ n : ℕ, (n : ℝ) < 2 ^ n := fun n => by exact_mod_cast Nat.lt_two_pow_self
  have no : ¬ Bounded PolynomialSlope.maxNorm (fun t => ‖t‖) (valueAt 2) :=
    not_bounded (fun n => X ^ n) (fun n => (PolynomialSlope.maxNorm_pow n).le)
      fun n => by simpa [valueAt_apply] using (big n).le
  refine ⟨⟨(continuousFor_iff_bounded _ _).2 ⟨1, zero_le_one, fun p => ?_⟩,
    (continuousFor_iff_bounded _ _).2 ⟨2, zero_le_two, fun p => ?_⟩,
    fun h => no ((continuousFor_iff_bounded _ _).1 h),
    fun h => slopeAtZero_not_bounded ((continuousFor_iff_bounded _ _).1 h)⟩,
    ⟨no, slopeAtZero_not_bounded⟩, ⟨valueAt_apply, slopeAtZero_apply⟩,
    fun p hp => ⟨abs_le.1 ((val p h2).trans hp), abs_le.1 ?_⟩,
    fun n => ⟨PolynomialSlope.maxNorm_pow n, by simp⟩, fun C => ?_,
    fun n hn => ⟨bump_slope n, bump_length hn⟩⟩
  · rw [one_mul]; exact val p h2
  · have := abs_sub (p.eval 0) (p.eval 1)
    change |p.eval 0 - p.eval 1| ≤ _
    linarith [val p h0, val p h1]
  · linarith [abs_sub (p.eval 0) (p.eval 1), val p h0, val p h1]
  · obtain ⟨n, hn⟩ := exists_nat_gt C
    exact ⟨n, hn.trans (big n)⟩

/-- The linear map `f ↦ a f(0) + b f(1)` on the continuous functions on `[0,1]`. -/
def ends (a b : ℝ) : PointValue.Space →ₗ[ℝ] ℝ where
  toFun f := a * f 0 + b * f 1
  map_add' f g := by simp only [add_apply]; ring
  map_smul' t f := by simp only [smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The linear map that takes `f` to the function `x · f(x)`. -/
def timesX : PointValue.Space →ₗ[ℝ] PointValue.Space where
  toFun f := ⟨fun x => (x : ℝ) * f x, continuous_subtypeVal.mul f.continuous⟩
  map_add' f g := ContinuousMap.ext fun x => mul_add (x : ℝ) (f x) (g x)
  map_smul' t f := ContinuousMap.ext fun x => mul_left_comm (x : ℝ) t (f x)

/-- The function `1 - 2x`. -/
def falling : PointValue.Space := ⟨fun x => 1 - 2 * (x : ℝ), by fun_prop⟩

theorem length_le {f : PointValue.Space} {C : ℝ} (h : ∀ x, |f x| ≤ C) :
    PointValue.maxNorm f ≤ C := by
  obtain ⟨⟨x, ex⟩, -⟩ := PointValue.maxNorm_isGreatest f
  exact ex ▸ h x

theorem falling_length : PointValue.maxNorm falling = 1 := by
  refine le_antisymm (length_le fun x => ?_) ?_
  · have := x.2.1
    have := x.2.2
    change |1 - 2 * (x : ℝ)| ≤ 1
    rw [abs_le]; constructor <;> linarith
  · simpa [falling] using PointValue.le_maxNorm falling 0

theorem one_length : PointValue.maxNorm 1 = 1 :=
  le_antisymm (length_le fun x => by simp) (by simpa using PointValue.le_maxNorm 1 0)

/-- Drill `dev.ana.operators.bounded.hairs-breadth/least-factor`. On the continuous functions on `[0,1]`
with the largest height as length the three maps have factors, and their norms are `2`, `7` and `1`. The
norm is the least factor. The first two are reached by `1 - 2x`, which has the length `1`, and the third
by the function `1`; and `|x f(x)| ≤ |f(x)|` everywhere. -/
theorem least_factor :
    (opNorm PointValue.maxNorm (fun t => ‖t‖) (ends 1 (-1)) = 2 ∧
      opNorm PointValue.maxNorm (fun t => ‖t‖) (ends 3 (-4)) = 7 ∧
      opNorm PointValue.maxNorm PointValue.maxNorm timesX = 1) ∧
    (IsLeast {C | Serves PointValue.maxNorm (fun t => ‖t‖) (ends 1 (-1)) C} 2 ∧
      IsLeast {C | Serves PointValue.maxNorm (fun t => ‖t‖) (ends 3 (-4)) C} 7 ∧
      IsLeast {C | Serves PointValue.maxNorm PointValue.maxNorm timesX C} 1) ∧
    (∀ f : PointValue.Space, ends 1 (-1) f = f 0 - f 1 ∧ ends 3 (-4) f = 3 * f 0 - 4 * f 1 ∧
      ∀ x, timesX f x = (x : ℝ) * f x ∧ |timesX f x| ≤ |f x|) ∧
    ((∀ x, falling x = 1 - 2 * (x : ℝ)) ∧ PointValue.maxNorm falling = 1 ∧
      ends 1 (-1) falling = 2 ∧ ends 3 (-4) falling = 7) ∧
    PointValue.maxNorm 1 = 1 ∧ PointValue.maxNorm (timesX 1) = 1 := by
  have e1 : ∀ f : PointValue.Space, ends 1 (-1) f = f 0 - f 1 := fun f => by
    change 1 * f 0 + -1 * f 1 = _; ring
  have e2 : ∀ f : PointValue.Space, ends 3 (-4) f = 3 * f 0 - 4 * f 1 := fun f => by
    change 3 * f 0 + -4 * f 1 = _; ring
  have small : ∀ (f : PointValue.Space) x, |timesX f x| ≤ |f x| := fun f x => by
    change |(x : ℝ) * f x| ≤ _
    rw [abs_mul, abs_of_nonneg x.2.1]
    exact mul_le_of_le_one_left (abs_nonneg _) x.2.2
  have v1 : ends 1 (-1) falling = 2 := by rw [e1]; simp [falling]
  have v2 : ends 3 (-4) falling = 7 := by rw [e2]; simp [falling]; norm_num
  have v3 : PointValue.maxNorm (timesX 1) = 1 :=
    le_antisymm (length_le fun x => (small 1 x).trans (by simp))
      (by simpa [timesX] using PointValue.le_maxNorm (timesX 1) 1)
  have hN := PointValue.maxNorm_isNorm
  have s1 : Serves PointValue.maxNorm (fun t => ‖t‖) (ends 1 (-1)) 2 := ⟨zero_le_two, fun f => by
    have a := abs_le.1 (PointValue.le_maxNorm f 0)
    have b := abs_le.1 (PointValue.le_maxNorm f 1)
    change |ends 1 (-1) f| ≤ _
    rw [e1, abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]⟩
  have s2 : Serves PointValue.maxNorm (fun t => ‖t‖) (ends 3 (-4)) 7 := ⟨by norm_num, fun f => by
    have a := abs_le.1 (PointValue.le_maxNorm f 0)
    have b := abs_le.1 (PointValue.le_maxNorm f 1)
    change |ends 3 (-4) f| ≤ _
    rw [e2, abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]⟩
  have s3 : Serves PointValue.maxNorm PointValue.maxNorm timesX 1 := ⟨zero_le_one, fun f => by
    rw [one_mul]
    exact length_le fun x => (small f x).trans (PointValue.le_maxNorm f x)⟩
  have n1 := opNorm_eq hN s1 falling_length.le (by change |_| = _; rw [v1]; norm_num)
  have n2 := opNorm_eq hN s2 falling_length.le (by change |_| = _; rw [v2]; norm_num)
  have n3 := opNorm_eq hN s3 one_length.le v3
  have hR := isNorm_norm ℝ ℝ
  exact ⟨⟨n1, n2, n3⟩, ⟨least hN hR s1 n1, least hN hR s2 n2,
    least hN hN s3 n3⟩, fun f => ⟨e1 f, e2 f, fun x => ⟨rfl, small f x⟩⟩,
    ⟨fun _ => rfl, falling_length, v1, v2⟩, one_length, v3⟩

/-! ### Rows and columns -/

/-- The matrix of the drill. -/
def A : Matrix (Fin 2) (Fin 2) ℝ := !![2, -3; 1, 1]

/-- Drill `dev.ana.operators.bounded.hairs-breadth/row-sums`. The norm of the matrix is `5` for the
largest entry without sign and `4` for the sum of the entries without signs, and these are the least
factors. The row sums are `5` and `2`, the column sums `3` and `4`. The vector `(1, -1)` has the length
`1` and the image `(5, 0)` of length `5`, and `(0, 1)` has the length `1` and the image `(-3, 1)` of
length `4`. -/
theorem row_sums :
    (opNorm RowSums.maxNorm RowSums.maxNorm A.mulVecLin = 5 ∧
      opNorm RowSums.sumNorm RowSums.sumNorm A.mulVecLin = 4) ∧
    (IsLeast {C | Serves RowSums.maxNorm RowSums.maxNorm A.mulVecLin C} 5 ∧
      IsLeast {C | Serves RowSums.sumNorm RowSums.sumNorm A.mulVecLin C} 4) ∧
    (RowSums.rowSum A 0 = 2 + 3 ∧ RowSums.rowSum A 1 = 1 + 1 ∧
      RowSums.colSum A 0 = 2 + 1 ∧ RowSums.colSum A 1 = 3 + 1) ∧
    (RowSums.maxNorm (![1, -1] : Fin 2 → ℝ) = 1 ∧ A.mulVecLin ![1, -1] = ![5, 0] ∧
      RowSums.maxNorm (![5, 0] : Fin 2 → ℝ) = 5) ∧
    (RowSums.sumNorm (![0, 1] : Fin 2 → ℝ) = 1 ∧ A.mulVecLin ![0, 1] = ![-3, 1] ∧
      RowSums.sumNorm (![-3, 1] : Fin 2 → ℝ) = 4) := by
  have r0 : RowSums.rowSum A 0 = 2 + 3 := by simp [RowSums.rowSum, A]
  have r1 : RowSums.rowSum A 1 = 1 + 1 := by simp [RowSums.rowSum, A]
  have c0 : RowSums.colSum A 0 = 2 + 1 := by simp [RowSums.colSum, A]
  have c1 : RowSums.colSum A 1 = 3 + 1 := by simp [RowSums.colSum, A]
  have hr : ∀ k, RowSums.rowSum A k ≤ RowSums.rowSum A 0 := by
    intro k; fin_cases k <;> simp [r0, r1]; norm_num
  have hc : ∀ k, RowSums.colSum A k ≤ RowSums.colSum A 1 := by
    intro k; fin_cases k <;> simp [c0, c1]; norm_num
  have n1 : opNorm RowSums.maxNorm RowSums.maxNorm A.mulVecLin = 5 := by
    rw [RowSums.norm_eq_rowSum A hr, r0]; norm_num
  have n2 : opNorm RowSums.sumNorm RowSums.sumNorm A.mulVecLin = 4 := by
    rw [RowSums.norm_eq_colSum A hc, c1]; norm_num
  have s1 : Serves RowSums.maxNorm RowSums.maxNorm A.mulVecLin 5 := by
    have := RowSums.row_serves A hr
    rwa [r0, show (2 + 3 : ℝ) = 5 by norm_num] at this
  have s2 : Serves RowSums.sumNorm RowSums.sumNorm A.mulVecLin 4 := by
    have := RowSums.col_serves A hc
    rwa [c1, show (3 + 1 : ℝ) = 4 by norm_num] at this
  refine ⟨⟨n1, n2⟩, ⟨least RowSums.maxNorm_isNorm RowSums.maxNorm_isNorm s1 n1,
    least RowSums.sumNorm_isNorm RowSums.sumNorm_isNorm s2 n2⟩,
    ⟨r0, r1, c0, c1⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · refine le_antisymm (RowSums.maxNorm_le fun j => ?_) ?_
    · fin_cases j <;> simp
    · simpa using RowSums.le_maxNorm (![1, -1] : Fin 2 → ℝ) 0
  · ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  · refine le_antisymm (RowSums.maxNorm_le fun j => ?_) ?_
    · fin_cases j <;> simp
    · simpa using RowSums.le_maxNorm (![5, 0] : Fin 2 → ℝ) 0
  · simp [RowSums.sumNorm, Fin.sum_univ_two]
  · ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [RowSums.sumNorm, Fin.sum_univ_two]; norm_num

/-! ### Rows with finitely many entries that are not `0` -/

/-- The largest entry of a row, without its sign. -/
noncomputable def largest (x : ℕ →₀ ℝ) : ℝ := ⨆ i, |x i|

/-- The sum of the entries of a row, without their signs. -/
noncomputable def total (x : ℕ →₀ ℝ) : ℝ := ∑ i ∈ x.support, |x i|

/-- The linear map that takes a row to its entry in the place `i`. -/
def entry (i : ℕ) : (ℕ →₀ ℝ) →ₗ[ℝ] ℝ where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem entry_apply (i : ℕ) (x : ℕ →₀ ℝ) : entry i x = x i := rfl

/-- The linear map `x ↦ ∑ w_i x_i` with the weights `w`. -/
noncomputable def weighted (w : ℕ → ℝ) : (ℕ →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ w

theorem weighted_apply (w : ℕ → ℝ) (x : ℕ →₀ ℝ) :
    weighted w x = ∑ i ∈ x.support, w i * x i := by
  simp only [weighted, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul, mul_comm]

theorem weighted_single (w : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    weighted w (Finsupp.single n t) = t * w n := by
  simp [weighted]

/-- The supremum is a maximum. -/
theorem largest_isGreatest (x : ℕ →₀ ℝ) : IsGreatest (range fun i => |x i|) (largest x) := by
  have fin : (range fun i => |x i|).Finite := by
    refine ((x.support.finite_toSet.image fun i => |x i|).insert 0).subset ?_
    rintro _ ⟨i, rfl⟩
    by_cases h : x i = 0
    · left; simp [h]
    · right; exact ⟨i, by simpa using h, rfl⟩
  exact ⟨(range_nonempty _).csSup_mem fin, fun _ h => le_csSup fin.bddAbove h⟩

theorem le_largest (x : ℕ →₀ ℝ) (i : ℕ) : |x i| ≤ largest x := (largest_isGreatest x).2 ⟨i, rfl⟩

theorem largest_isNorm : IsNorm ℝ largest := by
  refine ⟨fun x => (abs_nonneg _).trans (le_largest x 0),
    fun x h => Finsupp.ext fun i => abs_nonpos_iff.1 (h ▸ le_largest x i), fun t x => ?_,
    fun x y => ciSup_le fun i =>
      (abs_add_le _ _).trans (add_le_add (le_largest x i) (le_largest y i))⟩
  simp only [largest, smul_apply, smul_eq_mul, abs_mul, Real.norm_eq_abs,
    Real.mul_iSup_of_nonneg (abs_nonneg t)]

theorem total_eq {x : ℕ →₀ ℝ} {s : Finset ℕ} (h : x.support ⊆ s) : total x = ∑ i ∈ s, |x i| :=
  Finset.sum_subset h fun i _ hi => by simpa using hi

theorem total_isNorm : IsNorm ℝ total := by
  refine ⟨fun x => Finset.sum_nonneg fun _ _ => abs_nonneg _, fun x h => Finsupp.ext fun i => ?_,
    fun t x => ?_, fun x y => ?_⟩
  · by_contra hi
    have := Finset.single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _)
      (Finsupp.mem_support_iff.2 hi)
    exact hi (abs_nonpos_iff.1 (this.trans h.le))
  · rw [total_eq (Finsupp.support_smul (b := t) (g := x)), total, Finset.mul_sum]
    simp [abs_mul]
  · classical
    rw [total_eq (Finsupp.support_add (g₁ := x) (g₂ := y)),
      total_eq (Finset.subset_union_left (s₁ := x.support) (s₂ := y.support)),
      total_eq (Finset.subset_union_right (s₁ := x.support) (s₂ := y.support)),
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => abs_add_le _ _

/-- A row with a single entry `t` has the length `|t|` for both lengths. -/
theorem single_lengths (n : ℕ) (t : ℝ) :
    largest (Finsupp.single n t) = |t| ∧ total (Finsupp.single n t) = |t| := by
  constructor
  · refine le_antisymm (ciSup_le fun i => ?_) (by simpa using le_largest (Finsupp.single n t) n)
    by_cases h : n = i <;> simp [h]
  · rw [total_eq Finsupp.support_single_subset]; simp

/-! ### Where nothing can go wrong -/

/-- The polynomials of degree at most `10`. -/
noncomputable abbrev Upto10 : Submodule ℝ ℝ[X] := degreeLE ℝ 10

/-- The length of a polynomial, on the polynomials of degree at most `10`. -/
noncomputable def lengthUpto10 (p : Upto10) : ℝ := PolynomialSlope.maxNorm p

theorem lengthUpto10_isNorm : IsNorm ℝ lengthUpto10 where
  nonneg p := PolynomialSlope.maxNorm_isNorm.nonneg p
  eq_zero p h := Subtype.ext (PolynomialSlope.maxNorm_isNorm.eq_zero p h)
  smul t p := PolynomialSlope.maxNorm_isNorm.smul t p
  add_le p q := PolynomialSlope.maxNorm_isNorm.add_le p q

/-- The polynomials of degree at most `10` have a basis with `11` members. -/
theorem basis_upto10 : Nonempty (Module.Basis (Fin 11) ℝ Upto10) := by
  have e : Upto10 = degreeLT ℝ 11 := by
    ext p
    rw [mem_degreeLE, mem_degreeLT]
    cases p.degree with
    | bot => exact iff_of_true bot_le (WithBot.bot_lt_coe 11)
    | coe d =>
      change ((d : ℕ) : WithBot ℕ) ≤ ((10 : ℕ) : WithBot ℕ) ↔ _
      rw [Nat.cast_le]
      exact Nat.lt_add_one_iff.symm.trans (Nat.cast_lt (α := WithBot ℕ)).symm
  exact ⟨Module.Basis.ofEquivFun ((LinearEquiv.ofEq _ _ e).trans (degreeLTEquiv ℝ 11))⟩

/-- With a finite basis every linear map to a space with a length has a factor, for any two lengths. -/
theorem bounded_of_basis {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {n : ℕ} (b : Module.Basis (Fin n) ℝ V) {N : V → ℝ} (h : IsNorm ℝ N) {N' : W → ℝ}
    (h' : IsNorm ℝ N') (T : V →ₗ[ℝ] W) : Bounded N N' T := by
  let := normedGroup h
  let := normedSpace h
  let := normedGroup h'
  let := normedSpace h'
  exact FiniteDimension.bounded_of_basis b T

/-- Drill `dev.ana.operators.bounded.hairs-breadth/which-spaces`. On the rows of `7` numbers and on the
polynomials of degree at most `10` every linear map to the numbers is continuous; on all polynomials
and on the rows with finitely many entries that are not `0` some linear map is not. The first two have
bases with `7` and `11` members, and with a finite basis every linear map has a factor for any
lengths. On all polynomials the slope at `1` is not continuous. In the last space the map
`x₁ + 2x₂ + 3x₃ + ⋯` is not, and the row with a single `1` in the place `n` (here numbered from `0`) has
the length `1` and the value `n`. -/
theorem which_spaces :
    ((∀ f : (Fin 7 → ℝ) →ₗ[ℝ] ℝ, ContinuousFor RowSums.maxNorm_isNorm f) ∧
      (∀ f : Upto10 →ₗ[ℝ] ℝ, ContinuousFor lengthUpto10_isNorm f) ∧
      (¬ ∀ f : ℝ[X] →ₗ[ℝ] ℝ, ContinuousFor PolynomialSlope.maxNorm_isNorm f) ∧
      ¬ ∀ f : (ℕ →₀ ℝ) →ₗ[ℝ] ℝ, ContinuousFor total_isNorm f) ∧
    (Nonempty (Module.Basis (Fin 7) ℝ (Fin 7 → ℝ)) ∧ Nonempty (Module.Basis (Fin 11) ℝ Upto10) ∧
      ∀ (V W : Type*) [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] (n : ℕ)
        (_ : Module.Basis (Fin n) ℝ V) (N : V → ℝ) (_ : IsNorm ℝ N) (N' : W → ℝ) (_ : IsNorm ℝ N')
        (T : V →ₗ[ℝ] W), Bounded N N' T) ∧
    ¬ ContinuousFor PolynomialSlope.maxNorm_isNorm PolynomialSlope.slope ∧
    (¬ ContinuousFor total_isNorm (weighted fun i => i + 1) ∧
      ∀ n : ℕ, total (Finsupp.single n 1) = 1 ∧
        weighted (fun i => i + 1) (Finsupp.single n 1) = n + 1) := by
  have cont : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] {n : ℕ} (_ : Module.Basis (Fin n) ℝ V)
      {N : V → ℝ} (h : IsNorm ℝ N) (f : V →ₗ[ℝ] ℝ), ContinuousFor h f := fun b _ h f =>
    (continuousFor_iff_bounded h f).2 (bounded_of_basis b h (isNorm_norm ℝ ℝ) f)
  have vals : ∀ n : ℕ, total (Finsupp.single n 1) = 1 ∧
      weighted (fun i => i + 1) (Finsupp.single n 1) = n + 1 := fun n =>
    ⟨by simp [(single_lengths n 1).2], by simp [weighted_single]⟩
  have no : ¬ ContinuousFor total_isNorm (weighted fun i => i + 1) := fun h =>
    not_bounded (fun n => Finsupp.single n 1) (fun n => (vals n).1.le)
      (fun n => by rw [(vals n).2]; linarith) ((continuousFor_iff_bounded _ _).1 h)
  obtain ⟨b⟩ := basis_upto10
  exact ⟨⟨cont (Pi.basisFun ℝ (Fin 7)) _, cont b _,
    fun h => PolynomialSlope.slope_not_continuous (h _), fun h => no (h _)⟩,
    ⟨⟨Pi.basisFun ℝ (Fin 7)⟩, ⟨b⟩, fun _ _ _ _ _ _ _ b _ h _ h' T => bounded_of_basis b h h' T⟩,
    PolynomialSlope.slope_not_continuous, no, vals⟩

/-! ### Closed, or everywhere -/

/-- The set `S` is closed for the length `N`: a point belongs to `S` if there are points of `S` as close
to it as one likes. -/
def ClosedFor {V : Type*} [AddCommGroup V] (N : V → ℝ) (S : Set V) : Prop :=
  ∀ x, (∀ r > 0, ∃ z ∈ S, N (x - z) < r) → x ∈ S

/-- The solutions of `f(x) = 0` are closed if and only if `f` has a factor, and without a factor they
come close to every point. -/
theorem solutions {V : Type*} [AddCommGroup V] [Module ℝ V] {N : V → ℝ} (h : IsNorm ℝ N)
    (f : V →ₗ[ℝ] ℝ) : (ClosedFor N {x | f x = 0} ↔ Bounded N (fun t => ‖t‖) f) ∧
      (¬ Bounded N (fun t => ‖t‖) f → ∀ x, ∀ r > 0, ∃ z, f z = 0 ∧ N (x - z) < r) := by
  let := normedGroup h
  let := normedSpace h
  have k := ClosedKernel.closed_kernel f
  have c : ClosedFor N {x | f x = 0} ↔ IsClosed (ClosedKernel.H f) := by
    rw [← closure_subset_iff_isClosed]
    refine forall_congr' fun x => ?_
    rw [Metric.mem_closure_iff]
    simp only [dist_eq_norm]
    rfl
  refine ⟨c.trans k.1.symm, fun hf x r hr => ?_⟩
  obtain ⟨z, hz, hzH⟩ := (k.2 hf).1 x r hr
  exact ⟨z, hzH, by rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hz; exact hz⟩

/-- The note of the pile. If every vector with the value `1` has at least the length `r > 0`, no point
`x` is closer to a solution than `r · |f(x)|`. If there are such vectors as short as one likes, there
are solutions as close to `x` as one likes. -/
theorem repair {V : Type*} [AddCommGroup V] [Module ℝ V] {N : V → ℝ} (h : IsNorm ℝ N)
    (f : V →ₗ[ℝ] ℝ) :
    (∀ r > 0, (∀ y, f y = 1 → r ≤ N y) → ∀ x z, f z = 0 → r * |f x| ≤ N (x - z)) ∧
    ((∀ r > 0, ∃ y, f y = 1 ∧ N y < r) → ∀ x, ∀ r > 0, ∃ z, f z = 0 ∧ N (x - z) < r) := by
  constructor
  · intro r _ hy x z hz
    by_cases h0 : f x = 0
    · rw [h0, abs_zero, mul_zero]; exact h.nonneg _
    · have a := hy ((f x)⁻¹ • (x - z)) (by simp [hz, h0])
      rw [h.smul, norm_inv, Real.norm_eq_abs] at a
      have pos := abs_pos.2 h0
      rw [inv_mul_eq_div, le_div_iff₀ pos] at a
      exact a
  · intro hy x r hr
    obtain ⟨y, h1, h2⟩ := hy (r / (|f x| + 1)) (by positivity)
    refine ⟨x - f x • y, by simp [h1], ?_⟩
    rw [sub_sub_cancel, h.smul, Real.norm_eq_abs]
    rw [lt_div_iff₀ (by positivity)] at h2
    nlinarith [h.nonneg y, abs_nonneg (f x)]

/-- The row that begins with `n` entries `1`, with `0` in all other places. -/
noncomputable def ones (n : ℕ) : ℕ →₀ ℝ := ∑ i ∈ Finset.range n, Finsupp.single i 1

theorem ones_apply (n i : ℕ) : ones n i = if i < n then 1 else 0 := by
  simp [ones, Finsupp.single_apply]

/-- Drill `dev.ana.operators.bounded.hairs-breadth/closed-or-everywhere`. For the largest entry without
sign as length the solutions of `x₁ = 0` and of `x₁ - x₂ = 0` are closed, those of
`x₁ + x₂/2 + x₃/3 + ⋯ = 0` and of `x₁ + 2x₂ + 3x₃ + ⋯ = 0` are not. The first and the third map have the
norms `1` and `2`, the second and the fourth have no factor. The row with `n ≥ 1` entries `1` has the
length `1` and the value `1 + 1/2 + ⋯ + 1/n` of the second map, which grows beyond every bound. The row
with the single entry `1/n` in the place `n` has the length `1/n` and the value `1` of the last map
(there `n + 1` stands for `n`). The solutions of the second and the fourth equation come close to every
row. Also the two rules in the note of the pile. -/
theorem closed_or_everywhere :
    (ClosedFor largest {x : ℕ →₀ ℝ | x 0 = 0} ∧
      ¬ ClosedFor largest {x : ℕ →₀ ℝ | ∑ i ∈ x.support, x i / ((i : ℝ) + 1) = 0} ∧
      ClosedFor largest {x : ℕ →₀ ℝ | x 0 - x 1 = 0} ∧
      ¬ ClosedFor largest {x : ℕ →₀ ℝ | ∑ i ∈ x.support, ((i : ℝ) + 1) * x i = 0}) ∧
    (IsLeast {C | Serves largest (fun t => ‖t‖) (entry 0) C} 1 ∧
      IsLeast {C | Serves largest (fun t => ‖t‖)
        (entry 0 - entry 1) C} 2) ∧
    (¬ Bounded largest (fun t => ‖t‖) (weighted fun i => 1 / ((i : ℝ) + 1)) ∧
      ¬ Bounded largest (fun t => ‖t‖) (weighted fun i => i + 1)) ∧
    ((∀ n i : ℕ, ones n i = if i < n then 1 else 0) ∧
      (∀ n : ℕ, 1 ≤ n → largest (ones n) = 1) ∧
      (∀ n : ℕ, ∑ i ∈ (ones n).support, ones n i / ((i : ℝ) + 1) =
        ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1)) ∧
      ∀ C : ℝ, ∃ n : ℕ, C < ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1)) ∧
    (∀ n : ℕ, largest (Finsupp.single n (1 / (n + 1 : ℝ))) = 1 / (n + 1) ∧
      weighted (fun i => i + 1) (Finsupp.single n (1 / (n + 1 : ℝ))) = 1) ∧
    (∀ x : ℕ →₀ ℝ, ∀ r > 0,
      (∃ z : ℕ →₀ ℝ, ∑ i ∈ z.support, z i / ((i : ℝ) + 1) = 0 ∧ largest (x - z) < r) ∧
      ∃ z : ℕ →₀ ℝ, ∑ i ∈ z.support, ((i : ℝ) + 1) * z i = 0 ∧ largest (x - z) < r) ∧
    ∀ (V : Type*) [AddCommGroup V] [Module ℝ V] (N : V → ℝ) (_ : IsNorm ℝ N) (f : V →ₗ[ℝ] ℝ),
      (∀ r > 0, (∀ y, f y = 1 → r ≤ N y) → ∀ x z, f z = 0 → r * |f x| ≤ N (x - z)) ∧
      ((∀ r > 0, ∃ y, f y = 1 ∧ N y < r) → ∀ x, ∀ r > 0, ∃ z, f z = 0 ∧ N (x - z) < r) := by
  have hN := largest_isNorm
  have hR := isNorm_norm ℝ ℝ
  have sum_eq : ∀ x : ℕ →₀ ℝ, weighted (fun i => 1 / ((i : ℝ) + 1)) x =
      ∑ i ∈ x.support, x i / ((i : ℝ) + 1) := fun x => by
    simp only [weighted_apply, one_div_mul_eq_div]
  have s1 : Serves largest (fun t => ‖t‖) (entry 0) 1 :=
    ⟨zero_le_one, fun x => by rw [one_mul]; exact le_largest x 0⟩
  have s2 : Serves largest (fun t => ‖t‖)
      (entry 0 - entry 1) 2 :=
    ⟨zero_le_two, fun x => by
      have := abs_sub (x 0) (x 1)
      change |x 0 - x 1| ≤ _
      linarith [le_largest x 0, le_largest x 1]⟩
  have l1 := opNorm_eq hN s1 (x := Finsupp.single 0 1) (by simp [(single_lengths 0 1).1])
    (by simp [entry_apply])
  -- the row `(1, -1, 0, …)`
  have l2 := opNorm_eq hN s2 (x := Finsupp.single 0 1 - Finsupp.single 1 1)
    (ciSup_le fun i => by
      rcases i with _ | _ | i <;> simp)
    (by simp [entry_apply]; norm_num)
  have pos : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => by positivity
  have ol : ∀ n, largest (ones n) ≤ 1 := fun n => ciSup_le fun i => by
    rw [ones_apply]; split_ifs <;> simp
  have ol' : ∀ n, 1 ≤ n → largest (ones n) = 1 := fun n hn => by
    refine le_antisymm (ol n) ?_
    have := le_largest (ones n) 0
    rwa [ones_apply, ite_eq_left (Nat.lt_of_lt_of_le one_pos hn), abs_one] at this
  have os : ∀ n, weighted (fun i => 1 / ((i : ℝ) + 1)) (ones n) =
      ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) := fun n => by
    simp only [ones, map_sum, weighted_single, one_mul]
  have grow : ∀ C : ℝ, ∃ n : ℕ, C < ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) := fun C =>
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop C).exists
  have gl : ∀ n : ℕ, largest (Finsupp.single n (1 / (n + 1 : ℝ))) = 1 / (n + 1) := fun n => by
    rw [(single_lengths n _).1, abs_of_pos (pos n)]
  have gs : ∀ n : ℕ, weighted (fun i => i + 1) (Finsupp.single n (1 / (n + 1 : ℝ))) = 1 := fun n => by
    rw [weighted_single]; field_simp
  have b2 : ¬ Bounded largest (fun t => ‖t‖) (weighted fun i => 1 / ((i : ℝ) + 1)) := by
    choose m hm using fun n : ℕ => grow n
    exact not_bounded (fun n => ones (m n)) (fun n => ol _) fun n => by rw [os]; exact (hm n).le
  have b4 : ¬ Bounded largest (fun t => ‖t‖) (weighted fun i => i + 1) :=
    not_bounded (fun n => Finsupp.single n 1) (fun n => by simp [(single_lengths n 1).1])
      fun n => by rw [weighted_single]; linarith
  have k1 := solutions hN (entry 0)
  have k2 := solutions hN (weighted fun i => 1 / ((i : ℝ) + 1))
  have k3 := solutions hN (entry 0 - entry 1)
  have k4 := solutions hN (weighted fun i => i + 1)
  simp only [sum_eq] at k2 os
  simp only [weighted_apply] at k4
  exact ⟨⟨k1.1.2 ⟨_, s1⟩, fun h => b2 (k2.1.1 h), k3.1.2 ⟨_, s2⟩, fun h => b4 (k4.1.1 h)⟩,
    ⟨least hN hR s1 l1, least hN hR s2 l2⟩,
    ⟨b2, b4⟩, ⟨ones_apply, ol', os, grow⟩, fun n => ⟨gl n, gs n⟩,
    fun x r hr => ⟨k2.2 b2 x r hr, k4.2 b4 x r hr⟩,
    fun _ _ _ _ h f => repair h f⟩

/-- The distances of the polynomial `2x` from the polynomials with the property `S`. -/
def distances (S : ℝ[X] → Prop) : Set ℝ := {d | ∃ p, S p ∧ d = PolynomialSlope.maxNorm (C 2 * X - p)}

/-- Drill `dev.ana.operators.bounded.hairs-breadth/how-far-from-solutions`. The greatest lower bounds of
the distances of `2x` from the polynomials with `p'(0) = 0`, with `p(1) = 0` and with `p(0) + p(1) = 0` are
`0`, `2` and `1`. For `n ≥ 1` the polynomial `x(1 - x)ⁿ` has the slope `1` at `0` and is nowhere on `[0,1]`
larger than `1/n`, and `2x - 2x(1 - x)ⁿ` has the slope `0` there and a distance from `2x` of at most
`2/n`. The distance `2` is reached by `p = 0`, and the distance `1` by `p = 2x - 1`. The map
`p ↦ p(0) + p(1)` has the value `2` at `2x` and the norm `2`. -/
theorem how_far_from_solutions :
    (IsGLB (distances fun p => (derivative p).eval 0 = 0) 0 ∧
      IsGLB (distances fun p => p.eval 1 = 0) 2 ∧
      IsGLB (distances fun p => p.eval 0 + p.eval 1 = 0) 1) ∧
    (∀ n : ℕ, 1 ≤ n → (derivative (X * (1 - X) ^ n : ℝ[X])).eval 0 = 1 ∧
      (∀ x ∈ Icc (0 : ℝ) 1, |(X * (1 - X) ^ n : ℝ[X]).eval x| ≤ 1 / n) ∧
      (derivative (C 2 * X - C 2 * (X * (1 - X) ^ n) : ℝ[X])).eval 0 = 0 ∧
      PolynomialSlope.maxNorm (C 2 * X - (C 2 * X - C 2 * (X * (1 - X) ^ n))) ≤ 2 / n) ∧
    ((0 : ℝ[X]).eval 1 = 0 ∧ PolynomialSlope.maxNorm (C 2 * X - 0) = 2) ∧
    ((C 2 * X - 1 : ℝ[X]).eval 0 + (C 2 * X - 1 : ℝ[X]).eval 1 = 0 ∧
      PolynomialSlope.maxNorm (C 2 * X - (C 2 * X - 1)) = 1) ∧
    ((valueAt 0 + valueAt 1) (C 2 * X) = 2 ∧
      opNorm PolynomialSlope.maxNorm (fun t => ‖t‖) (valueAt 0 + valueAt 1) = 2) := by
  have hN := PolynomialSlope.maxNorm_isNorm
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have one : PolynomialSlope.maxNorm 1 = 1 := by simpa using PolynomialSlope.maxNorm_pow 0
  have flat : ∀ n : ℕ, (derivative (C 2 * X - C 2 * bump n)).eval 0 = 0 := fun n => by
    have := bump_slope n
    rw [slopeAtZero_apply] at this
    simp [this]
  have close : ∀ n : ℕ, 1 ≤ n →
      PolynomialSlope.maxNorm (C 2 * X - (C 2 * X - C 2 * bump n)) ≤ 2 / n := fun n hn => by
    rw [sub_sub_cancel, ← smul_eq_C_mul, hN.smul, Real.norm_of_nonneg zero_le_two,
      div_eq_mul_one_div]
    linarith [bump_length hn]
  have two : PolynomialSlope.maxNorm (C 2 * X - 0) = 2 := by
    have := PolynomialSlope.maxNorm_pow 1
    rw [sub_zero, ← smul_eq_C_mul, hN.smul, ← pow_one (X : ℝ[X]), this]; norm_num
  have half : PolynomialSlope.maxNorm (C 2 * X - (C 2 * X - 1)) = 1 := by
    rw [sub_sub_cancel, one]
  have zero : (C 2 * X - 1 : ℝ[X]).eval 0 + (C 2 * X - 1 : ℝ[X]).eval 1 = 0 := by
    simp; norm_num
  refine ⟨⟨⟨?_, fun b hb => ?_⟩, IsLeast.isGLB ⟨⟨0, eval_zero, two.symm⟩, ?_⟩,
    IsLeast.isGLB ⟨⟨_, zero, half.symm⟩, ?_⟩⟩, fun n hn => ⟨bump_slope n,
      fun x hx => (PolynomialSlope.le_maxNorm (bump n) hx).trans (bump_length hn).le, flat n,
      close n hn⟩, ⟨eval_zero, two⟩, ⟨zero, half⟩, ?_, ?_⟩
  · rintro _ ⟨p, -, rfl⟩; exact hN.nonneg _
  · refine le_of_forall_pos_le_add fun r hr => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / r)
    have pos : (0 : ℝ) < n := (div_pos two_pos hr).trans hn
    have small : 2 / (n : ℝ) < r := by rwa [div_lt_comm₀ pos hr]
    linarith [hb ⟨_, flat n, rfl⟩, close n (by exact_mod_cast pos)]
  · rintro _ ⟨p, hp, rfl⟩
    have := (le_abs_self _).trans (PolynomialSlope.le_maxNorm (C 2 * X - p) h1)
    simpa [hp] using this
  · rintro _ ⟨p, hp, rfl⟩
    have a := (le_abs_self _).trans (PolynomialSlope.le_maxNorm (C 2 * X - p) h0)
    have b := (le_abs_self _).trans (PolynomialSlope.le_maxNorm (C 2 * X - p) h1)
    simp only [eval_sub, eval_mul, eval_C, eval_X] at a b
    linarith
  · simp [valueAt_apply]
  · refine opNorm_eq hN ⟨zero_le_two, fun p => ?_⟩ one.le ?_
    · have := abs_add_le (p.eval 0) (p.eval 1)
      change |p.eval 0 + p.eval 1| ≤ _
      linarith [PolynomialSlope.le_maxNorm p h0, PolynomialSlope.le_maxNorm p h1]
    · simp [valueAt_apply]; norm_num

end Arche.Drills.Items.HairsBreadth
