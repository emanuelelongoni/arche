import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Tactic
import Arche.Drills.Items.TenTimes

set_option autoImplicit false

namespace Arche.Drills.Items.QuarterTurn

/-!
Certificates for the drills of `library/drills/dev.lin.invariant.field.quarter-turn.yaml`.

Eigenvectors and eigenvalues are those of `TenTimes.lean`, defined in the words of the drills:
`v ≠ 0` and `T v = l v`. A matrix acts on columns.
-/

open Polynomial
open Arche.Drills.Items.TenTimes (IsEigenvector IsEigenvalue isEigenvalue_iff isEigenvalue_matrix_iff)

local instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

local instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- The matrix of the quarter turn, read over the field `K`. -/
def J (K : Type*) [Field K] : Matrix (Fin 2) (Fin 2) K := !![0, 1; -1, 0]

/-- Over every field the eigenvalues of the quarter turn are the zeros of `t² + 1`. -/
theorem isEigenvalue_J {K : Type*} [Field K] (l : K) :
    IsEigenvalue (J K).mulVecLin l ↔ l ^ 2 + 1 = 0 := by
  rw [isEigenvalue_matrix_iff]
  have e : (l • (1 : Matrix (Fin 2) (Fin 2) K) - J K).det = l ^ 2 + 1 := by
    simp [J, Matrix.det_fin_two]; ring
  rw [e]

/-- **Over which fields does the quarter turn have an eigenvalue?** Over every field the
characteristic polynomial is `t² + 1` and the eigenvalues are its zeros. Over the real and the rational
numbers and modulo `7` there is none. Over the complex numbers they are exactly `i` and `-i`, modulo
`2` exactly `1`, modulo `5` exactly `2` and `3`. Modulo `7` the squares are exactly `0, 1, 2, 4`, and
`-1 = 6`. -/
theorem which_fields :
    (∀ (K : Type*) [Field K], (J K).charpoly = X ^ 2 + 1 ∧
      ∀ l, IsEigenvalue (J K).mulVecLin l ↔ l ^ 2 + 1 = 0) ∧
    {l | IsEigenvalue (J ℝ).mulVecLin l} = ∅ ∧
    {l | IsEigenvalue (J ℂ).mulVecLin l} = {Complex.I, -Complex.I} ∧
    ({l | IsEigenvalue (J (ZMod 2)).mulVecLin l} = {1}) ∧
    ({l | IsEigenvalue (J (ZMod 7)).mulVecLin l} = ∅) ∧
    ({l | IsEigenvalue (J (ZMod 5)).mulVecLin l} = {2, 3}) ∧
    {l | IsEigenvalue (J ℚ).mulVecLin l} = ∅ ∧
    ({s : ZMod 7 | ∃ x, x ^ 2 = s} = {0, 1, 2, 4} ∧ (-1 : ZMod 7) = 6) := by
  refine ⟨fun K _ => ⟨?_, isEigenvalue_J⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide⟩
  · simp [Matrix.charpoly_fin_two, J, Matrix.trace_fin_two, Matrix.det_fin_two]
  · ext l
    simp only [Set.mem_ofPred_eq, isEigenvalue_J, Set.mem_empty_iff_false, iff_false]
    positivity
  · ext l
    have e : l ^ 2 + 1 = (l - Complex.I) * (l + Complex.I) := by
      linear_combination Complex.I_sq
    rw [Set.mem_ofPred_eq, isEigenvalue_J, e, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
    simp
  · ext l
    rw [Set.mem_ofPred_eq, isEigenvalue_J, Set.mem_singleton_iff]
    revert l; decide
  · ext l
    rw [Set.mem_ofPred_eq, isEigenvalue_J, Set.mem_empty_iff_false]
    revert l; decide
  · ext l
    rw [Set.mem_ofPred_eq, isEigenvalue_J, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert l; decide
  · ext l
    simp only [Set.mem_ofPred_eq, isEigenvalue_J, Set.mem_empty_iff_false, iff_false]
    positivity
  · ext s
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert s; decide

/-- The operator `P(x, y, z) = (z, x, y)` on the columns with three entries in `K`. -/
def P (K : Type*) [Field K] : (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  Matrix.mulVecLin !![0, 0, 1; 1, 0, 0; 0, 1, 0]

/-- Over every field the eigenvalues of `P` are the zeros of `(t - 1)(t² + t + 1)`. -/
theorem isEigenvalue_P {K : Type*} [Field K] (l : K) :
    IsEigenvalue (P K) l ↔ (l - 1) * (l ^ 2 + l + 1) = 0 := by
  rw [P, isEigenvalue_matrix_iff]
  have e : (l • (1 : Matrix (Fin 3) (Fin 3) K) - !![0, 0, 1; 1, 0, 0; 0, 1, 0]).det
      = (l - 1) * (l ^ 2 + l + 1) := by
    simp [Matrix.det_fin_three]; ring
  rw [e]

/-- **Three in a circle.** Over every field `P(x, y, z) = (z, x, y)` has the characteristic polynomial
`t³ - 1 = (t - 1)(t² + t + 1)`. The number of its eigenvalues is `1` over the real numbers, `3` over the
complex numbers, `3` modulo `7` and `1` modulo `3`. The second factor has no real zero, exactly two
complex ones, and exactly the zeros `2` and `4` modulo `7`. Modulo `3` one has `t³ - 1 = (t - 1)³`. -/
theorem three_in_a_circle :
    (∀ (K : Type*) [Field K], (∀ x y z, P K ![x, y, z] = ![z, x, y]) ∧
      (P K).charpoly = X ^ 3 - 1 ∧ (X ^ 3 - 1 : K[X]) = (X - 1) * (X ^ 2 + X + 1)) ∧
    ({l | IsEigenvalue (P ℝ) l}.ncard = 1 ∧ {l | IsEigenvalue (P ℂ) l}.ncard = 3 ∧
      ({l | IsEigenvalue (P (ZMod 7)) l}.ncard = 3) ∧
      ({l | IsEigenvalue (P (ZMod 3)) l}.ncard = 1)) ∧
    (∀ t : ℝ, t ^ 2 + t + 1 ≠ 0) ∧ {t : ℂ | t ^ 2 + t + 1 = 0}.ncard = 2 ∧
    {t : ZMod 7 | t ^ 2 + t + 1 = 0} = {2, 4} ∧
    ((X ^ 3 - 1 : (ZMod 3)[X]) = (X - 1) ^ 3 ∧ {l | IsEigenvalue (P (ZMod 3)) l} = {1}) := by
  have noReal : ∀ t : ℝ, t ^ 2 + t + 1 ≠ 0 := fun t h => by nlinarith [sq_nonneg (t + 1 / 2)]
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h30 : ((√3 : ℝ) : ℂ) ≠ 0 := by simp
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a = (-1 + √3 * Complex.I) / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℂ, b = (-1 - √3 * Complex.I) / 2 := ⟨_, rfl⟩
  have hab : a ≠ b := by
    intro h
    have : ((√3 : ℝ) : ℂ) * Complex.I = 0 := by rw [ha, hb] at h; linear_combination h
    exact mul_ne_zero h30 Complex.I_ne_zero this
  have fac : ∀ t : ℂ, t ^ 2 + t + 1 = (t - a) * (t - b) := by
    intro t
    rw [ha, hb]
    linear_combination (1 / 4 : ℂ) * (√3 : ℂ) ^ 2 * Complex.I_sq - (1 / 4 : ℂ) * h3
  have quad : {t : ℂ | t ^ 2 + t + 1 = 0} = {a, b} := by
    ext t
    rw [Set.mem_ofPred_eq, fac, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    simp
  have one_ne : ∀ c : ℂ, c ^ 2 + c + 1 = 0 → 1 ≠ c := by
    rintro c h rfl
    norm_num at h
  have setC : {l | IsEigenvalue (P ℂ) l} = {1, a, b} := by
    ext t
    rw [Set.mem_ofPred_eq, isEigenvalue_P, fac, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero,
      sub_eq_zero]
    simp
  have setR : {l | IsEigenvalue (P ℝ) l} = {1} := by
    ext t
    rw [Set.mem_ofPred_eq, isEigenvalue_P, mul_eq_zero, or_iff_left (noReal t), sub_eq_zero]
    simp
  refine ⟨fun K _ => ⟨fun x y z => ?_, ?_, by ring⟩, ⟨?_, ?_, ?_, ?_⟩, noReal, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · rw [P, Matrix.charpoly_mulVecLin]
    simp [Matrix.charpoly, Matrix.det_fin_three]
    ring
  · rw [setR, Set.ncard_singleton]
  · rw [setC]
    exact Set.ncard_eq_three.2 ⟨1, a, b, one_ne a (by rw [fac]; ring), one_ne b (by rw [fac]; ring),
      hab, rfl⟩
  · refine Set.ncard_eq_three.2 ⟨1, 2, 4, by decide, by decide, by decide, ?_⟩
    ext l
    simp only [Set.mem_ofPred_eq, isEigenvalue_P, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert l; decide
  · refine Set.ncard_eq_one.2 ⟨1, ?_⟩
    ext l
    simp only [Set.mem_ofPred_eq, isEigenvalue_P, Set.mem_singleton_iff]
    revert l; decide
  · rw [quad]; exact Set.ncard_pair hab
  · ext t
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert t; decide
  · rw [sub_pow_char, one_pow]
  · ext l
    simp only [Set.mem_ofPred_eq, isEigenvalue_P, Set.mem_singleton_iff]
    revert l; decide

/-- The coordinates of `ℝ^(2k)` are taken in pairs, and each pair is turned by a right angle:
`(x, y)` becomes `(y, -x)`. The pair number `a` has the places `2a` and `2a + 1`. -/
def turnPairs (k : ℕ) : (Fin (k * 2) → ℝ) →ₗ[ℝ] (Fin (k * 2) → ℝ) where
  toFun x i :=
    let p := finProdFinEquiv.symm i
    if p.2 = 0 then x (finProdFinEquiv (p.1, 1)) else -x (finProdFinEquiv (p.1, 0))
  map_add' x y := by
    ext i; dsimp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c x := by
    ext i; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

/-- What `turnPairs` does to each pair of coordinates. -/
theorem turnPairs_apply (k : ℕ) (x : Fin (k * 2) → ℝ) (a : Fin k) :
    turnPairs k x (finProdFinEquiv (a, 0)) = x (finProdFinEquiv (a, 1)) ∧
    turnPairs k x (finProdFinEquiv (a, 1)) = -x (finProdFinEquiv (a, 0)) := by
  constructor <;> simp only [turnPairs, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply] <;> simp

/-- Turning the coordinates in pairs keeps no line. -/
theorem turnPairs_no_eigenvalue (k : ℕ) (l : ℝ) : ¬ IsEigenvalue (turnPairs k) l := by
  rintro ⟨x, hx, h⟩
  apply hx
  have key : ∀ a : Fin k, x (finProdFinEquiv (a, 0)) = 0 ∧ x (finProdFinEquiv (a, 1)) = 0 := by
    intro a
    have h0 := (turnPairs_apply k x a).1
    have h1 := (turnPairs_apply k x a).2
    rw [h, Pi.smul_apply, smul_eq_mul] at h0 h1
    have h2 : (l ^ 2 + 1) * x (finProdFinEquiv (a, 0)) = 0 := by
      linear_combination l * h0 + h1
    have h3 : x (finProdFinEquiv (a, 0)) = 0 :=
      (mul_eq_zero.1 h2).resolve_left (by positivity)
    exact ⟨h3, by rw [← h0, h3, mul_zero]⟩
  ext i
  obtain ⟨⟨a, j⟩, rfl⟩ := finProdFinEquiv.surjective i
  fin_cases j
  exacts [(key a).1, (key a).2]

/-- Every operator on a complex space of finite dimension other than `{0}` has an eigenvalue. -/
theorem complex_eigenvalue {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Nontrivial V] (T : V →ₗ[ℂ] V) : ∃ l, IsEigenvalue T l := by
  obtain ⟨l, hl⟩ := Module.End.exists_eigenvalue T
  exact ⟨l, (isEigenvalue_iff T l).2 hl⟩

/-- **On which spaces must every operator have an eigenvalue?** On `ℂ⁵` and on the complex polynomials
of degree at most `10` every operator has one, as on every complex space of finite dimension other than
`{0}`. On all complex polynomials multiplication by `t` has none. On `ℝ⁴` the operator that turns the
first two and the last two coordinates by a right angle has none. On a complex space with the single
vector `0` no operator has one. -/
theorem must_there_be_one :
    (∀ T : (Fin 5 → ℂ) →ₗ[ℂ] (Fin 5 → ℂ), ∃ l, IsEigenvalue T l) ∧
    (∀ l, ¬ IsEigenvalue (LinearMap.mulLeft ℂ (X : ℂ[X])) l) ∧
    (∃ T : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ),
      (∀ a b c d, T ![a, b, c, d] = ![b, -a, d, -c]) ∧ ∀ l, ¬ IsEigenvalue T l) ∧
    (∀ T : degreeLE ℂ 10 →ₗ[ℂ] degreeLE ℂ 10, ∃ l, IsEigenvalue T l) ∧
    (∀ (V : Type*) [AddCommGroup V] [Module ℂ V] [Subsingleton V] (T : V →ₗ[ℂ] V) (l : ℂ),
      ¬ IsEigenvalue T l) ∧
    ∀ (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
      (T : V →ₗ[ℂ] V), ∃ l, IsEigenvalue T l := by
  refine ⟨fun T => complex_eigenvalue T, ?_, ⟨turnPairs 2, ?_, turnPairs_no_eigenvalue 2⟩, ?_, ?_,
    fun V _ _ _ _ T => complex_eigenvalue T⟩
  · rintro l ⟨f, hf, h⟩
    have h' : X * f = C l * f := by simpa [smul_eq_C_mul] using h
    exact X_sub_C_ne_zero l (sub_eq_zero.2 (mul_right_cancel₀ hf h'))
  · intro a b c d
    ext i
    fin_cases i
    exacts [(turnPairs_apply 2 ![a, b, c, d] 0).1, (turnPairs_apply 2 ![a, b, c, d] 0).2,
      (turnPairs_apply 2 ![a, b, c, d] 1).1, (turnPairs_apply 2 ![a, b, c, d] 1).2]
  · have e : degreeLE ℂ 10 = degreeLT ℂ 11 := by
      ext f
      rw [mem_degreeLE, mem_degreeLT]
      by_cases hf : f = 0
      · simpa [hf] using WithBot.bot_lt_coe (11 : ℕ)
      · rw [degree_eq_natDegree hf]
        norm_cast
        omega
    have : FiniteDimensional ℂ (degreeLE ℂ 10) := by
      rw [e]; exact Module.Finite.equiv (degreeLTEquiv ℂ 11).symm
    have : Nontrivial (degreeLE ℂ 10) :=
      ⟨⟨⟨1, mem_degreeLE.2 (degree_one_le.trans (by norm_num))⟩, 0, fun h =>
        one_ne_zero (congrArg Subtype.val h)⟩⟩
    exact fun T => complex_eigenvalue T
  · rintro V _ _ _ T l ⟨v, hv, -⟩
    exact hv (Subsingleton.elim _ _)

/-- The operator `T(x, y) = (3x - 2y, x + y)` on the columns with two entries in `K`. -/
def T (K : Type*) [Field K] : Module.End K (Fin 2 → K) := Matrix.mulVecLin !![3, -2; 1, 1]

/-- The matrix of `T` gives the formula of the drill. -/
theorem T_apply {K : Type*} [Field K] (x y : K) : T K ![x, y] = ![3 * x - 2 * y, x + y] := by
  ext i
  fin_cases i <;> simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- **The first relation.** On the real plane `Tv = (3, 1)` and `T²v = (7, 4)` for `v = (1, 0)`, and
`T²v = p Tv + q v` holds for `p = 4`, `q = -5` and for no other numbers. So `(T² - 4T + 5)v = 0`. The
complex zeros of `t² - 4t + 5` are exactly `2 + i` and `2 - i`, and these are exactly the eigenvalues
of `T` over the complex numbers. -/
theorem first_relation :
    (∀ (K : Type*) [Field K] (x y : K), T K ![x, y] = ![3 * x - 2 * y, x + y]) ∧
    (T ℝ ![1, 0] = ![3, 1] ∧ (T ℝ ^ 2) ![1, 0] = ![7, 4]) ∧
    (∀ p q : ℝ, (T ℝ ^ 2) ![1, 0] = p • T ℝ ![1, 0] + q • ![1, 0] ↔ p = 4 ∧ q = -5) ∧
    (T ℝ ^ 2 - (4 : ℝ) • T ℝ + (5 : ℝ) • 1 : Module.End ℝ (Fin 2 → ℝ)) ![1, 0] = 0 ∧
    {t : ℂ | t ^ 2 - 4 * t + 5 = 0} = {2 + Complex.I, 2 - Complex.I} ∧
    {l | IsEigenvalue (T ℂ) l} = {2 + Complex.I, 2 - Complex.I} := by
  have h1 : T ℝ ![1, 0] = ![3, 1] := by rw [T_apply]; norm_num
  have h2 : (T ℝ ^ 2) ![1, 0] = ![7, 4] := by
    rw [pow_two, mul_apply_eq_comp, h1, T_apply]; norm_num
  have roots : {t : ℂ | t ^ 2 - 4 * t + 5 = 0} = {2 + Complex.I, 2 - Complex.I} := by
    ext t
    have e : t ^ 2 - 4 * t + 5 = (t - (2 + Complex.I)) * (t - (2 - Complex.I)) := by
      linear_combination Complex.I_sq
    rw [Set.mem_ofPred_eq, e, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    simp
  refine ⟨fun K _ => T_apply, ⟨h1, h2⟩, fun p q => ?_, ?_, roots, ?_⟩
  · rw [h1, h2]
    constructor
    · intro h
      have a := congrFun h 0
      have b := congrFun h 1
      simp at a b
      constructor <;> linarith
    · rintro ⟨rfl, rfl⟩
      ext i; fin_cases i <;> norm_num
  · rw [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, h1, h2]
    ext i; fin_cases i <;> norm_num
  · rw [← roots]
    ext l
    have e : (l • (1 : Matrix (Fin 2) (Fin 2) ℂ) - !![3, -2; 1, 1]).det = l ^ 2 - 4 * l + 5 := by
      simp [Matrix.det_fin_two]; ring
    rw [Set.mem_ofPred_eq, T, isEigenvalue_matrix_iff, e, Set.mem_ofPred_eq]

/-- The complex column `u + iw` with the real part `u` and the imaginary part `w`. -/
def cplx {n : Type*} (u w : n → ℝ) : n → ℂ := fun j => (u j : ℂ) + Complex.I * (w j : ℂ)

/-- A real matrix acts on `u + iw` by acting on `u` and on `w`. -/
theorem mulVec_cplx {n : Type*} [Fintype n] (A : Matrix n n ℝ) (u w : n → ℝ) :
    (A.map Complex.ofReal).mulVec (cplx u w) = cplx (A.mulVec u) (A.mulVec w) := by
  ext j
  simp only [Matrix.mulVec, dotProduct, cplx, Matrix.map_apply, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **From a complex eigenvector to a real plane.** Let `A` be a real square matrix of any size with
`A(u + iw) = (3 + 2i)(u + iw)`. Then `Au = 3u - 2w` and `Aw = 2u + 3w`, and `A` maps the real span of
`u` and `w` into itself. If moreover `u + iw ≠ 0`, then `u` and `w` are independent, and the four
numbers are the only ones. Without this condition they are not determined: for `u = w = 0` the equation
holds, and all numbers fit. The last part says that the hypotheses can be met with `u + iw ≠ 0`. -/
theorem from_complex_to_real :
    (∀ {n : Type*} [Fintype n] (A : Matrix n n ℝ) (u w : n → ℝ),
      (A.map Complex.ofReal).mulVec (cplx u w) = (3 + 2 * Complex.I) • cplx u w →
      (A.mulVec u = (3 : ℝ) • u + (-2 : ℝ) • w ∧ A.mulVec w = (2 : ℝ) • u + (3 : ℝ) • w) ∧
      (∀ x ∈ Submodule.span ℝ {u, w}, A.mulVec x ∈ Submodule.span ℝ {u, w}) ∧
      (cplx u w ≠ 0 → LinearIndependent ℝ ![u, w] ∧
        ∀ p q r s : ℝ, (A.mulVec u = p • u + q • w ∧ A.mulVec w = r • u + s • w) ↔
          (p = 3 ∧ q = -2 ∧ r = 2 ∧ s = 3))) ∧
    (∀ {n : Type*} [Fintype n] (A : Matrix n n ℝ),
      (A.map Complex.ofReal).mulVec (cplx 0 0) = (3 + 2 * Complex.I) • cplx 0 0 ∧
      ∀ p q : ℝ, A.mulVec 0 = p • (0 : n → ℝ) + q • (0 : n → ℝ)) ∧
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (u w : Fin 2 → ℝ), cplx u w ≠ 0 ∧
      (A.map Complex.ofReal).mulVec (cplx u w) = (3 + 2 * Complex.I) • cplx u w := by
  refine ⟨?_, ?_, ?_⟩
  · intro n _ A u w h
    rw [mulVec_cplx] at h
    have hu : A.mulVec u = (3 : ℝ) • u + (-2 : ℝ) • w := by
      ext j
      have := congrArg Complex.re (congrFun h j)
      simp [cplx] at this
      simp [this]; ring
    have hw : A.mulVec w = (2 : ℝ) • u + (3 : ℝ) • w := by
      ext j
      have := congrArg Complex.im (congrFun h j)
      simp [cplx] at this
      simp [this]; ring
    refine ⟨⟨hu, hw⟩, ?_, ?_⟩
    · intro x hx
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hx
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hu, hw]
      exact Submodule.mem_span_pair.2 ⟨a * 3 + b * 2, a * (-2) + b * 3, by module⟩
    · intro h0
      have li : LinearIndependent ℝ ![u, w] := by
        rw [LinearIndependent.pair_iff]
        intro a b hab
        have h1 : a • ((3 : ℝ) • u + (-2 : ℝ) • w) + b • ((2 : ℝ) • u + (3 : ℝ) • w) = 0 := by
          rw [← hu, ← hw, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_add, hab,
            Matrix.mulVec_zero]
        have h2 : b • u - a • w = 0 := by
          linear_combination (norm := module) (1 / 2 : ℝ) • h1 - (3 / 2 : ℝ) • hab
        have hsu : (a ^ 2 + b ^ 2) • u = 0 := by
          linear_combination (norm := module) a • hab + b • h2
        have hsw : (a ^ 2 + b ^ 2) • w = 0 := by
          linear_combination (norm := module) b • hab - a • h2
        have hs : a ^ 2 + b ^ 2 = 0 := by
          by_contra hne
          refine h0 ?_
          have eu : u = 0 := (smul_eq_zero.1 hsu).resolve_left hne
          have ew : w = 0 := (smul_eq_zero.1 hsw).resolve_left hne
          ext j; simp [cplx, eu, ew]
        constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]
      refine ⟨li, fun p q r s => ⟨?_, ?_⟩⟩
      · rintro ⟨e1, e2⟩
        have z1 : (p - 3) • u + (q + 2) • w = 0 := by
          linear_combination (norm := module) hu - e1
        have z2 : (r - 2) • u + (s - 3) • w = 0 := by
          linear_combination (norm := module) hw - e2
        obtain ⟨a1, a2⟩ := LinearIndependent.pair_iff.1 li _ _ z1
        obtain ⟨a3, a4⟩ := LinearIndependent.pair_iff.1 li _ _ z2
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · rintro ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨hu, hw⟩
  · intro n _ A
    have z : cplx (0 : n → ℝ) 0 = 0 := by ext j; simp [cplx]
    exact ⟨by rw [z, Matrix.mulVec_zero, smul_zero], fun p q => by simp⟩
  · refine ⟨!![3, 2; -2, 3], ![1, 0], ![0, 1], fun h => ?_, ?_⟩
    · simpa [cplx] using congrFun h 0
    · rw [mulVec_cplx]
      ext j
      fin_cases j <;> apply Complex.ext <;> simp [cplx, Matrix.mulVec, dotProduct]

/-- A real polynomial of odd degree has a real zero. -/
theorem real_root_of_odd (p : ℝ[X]) (hp : Odd p.natDegree) : ∃ x, p.IsRoot x := by
  refine exists_root_of_odd_natDegree_irreducible_imp_natDegree_eq_one ?_ p hp
  rintro q - ⟨m, hm⟩ hi
  have := hi.natDegree_le_two
  omega

/-- **For which `n` does every operator on `ℝⁿ` keep a line?** Exactly for the odd `n`. So `1`, `3` and
`5` belong to the answer, and `2` and `4` do not. For odd `n` the characteristic polynomial has the odd
degree `n`, and every real polynomial of odd degree has a real zero. For even `n` the operator that
turns the coordinates in pairs by a right angle keeps no line. -/
theorem which_dimensions :
    ((∀ T : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ), ∃ l, IsEigenvalue T l) ∧
      (¬ ∀ T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ), ∃ l, IsEigenvalue T l) ∧
      (∀ T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ), ∃ l, IsEigenvalue T l) ∧
      (¬ ∀ T : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ), ∃ l, IsEigenvalue T l) ∧
      ∀ T : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ), ∃ l, IsEigenvalue T l) ∧
    (∀ n : ℕ, (∀ T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ), ∃ l, IsEigenvalue T l) ↔ Odd n) ∧
    (∀ (n : ℕ) (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)), T.charpoly.natDegree = n) ∧
    (∀ p : ℝ[X], Odd p.natDegree → ∃ x, p.IsRoot x) ∧
    ∀ (k : ℕ) (x : Fin (k * 2) → ℝ),
      (∀ a : Fin k, turnPairs k x (finProdFinEquiv (a, 0)) = x (finProdFinEquiv (a, 1)) ∧
        turnPairs k x (finProdFinEquiv (a, 1)) = -x (finProdFinEquiv (a, 0))) ∧
      ∀ l, ¬ IsEigenvalue (turnPairs k) l := by
  have deg : ∀ (n : ℕ) (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)), T.charpoly.natDegree = n := by
    intro n T
    rw [LinearMap.charpoly_natDegree, Module.finrank_fin_fun]
  have key : ∀ n : ℕ, (∀ T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ), ∃ l, IsEigenvalue T l) ↔ Odd n := by
    intro n
    constructor
    · intro h
      by_contra hn
      obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.1 hn
      obtain ⟨m, hm⟩ : ∃ m, m = k + k := ⟨_, rfl⟩
      rw [← hm] at h
      obtain rfl : m = k * 2 := by omega
      obtain ⟨l, hl⟩ := h (turnPairs k)
      exact turnPairs_no_eigenvalue k l hl
    · intro hn T
      obtain ⟨l, hl⟩ := real_root_of_odd T.charpoly (by rwa [deg])
      exact ⟨l, (isEigenvalue_iff T l).2 ((Module.End.hasEigenvalue_iff_isRoot_charpoly T l).2 hl)⟩
  refine ⟨⟨(key 1).2 (by decide), fun h => ?_, (key 3).2 (by decide), fun h => ?_,
    (key 5).2 (by decide)⟩, key, deg, real_root_of_odd,
    fun k x => ⟨turnPairs_apply k x, turnPairs_no_eigenvalue k⟩⟩
  · exact absurd ((key 2).1 h) (by decide)
  · exact absurd ((key 4).1 h) (by decide)

/-- **From one product to the other.** Let `A` and `B` be real `3` by `3` matrices for which `AB` has the
characteristic polynomial `t(t - 1)(t - 4)`. Then `BA` has the same one, which is `t³ - 5t² + 4t`. Its
eigenvalues are exactly `0, 1, 4`, the largest is `4`, the trace is `5` and the determinant is `0`. The
last part says that there are such matrices. -/
theorem from_one_to_the_other :
    (∀ A B : Matrix (Fin 3) (Fin 3) ℝ, (A * B).charpoly = X * (X - 1) * (X - 4) →
      ((B * A).charpoly = X * (X - 1) * (X - 4) ∧ (B * A).charpoly = X ^ 3 - 5 * X ^ 2 + 4 * X) ∧
      {l | IsEigenvalue (B * A).mulVecLin l} = {0, 1, 4} ∧
      IsGreatest {l | IsEigenvalue (B * A).mulVecLin l} 4 ∧
      (B * A).trace = 5 ∧ (B * A).det = 0) ∧
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, (A * B).charpoly = X * (X - 1) * (X - 4) := by
  have c4 : (C (4 : ℝ) : ℝ[X]) = 4 := rfl
  have c5 : (C (5 : ℝ) : ℝ[X]) = 5 := rfl
  constructor
  · intro A B h
    rw [Matrix.charpoly_mul_comm] at h
    have h' : (B * A).charpoly = X ^ 3 - 5 * X ^ 2 + 4 * X := by rw [h]; ring
    have hs : {l | IsEigenvalue (B * A).mulVecLin l} = {0, 1, 4} := by
      ext l
      rw [Set.mem_ofPred_eq, isEigenvalue_iff, Module.End.hasEigenvalue_iff_isRoot_charpoly,
        Matrix.charpoly_mulVecLin, h, IsRoot.def, ← c4]
      simp [sub_eq_zero, or_assoc]
    refine ⟨⟨h, h'⟩, hs, ?_, ?_, ?_⟩
    · rw [hs]
      refine ⟨by simp, ?_⟩
      rintro x (rfl | rfl | rfl) <;> norm_num
    · rw [Matrix.trace_eq_neg_charpoly_coeff, h', ← c4, ← c5]
      simp [coeff_X_pow]
    · rw [Matrix.det_eq_sign_charpoly_coeff, h']
      simp
  · refine ⟨1, !![0, 0, 0; 0, 1, 0; 0, 0, 4], ?_⟩
    simp [Matrix.charpoly, Matrix.det_fin_three, c4]

/-- **What is shared by `AB` and `BA`?** For square matrices of the same size over a field: they have
the same characteristic polynomial and the same eigenvalues, and if `A` is invertible, then
`BA = A⁻¹(AB)A`, so there is an invertible `P` as in the drill. Over every field the matrices with the
rows `(1, 0), (0, 0)` and `(0, 1), (0, 0)` refute the other two sentences: `BA = 0`, but `AB = B ≠ 0`;
every nonzero column is an eigenvector of `BA`, but `(0, 1)` is none of `AB`. For the same two matrices
no invertible `P` has `BA = P⁻¹(AB)P`, although the characteristic polynomials agree. -/
theorem what_is_shared (K : Type*) [Field K] :
    (∀ {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n K),
      (A * B).charpoly = (B * A).charpoly ∧
      (∀ l, IsEigenvalue (A * B).mulVecLin l ↔ IsEigenvalue (B * A).mulVecLin l) ∧
      (IsUnit A → B * A = A⁻¹ * (A * B) * A ∧
        ∃ P : Matrix n n K, IsUnit P ∧ B * A = P⁻¹ * (A * B) * P)) ∧
    ∃ A B : Matrix (Fin 2) (Fin 2) K, A = !![1, 0; 0, 0] ∧ B = !![0, 1; 0, 0] ∧
      (B * A = 0 ∧ A * B = B ∧ A * B ≠ 0) ∧
      (∀ v, v ≠ 0 → ∃ l, IsEigenvector (B * A).mulVecLin l v) ∧
      (![0, 1] ≠ (0 : Fin 2 → K) ∧ ¬ ∃ l, IsEigenvector (A * B).mulVecLin l ![0, 1]) ∧
      ¬ ∃ P : Matrix (Fin 2) (Fin 2) K, IsUnit P ∧ B * A = P⁻¹ * (A * B) * P := by
  constructor
  · intro n _ _ A B
    have hc := Matrix.charpoly_mul_comm A B
    have hP : IsUnit A → B * A = A⁻¹ * (A * B) * A := fun hA => by
      rw [Matrix.nonsing_inv_mul_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det A).1 hA)]
    refine ⟨hc, fun l => ?_, fun hA => ⟨hP hA, A, hA, hP hA⟩⟩
    rw [isEigenvalue_iff, isEigenvalue_iff, Module.End.hasEigenvalue_iff_isRoot_charpoly,
      Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_mulVecLin,
      Matrix.charpoly_mulVecLin, hc]
  · have hBA : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) K) * !![1, 0; 0, 0] = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hAB : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) K) * !![0, 1; 0, 0] = !![0, 1; 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hB : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) K) ≠ 0 := fun h => by
      simpa using congrFun (congrFun h 0) 1
    refine ⟨_, _, rfl, rfl, ⟨hBA, hAB, by rwa [hAB]⟩, fun v hv => ⟨0, hv, ?_⟩, ⟨fun h => ?_, ?_⟩, ?_⟩
    · rw [hBA]; simp
    · simpa using congrFun h 1
    · rintro ⟨l, -, h⟩
      rw [hAB] at h
      simpa [Matrix.mulVec, dotProduct] using congrFun h 0
    · rintro ⟨P, hP, h⟩
      have hd := (Matrix.isUnit_iff_isUnit_det P).1 hP
      rw [hBA, hAB] at h
      refine hB ?_
      calc (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) K)
          = P * (P⁻¹ * !![0, 1; 0, 0] * P) * P⁻¹ := by
            rw [Matrix.mul_assoc P⁻¹, Matrix.mul_nonsing_inv_cancel_left _ _ hd,
              Matrix.mul_nonsing_inv_cancel_right _ _ hd]
        _ = 0 := by rw [← h]; simp

end Arche.Drills.Items.QuarterTurn
