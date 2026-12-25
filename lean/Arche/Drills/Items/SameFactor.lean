import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.SameFactor

/-!
Certificates for the drills of `library/drills/dev.lin.det.maps.same-factor.yaml`.

`LinearMap.det T` and `LinearMap.trace ℝ V T` are the determinant and the trace of a linear map `T` from
`V` to itself, and `LinearMap.toMatrix b c T` is the matrix of `T` with respect to the bases `b` (source)
and `c` (target). Basis vectors, rows and columns are counted from `0`. The plane and the space with right
angles are real inner product spaces `E` of dimension `2` and `3`. The polynomials of degree at most `n`
are `degreeLT ℝ (n + 1)`, and `degreeLT.basis` is the basis `1, X, X², …`.
-/

open Module Matrix Polynomial

/-! ### One factor -/

/-- The area with a sign of the parallelogram with the sides `v` and `w` in the real plane. -/
def area (v w : Fin 2 → ℝ) : ℝ := v 0 * w 1 - v 1 * w 0

/-- Drill `dev.lin.det.maps.same-factor/one-parallelogram-tells`. If `T` sends the sides `v, w` of one
parallelogram of area `2` to the sides of one of area `-6`, then `det T = -3`, and every parallelogram of
area `5` becomes one of area `-15`. The other parts are the explanation and the note: `T` multiplies all
areas by `det T`; one parallelogram that is not flat gives this number; and there is such a `T`. -/
theorem one_parallelogram_tells :
    (∀ (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) (v w : Fin 2 → ℝ),
      area v w = 2 → area (T v) (T w) = -6 →
      LinearMap.det T = -3 ∧ ∀ x y, area x y = 5 → area (T x) (T y) = -15) ∧
    (∀ (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) (x y : Fin 2 → ℝ),
      area (T x) (T y) = LinearMap.det T * area x y) ∧
    (∀ (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) (v w : Fin 2 → ℝ), area v w ≠ 0 →
      LinearMap.det T = area (T v) (T w) / area v w) ∧
    ∃ (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) (v w : Fin 2 → ℝ),
      area v w = 2 ∧ area (T v) (T w) = -6 := by
  have all (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) (x y : Fin 2 → ℝ) :
      area (T x) (T y) = LinearMap.det T * area x y := by
    obtain ⟨A, rfl⟩ : ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.mulVecLin = T := Matrix.toLin'.surjective T
    rw [Matrix.det_mulVecLin, Matrix.det_fin_two]
    simp only [area, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  refine ⟨fun T v w h h' => ?_, all, fun T v w h => ?_,
    Matrix.mulVecLin !![1, 0; 0, -3], ![2, 0], ![0, 1], ?_, ?_⟩
  · have d : LinearMap.det T = -3 := by
      have := all T v w
      rw [h, h'] at this
      linarith
    exact ⟨d, fun x y hxy => by rw [all, d, hxy]; norm_num⟩
  · rw [all, mul_div_cancel_right₀ _ h]
  · simp [area]
  · simp [area, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num

/-! ### Helpers: diagonal matrices and polynomials -/

/-- If `T` multiplies each basis vector by a number, its matrix is diagonal with these numbers. -/
lemma toMatrix_diag {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ V) (T : V →ₗ[ℝ] V) (d : ι → ℝ) (h : ∀ j, T (b j) = d j • b j) :
    LinearMap.toMatrix b b T = Matrix.diagonal d := by
  ext i j
  rw [LinearMap.toMatrix_apply, h, map_smul, _root_.smul_apply, Basis.repr_self,
    Finsupp.single_apply, Matrix.diagonal_apply]
  by_cases e : i = j
  · subst e; simp
  · simp [e]

/-- A basis of `K` and a basis of its orthogonal complement make a basis of the whole space. -/
lemma adapted {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Submodule ℝ E) (m n : ℕ) (hK : finrank ℝ K = m) (hE : finrank ℝ E = m + n) :
    ∃ b : Basis (Fin (m + n)) ℝ E,
      (∀ i, b (Fin.castAdd n i) ∈ K) ∧ ∀ j, b (Fin.natAdd m j) ∈ Kᗮ := by
  have hK' : finrank ℝ Kᗮ = n := by
    have := K.finrank_add_finrank_orthogonal; omega
  refine ⟨(((finBasisOfFinrankEq ℝ K hK).prod (finBasisOfFinrankEq ℝ Kᗮ hK')).map
    (Submodule.prodEquivOfIsCompl K Kᗮ K.isCompl_orthogonal)).reindex
      finSumFinEquiv, fun i => ?_, fun j => ?_⟩ <;> simp

/-- The space `degreeLT ℝ (n + 1)` consists of the polynomials of degree at most `n`. -/
lemma mem_upTo (n : ℕ) (p : ℝ[X]) : p ∈ degreeLT ℝ (n + 1) ↔ p.natDegree ≤ n := by
  rw [degreeLT_succ_eq_degreeLE, mem_degreeLE, natDegree_le_iff_degree_le]

/-- The map `p(X) ↦ p(2X)` on the real polynomials of degree at most `2`. -/
noncomputable def double : degreeLT ℝ 3 →ₗ[ℝ] degreeLT ℝ 3 :=
  (aeval (C 2 * X : ℝ[X])).toLinearMap.restrict fun p hp => by
    rw [mem_upTo 2] at hp ⊢
    have h : (p.comp (C 2 * X)).natDegree ≤ p.natDegree * (C 2 * X : ℝ[X]).natDegree :=
      natDegree_comp_le
    have h1 : (C 2 * X : ℝ[X]).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
    change (p.comp (C 2 * X)).natDegree ≤ 2
    nlinarith

/-- `double` sends `p(X)` to `p(2X)`. -/
lemma double_apply (p : degreeLT ℝ 3) : (double p : ℝ[X]) = (p : ℝ[X]).comp (C 2 * X) := rfl

/-- In the basis `1, X, X²` the map `p(X) ↦ p(2X)` has the diagonal `1, 2, 4` and zeros elsewhere. -/
lemma double_matrix : LinearMap.toMatrix (degreeLT.basis ℝ 3) (degreeLT.basis ℝ 3) double =
    Matrix.diagonal ![1, 2, 4] := by
  refine toMatrix_diag _ _ _ fun j => Subtype.ext ?_
  rw [double_apply]
  have c4 : (C 4 : ℝ[X]) = C 2 ^ 2 := by rw [← C_pow]; norm_num
  fin_cases j <;> simp [smul_eq_C_mul, mul_pow, c4]

/-- The derivative, on the real polynomials of degree at most `3`. -/
noncomputable def deriv4 : degreeLT ℝ 4 →ₗ[ℝ] degreeLT ℝ 4 :=
  (derivative (R := ℝ)).restrict fun p hp => by
    rw [mem_degreeLT] at hp ⊢
    exact degree_derivative_le.trans_lt hp

/-- A linear map that sends a vector other than `0` to `0` has the determinant `0`. -/
lemma kills {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (T : V →ₗ[ℝ] V)
    (v : V) (hv : v ≠ 0) (h : T v = 0) : LinearMap.det T = 0 :=
  LinearMap.det_eq_zero_iff_ker_ne_bot.2 fun e =>
    hv ((Submodule.eq_bot_iff _).1 e v (LinearMap.mem_ker.2 h))

/-- Drill `dev.lin.det.maps.same-factor/without-a-matrix`. In every real inner product space of dimension
`2` the reflection in a line `L` through `0` has the determinant `-1` and the projection onto `L` at right
angles has the determinant `0`; and the map `p(X) ↦ p(2X)` on the polynomials of degree at most `2` has
the determinant `8`. The other parts are the explanation: there is a basis with one vector on `L` and one
at right angles to it, and in each such basis the reflection fixes the first and changes the sign of the
second; the projection sends some vector other than `0` to `0`, and a linear map that does this has the
determinant `0`; and the third map has the diagonal `1, 2, 4` in the basis `1, X, X²`. -/
theorem without_a_matrix :
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (L : Submodule ℝ E), finrank ℝ E = 2 → finrank ℝ L = 1 →
      LinearMap.det L.reflection.toLinearMap = -1 ∧
      LinearMap.det L.starProjection.toLinearMap = 0 ∧
      (∃ b : Basis (Fin 2) ℝ E, b 0 ∈ L ∧ b 1 ∈ Lᗮ) ∧
      (∀ b : Basis (Fin 2) ℝ E, b 0 ∈ L → b 1 ∈ Lᗮ →
        L.reflection (b 0) = b 0 ∧ L.reflection (b 1) = -b 1 ∧
        LinearMap.toMatrix b b L.reflection.toLinearMap = Matrix.diagonal ![1, -1]) ∧
      ∃ v : E, v ≠ 0 ∧ L.starProjection v = 0) ∧
    LinearMap.det double = 8 ∧
    (∀ {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (T : V →ₗ[ℝ] V) (v : V),
      v ≠ 0 → T v = 0 → LinearMap.det T = 0) ∧
    (∀ p : ℝ[X], p ∈ degreeLT ℝ 3 ↔ p.natDegree ≤ 2) ∧
    (∀ p : degreeLT ℝ 3, (double p : ℝ[X]) = (p : ℝ[X]).comp (C 2 * X)) ∧
    (∀ i : Fin 3, (degreeLT.basis ℝ 3 i : ℝ[X]) = X ^ (i : ℕ)) ∧
    LinearMap.toMatrix (degreeLT.basis ℝ 3) (degreeLT.basis ℝ 3) double =
      Matrix.diagonal ![1, 2, 4] := by
  refine ⟨fun {E} _ _ _ L hE hL => ?_, ?_, kills, mem_upTo 2, double_apply, fun i => by simp,
    double_matrix⟩
  · obtain ⟨b, h0, h1⟩ := adapted L 1 1 hL hE
    have hb0 : b 0 ∈ L := h0 0
    have hb1 : b 1 ∈ Lᗮ := h1 0
    have fix (b : Basis (Fin 2) ℝ E) (h0 : b 0 ∈ L) (h1 : b 1 ∈ Lᗮ) :
        L.reflection (b 0) = b 0 ∧ L.reflection (b 1) = -b 1 ∧
        LinearMap.toMatrix b b L.reflection.toLinearMap = Matrix.diagonal ![1, -1] := by
      have r0 := L.reflection_mem_subspace_eq_self h0
      have r1 := L.reflection_mem_subspace_orthogonalComplement_eq_neg h1
      refine ⟨r0, r1, toMatrix_diag _ _ _ fun j => ?_⟩
      fin_cases j
      · simpa using r0
      · simpa using r1
    have z : L.starProjection (b 1) = 0 := (L.starProjection_apply_eq_zero_iff).2 hb1
    refine ⟨?_, kills _ (b 1) (b.ne_zero 1) z, ⟨b, hb0, hb1⟩, fix, b 1, b.ne_zero 1, z⟩
    rw [← LinearMap.det_toMatrix b, (fix b hb0 hb1).2.2, Matrix.det_diagonal]
    simp
  · rw [← LinearMap.det_toMatrix (degreeLT.basis ℝ 3), double_matrix, Matrix.det_diagonal]
    simp [Fin.prod_univ_three]; norm_num

/-! ### Maps in a row -/

/-- Drill `dev.lin.det.maps.same-factor/factors-in-a-row`. For all linear maps `S` and `T` of a real space
of dimension `3` to itself with `det S = 2` and `det T = -3`, `T` has exactly one inverse `T'`, and
`det (ST) = -6`, `det (T S T') = 2`, `det (2S) = 16`. The other parts are the explanation: the factors are
multiplied, `det T' = -1/3`, and `det (cS) = c³ det S`. The last part says that there are such `S` and `T`
on every real space of dimension `3`. -/
theorem factors_in_a_row {V : Type*} [AddCommGroup V] [Module ℝ V] (hV : finrank ℝ V = 3) :
    (∀ S T : V →ₗ[ℝ] V, LinearMap.det S = 2 → LinearMap.det T = -3 →
      LinearMap.det (S ∘ₗ T) = -6 ∧
      (∃! T' : V →ₗ[ℝ] V, T ∘ₗ T' = LinearMap.id ∧ T' ∘ₗ T = LinearMap.id) ∧
      (∀ T' : V →ₗ[ℝ] V, T ∘ₗ T' = LinearMap.id →
        LinearMap.det (T ∘ₗ S ∘ₗ T') = 2 ∧ LinearMap.det T' = -1 / 3) ∧
      LinearMap.det ((2 : ℝ) • S) = 16) ∧
    (∀ S T : V →ₗ[ℝ] V, LinearMap.det (S ∘ₗ T) = LinearMap.det S * LinearMap.det T) ∧
    (∀ (c : ℝ) (S : V →ₗ[ℝ] V), LinearMap.det (c • S) = c ^ 3 * LinearMap.det S) ∧
    ∃ S T : V →ₗ[ℝ] V, LinearMap.det S = 2 ∧ LinearMap.det T = -3 := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  have smul (c : ℝ) (S : V →ₗ[ℝ] V) : LinearMap.det (c • S) = c ^ 3 * LinearMap.det S := by
    rw [LinearMap.det_smul, hV]
  refine ⟨fun S T hS hT => ⟨?_, ?_, fun T' h => ?_, ?_⟩, LinearMap.det_comp, smul, ?_⟩
  · rw [LinearMap.det_comp, hS, hT]; norm_num
  · have u : IsUnit (LinearMap.det T) := by rw [hT]; norm_num
    refine ⟨(LinearMap.equivOfDetNeZero T u.ne_zero).symm.toLinearMap, ⟨?_, ?_⟩, fun T' h => ?_⟩
    · ext x; exact (LinearMap.equivOfDetNeZero T u.ne_zero).apply_symm_apply x
    · ext x; exact (LinearMap.equivOfDetNeZero T u.ne_zero).symm_apply_apply x
    · ext x
      exact ((LinearEquiv.symm_apply_eq (LinearMap.equivOfDetNeZero T u.ne_zero)).2
        (LinearMap.congr_fun h.1 x).symm).symm
  · have d : LinearMap.det T' = -1 / 3 := by
      have := congrArg LinearMap.det h
      rw [LinearMap.det_comp, hT, LinearMap.det_id] at this
      linarith
    exact ⟨by rw [LinearMap.det_comp, LinearMap.det_comp, hS, hT, d]; norm_num, d⟩
  · rw [smul, hS]; norm_num
  · let b := finBasisOfFinrankEq ℝ V hV
    refine ⟨Matrix.toLin b b (Matrix.diagonal ![2, 1, 1]),
      Matrix.toLin b b (Matrix.diagonal ![-3, 1, 1]), ?_, ?_⟩ <;>
    · rw [LinearMap.det_toLin, Matrix.det_diagonal]; simp [Fin.prod_univ_three]

/-! ### The trace -/

/-- The trace is the sum of the diagonal entries of the matrix in any basis. -/
lemma trace_sum {V : Type*} [AddCommGroup V] [Module ℝ V] (n : ℕ) (b : Basis (Fin n) ℝ V)
    (T : V →ₗ[ℝ] V) : LinearMap.trace ℝ V T = ∑ i, LinearMap.toMatrix b b T i i :=
  LinearMap.trace_eq_matrix_trace ℝ b T

/-- Drill `dev.lin.det.maps.same-factor/three-traces`. In every real inner product space of dimension `3`
the projection onto a plane `P` through `0` at right angles has the trace `2`; the derivative on the
polynomials of degree at most `3` has the trace `0`; and `p(X) ↦ p(2X)` on those of degree at most `2` has
the trace `7`. The other parts are the question and the explanation: the trace is the sum of the diagonal
in any basis; there is a basis with two vectors in `P` and one at right angles, and in each such basis the
projection has the diagonal `1, 1, 0`; the derivative sends `1` to `0` and `X^(k+1)` to `(k+1) X^k`, and
its diagonal is `0` in the basis `1, X, X², X³`; the third map has the diagonal `1, 2, 4`. -/
theorem three_traces :
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (P : Submodule ℝ E), finrank ℝ E = 3 → finrank ℝ P = 2 →
      LinearMap.trace ℝ E P.starProjection.toLinearMap = 2 ∧
      (∃ b : Basis (Fin 3) ℝ E, b 0 ∈ P ∧ b 1 ∈ P ∧ b 2 ∈ Pᗮ) ∧
      ∀ b : Basis (Fin 3) ℝ E, b 0 ∈ P → b 1 ∈ P → b 2 ∈ Pᗮ →
        LinearMap.toMatrix b b P.starProjection.toLinearMap = Matrix.diagonal ![1, 1, 0]) ∧
    LinearMap.trace ℝ _ deriv4 = 0 ∧
    LinearMap.trace ℝ _ double = 7 ∧
    (∀ {V : Type*} [AddCommGroup V] [Module ℝ V] (n : ℕ) (b : Basis (Fin n) ℝ V) (T : V →ₗ[ℝ] V),
      LinearMap.trace ℝ V T = ∑ i, LinearMap.toMatrix b b T i i) ∧
    (∀ p : ℝ[X], (p ∈ degreeLT ℝ 4 ↔ p.natDegree ≤ 3) ∧ (p ∈ degreeLT ℝ 3 ↔ p.natDegree ≤ 2)) ∧
    (∀ p : degreeLT ℝ 4, (deriv4 p : ℝ[X]) = derivative (p : ℝ[X])) ∧
    (∀ p : degreeLT ℝ 3, (double p : ℝ[X]) = (p : ℝ[X]).comp (C 2 * X)) ∧
    (derivative (1 : ℝ[X]) = 0 ∧
      ∀ k : ℕ, derivative (X ^ (k + 1) : ℝ[X]) = C ((k : ℝ) + 1) * X ^ k) ∧
    ((∀ i : Fin 4, (degreeLT.basis ℝ 4 i : ℝ[X]) = X ^ (i : ℕ)) ∧
      ∀ i, LinearMap.toMatrix (degreeLT.basis ℝ 4) (degreeLT.basis ℝ 4) deriv4 i i = 0) ∧
    ((∀ i : Fin 3, (degreeLT.basis ℝ 3 i : ℝ[X]) = X ^ (i : ℕ)) ∧
      LinearMap.toMatrix (degreeLT.basis ℝ 3) (degreeLT.basis ℝ 3) double =
        Matrix.diagonal ![1, 2, 4]) := by
  have d0 (i : Fin 4) :
      LinearMap.toMatrix (degreeLT.basis ℝ 4) (degreeLT.basis ℝ 4) deriv4 i i = 0 := by
    rw [LinearMap.toMatrix_apply, degreeLT.basis_repr]
    change (derivative (degreeLT.basis ℝ 4 i : ℝ[X])).coeff i = 0
    rw [degreeLT.basis_val, coeff_derivative, coeff_X_pow, ite_eq_right (by omega), zero_mul]
  refine ⟨fun {E} _ _ _ P hE hP => ?_, ?_, ?_, trace_sum, fun p => ⟨mem_upTo 3 p, mem_upTo 2 p⟩,
    fun p => rfl, double_apply, ⟨derivative_one, fun k => ?_⟩, ⟨fun i => by simp, d0⟩,
    fun i => by simp, double_matrix⟩
  · obtain ⟨b, h0, h1⟩ := adapted P 2 1 hP hE
    have mat (b : Basis (Fin 3) ℝ E) (h0 : b 0 ∈ P) (h1 : b 1 ∈ P) (h2 : b 2 ∈ Pᗮ) :
        LinearMap.toMatrix b b P.starProjection.toLinearMap = Matrix.diagonal ![1, 1, 0] := by
      refine toMatrix_diag _ _ _ fun j => ?_
      fin_cases j
      · simpa using Submodule.starProjection_eq_self_iff.2 h0
      · simpa using Submodule.starProjection_eq_self_iff.2 h1
      · simpa using (P.starProjection_apply_eq_zero_iff).2 h2
    refine ⟨?_, ⟨b, h0 0, h0 1, h1 0⟩, mat⟩
    rw [trace_sum 3 b, mat b (h0 0) (h0 1) (h1 0)]
    simp [Fin.sum_univ_three]; norm_num
  · rw [trace_sum 4 (degreeLT.basis ℝ 4)]
    exact Finset.sum_eq_zero fun i _ => d0 i
  · rw [trace_sum 3 (degreeLT.basis ℝ 3), double_matrix]
    simp [Fin.sum_univ_three]; norm_num
  · simp

/-- Drill `dev.lin.det.maps.same-factor/three-factors`. No: `tr(ABC) = tr(BAC)` is not true for all real
2 by 2 matrices. The other parts are the explanation: the three matrices, for which `ABC = C` has the
trace `1` and `BAC = 0`; and `tr(ABC) = tr(BCA)` for all `A, B, C`, because `tr(MN) = tr(NM)`. -/
theorem three_factors :
    (¬ ∀ A B C : Matrix (Fin 2) (Fin 2) ℝ, (A * B * C).trace = (B * A * C).trace) ∧
    ((!![0, 1; 0, 0] * !![0, 0; 1, 0] * !![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) =
        !![1, 0; 0, 0] ∧
      (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).trace = 1 ∧
      (!![0, 0; 1, 0] * !![0, 1; 0, 0] * !![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) = 0) ∧
    (∀ A B C : Matrix (Fin 2) (Fin 2) ℝ, (A * B * C).trace = (B * C * A).trace) ∧
    ∀ M N : Matrix (Fin 2) (Fin 2) ℝ, (M * N).trace = (N * M).trace := by
  have h1 : (!![0, 1; 0, 0] * !![0, 0; 1, 0] * !![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) =
      !![1, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have h2 : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).trace = 1 := by
    simp [Matrix.trace_fin_two]
  have h3 : (!![0, 0; 1, 0] * !![0, 1; 0, 0] * !![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨fun h => ?_, ⟨h1, h2, h3⟩, fun A B C => ?_, Matrix.trace_mul_comm⟩
  · have := h !![0, 1; 0, 0] !![0, 0; 1, 0] !![1, 0; 0, 0]
    rw [h1, h2, h3, Matrix.trace_zero] at this
    exact one_ne_zero this
  · rw [Matrix.mul_assoc, Matrix.trace_mul_comm]

/-! ### Which numbers have a meaning? -/

/-- The basis `c'` is `c` with the vector number `i` doubled. -/
def Doubled {W : Type*} [AddCommGroup W] [Module ℝ W] (c c' : Basis (Fin 3) ℝ W) (i : Fin 3) : Prop :=
  c' i = (2 : ℝ) • c i ∧ ∀ j, j ≠ i → c' j = c j

/-- Each vector of a basis can be doubled. -/
lemma exists_doubled {W : Type*} [AddCommGroup W] [Module ℝ W] (c : Basis (Fin 3) ℝ W) (i : Fin 3) :
    ∃ c', Doubled c c' i := by
  refine ⟨c.unitsSMul (Function.update 1 i (Units.mk0 2 two_ne_zero)), ?_, fun j h => ?_⟩
  · simp [Basis.unitsSMul_apply, Units.smul_def]
  · simp [Basis.unitsSMul_apply, h]

/-- If a basis vector is doubled, the coordinate at this vector is halved and the others stay. -/
lemma repr_doubled {W : Type*} [AddCommGroup W] [Module ℝ W] {c c' : Basis (Fin 3) ℝ W} {i : Fin 3}
    (h : Doubled c c' i) (x : W) (k : Fin 3) :
    c'.repr x k = if k = i then 1 / 2 * c.repr x k else c.repr x k := by
  have e : c' = c.unitsSMul (Function.update 1 i (Units.mk0 2 two_ne_zero)) := by
    refine Basis.eq_of_apply_eq fun j => ?_
    by_cases hj : j = i
    · subst hj; simp [Basis.unitsSMul_apply, Units.smul_def, h.1]
    · simp [Basis.unitsSMul_apply, hj, h.2 j hj]
  rw [e, Basis.repr_unitsSMul]
  by_cases hk : k = i
  · subst hk; simp [Units.smul_def]
  · simp [hk]

/-- Drill `dev.lin.det.maps.same-factor/what-does-not-depend`, for all real spaces `V` and `W` of
dimension `3`. For every linear `T : V → W` the rank of the matrix, and whether its determinant is `0`,
are the same for all bases; the determinant and the trace are not, for some `T`. The other parts are the
explanation: the rank is the dimension of the image; the determinant is `0` exactly if the rank is less
than `3`; if a basis vector of `W` is doubled, a row of the matrix and the determinant are halved; for an
invertible `T` there are bases with the identity matrix, which has the trace `3`, and if then a basis
vector of `V` is doubled, the trace is `4`. -/
theorem what_does_not_depend {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (hV : finrank ℝ V = 3) (hW : finrank ℝ W = 3) :
    (∀ (T : V →ₗ[ℝ] W) (b b' : Basis (Fin 3) ℝ V) (c c' : Basis (Fin 3) ℝ W),
      (LinearMap.toMatrix b c T).rank = (LinearMap.toMatrix b' c' T).rank) ∧
    (¬ ∀ (T : V →ₗ[ℝ] W) (b b' : Basis (Fin 3) ℝ V) (c c' : Basis (Fin 3) ℝ W),
      (LinearMap.toMatrix b c T).det = (LinearMap.toMatrix b' c' T).det) ∧
    (∀ (T : V →ₗ[ℝ] W) (b b' : Basis (Fin 3) ℝ V) (c c' : Basis (Fin 3) ℝ W),
      (LinearMap.toMatrix b c T).det = 0 ↔ (LinearMap.toMatrix b' c' T).det = 0) ∧
    (¬ ∀ (T : V →ₗ[ℝ] W) (b b' : Basis (Fin 3) ℝ V) (c c' : Basis (Fin 3) ℝ W),
      (LinearMap.toMatrix b c T).trace = (LinearMap.toMatrix b' c' T).trace) ∧
    (∀ (T : V →ₗ[ℝ] W) (b : Basis (Fin 3) ℝ V) (c : Basis (Fin 3) ℝ W),
      (LinearMap.toMatrix b c T).rank = finrank ℝ (LinearMap.range T) ∧
      ((LinearMap.toMatrix b c T).det = 0 ↔ (LinearMap.toMatrix b c T).rank < 3)) ∧
    (∀ (T : V →ₗ[ℝ] W) (b : Basis (Fin 3) ℝ V) (c c' : Basis (Fin 3) ℝ W) (i : Fin 3),
      Doubled c c' i →
      LinearMap.toMatrix b c' T = (LinearMap.toMatrix b c T).updateRow i
        ((1 / 2 : ℝ) • LinearMap.toMatrix b c T i) ∧
      (LinearMap.toMatrix b c' T).det = 1 / 2 * (LinearMap.toMatrix b c T).det) ∧
    ∀ T : V ≃ₗ[ℝ] W, ∃ (b : Basis (Fin 3) ℝ V) (c : Basis (Fin 3) ℝ W),
      LinearMap.toMatrix b c T.toLinearMap = 1 ∧ (LinearMap.toMatrix b c T.toLinearMap).trace = 3 ∧
      ∀ i, (∃ b', Doubled b b' i) ∧
        ∀ b', Doubled b b' i → (LinearMap.toMatrix b' c T.toLinearMap).trace = 4 := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional ℝ W := Module.finite_of_finrank_pos (by omega)
  have rk (T : V →ₗ[ℝ] W) (b : Basis (Fin 3) ℝ V) (c : Basis (Fin 3) ℝ W) :
      (LinearMap.toMatrix b c T).rank = finrank ℝ (LinearMap.range T) := by
    rw [Matrix.rank_eq_finrank_range_toLin _ c b, Matrix.toLin_toMatrix]
  have zero (M : Matrix (Fin 3) (Fin 3) ℝ) : M.det = 0 ↔ M.rank < 3 := by
    constructor
    · intro h
      obtain ⟨v, hv, hM⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
      have h1 := M.mulVecLin.finrank_range_add_finrank_ker
      have h2 : 0 < finrank ℝ (LinearMap.ker M.mulVecLin) :=
        Module.finrank_pos_iff_exists_ne_zero.2
          ⟨⟨v, LinearMap.mem_ker.2 hM⟩, fun e => hv (congrArg Subtype.val e)⟩
      rw [finrank_fin_fun] at h1
      rw [← Matrix.finrank_range_mulVecLin]
      omega
    · intro h
      by_contra hd
      have := Matrix.rank_of_isUnit M ((Matrix.isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.2 hd))
      rw [Fintype.card_fin] at this
      omega
  have row (T : V →ₗ[ℝ] W) (b : Basis (Fin 3) ℝ V) (c c' : Basis (Fin 3) ℝ W) (i : Fin 3)
      (h : Doubled c c' i) :
      LinearMap.toMatrix b c' T = (LinearMap.toMatrix b c T).updateRow i
        ((1 / 2 : ℝ) • LinearMap.toMatrix b c T i) ∧
      (LinearMap.toMatrix b c' T).det = 1 / 2 * (LinearMap.toMatrix b c T).det := by
    have e : LinearMap.toMatrix b c' T = (LinearMap.toMatrix b c T).updateRow i
        ((1 / 2 : ℝ) • LinearMap.toMatrix b c T i) := by
      ext k j
      rw [LinearMap.toMatrix_apply, repr_doubled h, Matrix.updateRow_apply]
      by_cases hk : k = i
      · subst hk; simp [LinearMap.toMatrix_apply]
      · simp [hk, LinearMap.toMatrix_apply]
    refine ⟨e, ?_⟩
    rw [e, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
  have one (T : V ≃ₗ[ℝ] W) : ∃ (b : Basis (Fin 3) ℝ V) (c : Basis (Fin 3) ℝ W),
      LinearMap.toMatrix b c T.toLinearMap = 1 ∧ (LinearMap.toMatrix b c T.toLinearMap).trace = 3 ∧
      ∀ i, (∃ b', Doubled b b' i) ∧
        ∀ b', Doubled b b' i → (LinearMap.toMatrix b' c T.toLinearMap).trace = 4 := by
    let b := finBasisOfFinrankEq ℝ V hV
    have e : LinearMap.toMatrix b (b.map T) T.toLinearMap = 1 := by
      ext i j
      simp [LinearMap.toMatrix_apply, Matrix.one_apply, Finsupp.single_apply]
    refine ⟨b, b.map T, e, by rw [e]; simp, fun i => ⟨exists_doubled b i, fun b' h => ?_⟩⟩
    have d (j : Fin 3) : LinearMap.toMatrix b' (b.map T) T.toLinearMap j j =
        if j = i then 2 else 1 := by
      by_cases hj : j = i
      · subst hj; simp [LinearMap.toMatrix_apply, h.1]
      · simp [LinearMap.toMatrix_apply, h.2 j hj, hj]
    simp only [Matrix.trace, Matrix.diag_apply, d, Fin.sum_univ_three]
    fin_cases i <;> simp <;> norm_num
  have T₀ : V ≃ₗ[ℝ] W := LinearEquiv.ofFinrankEq V W (hV.trans hW.symm)
  refine ⟨fun T b b' c c' => by rw [rk, rk], fun h => ?_, fun T b b' c c' => by
    rw [zero, zero, rk, rk], fun h => ?_, fun T b c => ⟨rk T b c, zero _⟩, row, one⟩
  · obtain ⟨b, c, h1, -, -⟩ := one T₀
    obtain ⟨c', hc⟩ := exists_doubled c 0
    have := h T₀.toLinearMap b b c c'
    rw [(row _ b c c' 0 hc).2, h1, Matrix.det_one] at this
    norm_num at this
  · obtain ⟨b, c, -, h3, h4⟩ := one T₀
    obtain ⟨⟨b', hb⟩, h4⟩ := h4 0
    have := h T₀.toLinearMap b b' c c
    rw [h3, h4 b' hb] at this
    norm_num at this

end Arche.Drills.Items.SameFactor
