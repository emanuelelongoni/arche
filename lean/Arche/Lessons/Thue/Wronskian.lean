import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic

/-!
# The Wronskian of polynomials

The polynomials are `f 0, …, f (n-1)`, and the row `i` of the matrix is differentiated `i` times.
-/

namespace Arche.Lessons.Thue.Wronskian

open Polynomial Finset

variable {K : Type*} [Field K] {n : ℕ}

/-- The matrix of the derivatives: the entry `(i, j)` is the `i`-th derivative of `f j`. -/
noncomputable def wronskianMatrix (f : Fin n → K[X]) : Matrix (Fin n) (Fin n) K[X] :=
  Matrix.of fun i j => derivative^[(i : ℕ)] (f j)

/-- The Wronskian of `n` polynomials. -/
noncomputable def wronskian (f : Fin n → K[X]) : K[X] := (wronskianMatrix f).det

/-- For two polynomials it is `f₁f₂' - f₁'f₂`. -/
theorem wronskian_two (f₁ f₂ : K[X]) :
    wronskian ![f₁, f₂] = f₁ * derivative f₂ - derivative f₁ * f₂ := by
  simp [wronskian, wronskianMatrix, Matrix.det_fin_two]
  ring

/-! ### Step 1: dependent polynomials -/

/-- A relation with constant coefficients remains true for all derivatives. -/
lemma relation_derivative (f : Fin n → K[X]) (c : Fin n → K) (h : ∑ j, c j • f j = 0) (i : ℕ) :
    ∑ j, c j • derivative^[i] (f j) = 0 := by
  have := congrArg (derivative^[i]) h
  simpa [iterate_derivative_sum, iterate_derivative_smul] using this

theorem wronskian_eq_zero_of_dependent (f : Fin n → K[X]) (h : ¬ LinearIndependent K f) :
    wronskian f = 0 := by
  obtain ⟨c, hc, j, hj⟩ := Fintype.not_linearIndependent_iff.mp h
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun j => C (c j), ?_, ?_⟩
  · intro h0
    exact hj (C_eq_zero.mp (congrFun h0 j))
  · funext i
    have := relation_derivative f c hc i
    simpa [Matrix.mulVec, dotProduct, wronskianMatrix, smul_eq_C_mul, mul_comm] using this

/-! ### Step 2: different degrees -/

/-- The polynomials `g_j = ∑ i, T_ij f_i`. -/
noncomputable def change (T : Matrix (Fin n) (Fin n) K) (f : Fin n → K[X]) (j : Fin n) : K[X] :=
  ∑ i, T i j • f i

lemma change_one (f : Fin n → K[X]) : change 1 f = f := by
  funext j
  simp [change, Matrix.one_apply]

lemma change_mul (S T : Matrix (Fin n) (Fin n) K) (f : Fin n → K[X]) :
    change (S * T) f = change T (change S f) := by
  funext j
  simp only [change, Matrix.mul_apply, sum_smul, smul_sum, smul_smul]
  rw [sum_comm]
  simp only [mul_comm]

/-- An invertible change of the polynomials keeps them independent. -/
lemma change_independent (T : Matrix (Fin n) (Fin n) K) (hT : T.det ≠ 0) {f : Fin n → K[X]}
    (hf : LinearIndependent K f) : LinearIndependent K (change T f) := by
  rw [Fintype.linearIndependent_iff] at hf ⊢
  intro c hc
  have h : ∑ i, (T.mulVec c) i • f i = 0 := by
    rw [← hc]
    simp only [change, Matrix.mulVec, dotProduct, sum_smul, smul_sum, smul_smul]
    rw [sum_comm]
    simp only [mul_comm]
  have := Matrix.eq_zero_of_mulVec_eq_zero hT (funext (hf _ h))
  exact congrFun this

/-- The matrix of the `g_j` is the matrix of the `f_j` multiplied by `T`. -/
lemma wronskian_change (T : Matrix (Fin n) (Fin n) K) (f : Fin n → K[X]) :
    wronskian (change T f) = C T.det * wronskian f := by
  have h : wronskianMatrix (change T f) = wronskianMatrix f * T.map C := by
    ext1 i j
    simp only [wronskianMatrix, change, Matrix.mul_apply, iterate_derivative_sum,
      iterate_derivative_smul, Matrix.of_apply, Matrix.map_apply]
    exact sum_congr rfl fun _ _ => by rw [smul_eq_C_mul, mul_comm]
  rw [wronskian, h, Matrix.det_mul, mul_comm, wronskian]
  congr 1
  exact (RingHom.map_det C T).symm

/-- As long as two degrees are equal, subtract a multiple of one polynomial from the other. -/
lemma different_degrees (s : ℕ) : ∀ f : Fin n → K[X], LinearIndependent K f →
    ∑ j, (f j).natDegree = s → ∃ T : Matrix (Fin n) (Fin n) K, T.det ≠ 0 ∧
      (∀ j, change T f j ≠ 0) ∧ Function.Injective fun j => (change T f j).natDegree := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro f hf hs
    by_cases hinj : Function.Injective fun j => (f j).natDegree
    · exact ⟨1, by simp, by simpa [change_one] using hf.ne_zero, by simpa [change_one] using hinj⟩
    obtain ⟨i, j, hij, hne⟩ : ∃ i j, (f i).natDegree = (f j).natDegree ∧ i ≠ j := by
      simpa [Function.Injective] using hinj
    let c : K := (f j).leadingCoeff / (f i).leadingCoeff
    let S : Matrix (Fin n) (Fin n) K := Matrix.transvection i j (-c)
    have hS : S.det ≠ 0 := by
      simp [S, Matrix.det_transvection_of_ne i j hne]
    have hi : f i ≠ 0 := hf.ne_zero i
    have hj : f j ≠ 0 := hf.ne_zero j
    have hc : c ≠ 0 := by simp [c, hi, hj]
    have hind := change_independent S hS hf
    have hSj : change S f j = f j - c • f i := by
      simp [change, S, Matrix.transvection, Matrix.one_apply, Matrix.single_apply, add_smul,
        sum_add_distrib, sub_eq_add_neg]
    have hSk (k) (hk : k ≠ j) : change S f k = f k := by
      simp [change, S, Matrix.transvection, Matrix.one_apply, hk.symm]
    have hlt : (change S f j).natDegree < (f j).natDegree := by
      refine natDegree_lt_natDegree (hind.ne_zero j) ?_
      rw [hSj]
      refine degree_sub_lt_left ?_ hj ?_
      · rw [degree_smul_of_smul_regular _ (IsSMulRegular.of_ne_zero hc),
          degree_eq_natDegree hi, degree_eq_natDegree hj, hij]
      · rw [smul_eq_C_mul, leadingCoeff_mul, leadingCoeff_C]
        exact (div_mul_cancel₀ _ (by simpa using hi)).symm
    have hsum : ∑ k, (change S f k).natDegree < s := by
      rw [← hs]
      refine sum_lt_sum (fun k _ => ?_) ⟨j, mem_univ _, hlt⟩
      by_cases hk : k = j
      · rw [hk]; exact hlt.le
      · rw [hSk k hk]
    obtain ⟨T, hT, h1, h2⟩ := ih _ hsum _ hind rfl
    refine ⟨S * T, by simp [Matrix.det_mul, hS, hT], ?_, ?_⟩ <;> rwa [change_mul]

/-! ### Step 3: the leading coefficient -/

/-- `X^i g^(i)` has at most the degree of `g`. -/
lemma natDegree_row (g : K[X]) (i : ℕ) : (X ^ i * derivative^[i] g).natDegree ≤ g.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_iterate_derivative, Nat.sub_add_cancel h, coeff_eq_zero_of_natDegree_lt hN, smul_zero]
  · rfl

/-- The coefficient of `X^m` in `X^i g^(i)`, where `m` is the degree of `g`. -/
lemma coeff_row (g : K[X]) (i : ℕ) : (X ^ i * derivative^[i] g).coeff g.natDegree =
    (descPochhammer K i).eval (g.natDegree : K) * g.leadingCoeff := by
  rw [coeff_X_pow_mul', descPochhammer_eval_eq_descFactorial]
  split_ifs with h
  · rw [coeff_iterate_derivative, Nat.sub_add_cancel h, nsmul_eq_mul, coeff_natDegree]
  · rw [Nat.descFactorial_of_lt (by omega)]; simp

/-- The coefficient of a product at the sum of bounds for the degrees. -/
lemma coeff_prod_bound {ι : Type*} (s : Finset ι) (p : ι → K[X]) (m : ι → ℕ)
    (h : ∀ i ∈ s, (p i).natDegree ≤ m i) :
    (∏ i ∈ s, p i).coeff (∑ i ∈ s, m i) = ∏ i ∈ s, (p i).coeff (m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, prod_insert ha,
      coeff_mul_add_eq_of_natDegree_le (h a (mem_insert_self _ _)),
      ih fun i hi => h i (mem_insert_of_mem hi)]
    refine (natDegree_prod_le _ _).trans (sum_le_sum fun i hi => h i (mem_insert_of_mem hi))

/-- Different degrees give a Wronskian that is not zero. The row `i` is multiplied by `X^i`, so
that the exponent `N` of the prose becomes the sum of the degrees. -/
theorem wronskian_ne_zero_of_degrees [CharZero K] (g : Fin n → K[X]) (h0 : ∀ j, g j ≠ 0)
    (hg : Function.Injective fun j => (g j).natDegree) : wronskian g ≠ 0 := by
  let m : Fin n → ℕ := fun j => (g j).natDegree
  let A : Matrix (Fin n) (Fin n) K[X] := Matrix.of fun i j => X ^ (i : ℕ) * derivative^[(i : ℕ)] (g j)
  have hA : A.det = (∏ i : Fin n, X ^ (i : ℕ)) * wronskian g :=
    Matrix.det_mul_column (fun i : Fin n => (X : K[X]) ^ (i : ℕ)) (wronskianMatrix g)
  -- the coefficient in the expansion of the determinant
  have hcoeff : A.det.coeff (∑ j, m j) = (Matrix.of fun i j : Fin n =>
      (descPochhammer K i).eval (m j : K) * (g j).leadingCoeff).det := by
    rw [Matrix.det_apply', Matrix.det_apply', Polynomial.finsetSum_coeff]
    refine sum_congr rfl fun σ _ => ?_
    rw [← C_eq_intCast, coeff_C_mul, coeff_prod_bound univ (fun j => A (σ j) j) m fun j _ => natDegree_row _ _]
    congr 1
    exact prod_congr rfl fun j _ => coeff_row _ _
  -- the leading coefficients come out of the columns, and the rest is a Vandermonde determinant
  have hdet : (Matrix.of fun i j : Fin n =>
      (descPochhammer K i).eval (m j : K) * (g j).leadingCoeff).det =
      (∏ j, (g j).leadingCoeff) * (Matrix.vandermonde fun j => (m j : K)).det := by
    rw [Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde _ (fun i : Fin n => descPochhammer K i)
      (fun i => descPochhammer_natDegree K i) (fun i => monic_descPochhammer K i),
      ← Matrix.det_transpose, ← Matrix.det_mul_column]
    congr 1
    ext i j
    simp [mul_comm]
  intro hW
  rw [hA, hW, mul_zero, coeff_zero, hdet] at hcoeff
  refine mul_ne_zero (prod_ne_zero_iff.mpr fun j _ => leadingCoeff_ne_zero.mpr (h0 j)) ?_ hcoeff.symm
  exact Matrix.det_vandermonde_ne_zero_iff.mpr (Nat.cast_injective.comp hg)

/-- nt.thue.wronskian.proof. Over a field of characteristic zero, polynomials are linearly
independent if and only if their Wronskian is not zero. -/
theorem linearIndependent_iff_wronskian_ne_zero [CharZero K] (f : Fin n → K[X]) :
    LinearIndependent K f ↔ wronskian f ≠ 0 := by
  refine ⟨fun hf hW => ?_, fun h => by_contra fun hf => h (wronskian_eq_zero_of_dependent f hf)⟩
  obtain ⟨T, -, h0, hinj⟩ := different_degrees _ f hf rfl
  exact wronskian_ne_zero_of_degrees _ h0 hinj (by rw [wronskian_change, hW, mul_zero])

/-- The remark of the statement: over a field with `p` elements the polynomials `1` and `X^p` are
independent, but their Wronskian is zero. -/
theorem characteristic_p (p : ℕ) [Fact p.Prime] :
    LinearIndependent (ZMod p) ![(1 : (ZMod p)[X]), X ^ p] ∧
      wronskian ![(1 : (ZMod p)[X]), X ^ p] = 0 := by
  constructor
  · rw [LinearIndependent.pair_iff]
    intro s t h
    have hp := (Fact.out : p.Prime).ne_zero
    have h0 := congrArg (fun q : (ZMod p)[X] => q.coeff 0) h
    have h1 := congrArg (fun q : (ZMod p)[X] => q.coeff p) h
    simp [coeff_one, coeff_X_pow, hp, hp.symm] at h0 h1
    exact ⟨h0, h1⟩
  · simp [wronskian_two, derivative_X_pow]

end Arche.Lessons.Thue.Wronskian
