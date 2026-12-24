import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic
import Arche.Lessons.MissingAlgebra.Linear.QR

namespace Arche.Lessons.MissingAlgebra.Linear.QRExample
open Matrix Filter Topology
open Arche.Lessons.MissingAlgebra.Linear.QRFactors
open Arche.Lessons.MissingAlgebra.Linear.QR

/-- The matrix after `k` steps, with `t = 3^k`. -/
noncomputable def a (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(3 * t ^ 2 + 1) / (t ^ 2 + 1), 2 * t / (t ^ 2 + 1);
     2 * t / (t ^ 2 + 1), (t ^ 2 + 3) / (t ^ 2 + 1)]

/-- The product of the lengths by which the first column is divided. -/
noncomputable def s (t : ℝ) : ℝ := √((t ^ 2 + 1) * (9 * t ^ 2 + 1))

noncomputable def q (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(3 * t ^ 2 + 1) / s t, -(2 * t) / s t; 2 * t / s t, (3 * t ^ 2 + 1) / s t]

noncomputable def r (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(9 * t ^ 2 + 1) / s t, 8 * t / s t; 0, 3 * (t ^ 2 + 1) / s t]

lemma s_pos (t : ℝ) : 0 < s t := Real.sqrt_pos.mpr (by positivity)
lemma s_sq (t : ℝ) : s t ^ 2 = (t ^ 2 + 1) * (9 * t ^ 2 + 1) := Real.sq_sqrt (by positivity)

lemma q_orth (t : ℝ) : (q t)ᵀ * q t = 1 := by
  have h := s_sq t
  have p := (s_pos t).ne'
  ext i j
  fin_cases i <;> fin_cases j <;> simp [q, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;>
    first | linear_combination -h | ring1

lemma split (t : ℝ) : a t = q t * r t := by
  have h := s_sq t
  have p := (s_pos t).ne'
  have d : t ^ 2 + 1 ≠ 0 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a, q, r, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> rw [h] <;> ring

lemma next (t : ℝ) : a (3 * t) = r t * q t := by
  have h := s_sq t
  have p := (s_pos t).ne'
  have d : (3 * t) ^ 2 + 1 ≠ 0 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a, q, r, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> rw [h] <;> ring

/-- Real matrices as complex ones. -/
noncomputable def c (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  M.map Complex.ofRealHom

lemma c_mul (M N) : c (M * N) = c M * c N := Matrix.map_mul

lemma model : Iteration (c !![2, 1; 1, 2]) (fun k => c (a (3 ^ k))) (fun k => c (q (3 ^ k)))
    (fun k => c (r (3 ^ k))) := by
  refine ⟨?_, fun k => ?_, fun k => ⟨?_, ?_⟩, fun k => ?_, fun k => ?_⟩
  · congr 1
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [a]
  · have e : (c (q (3 ^ k)))ᴴ = c (q (3 ^ k))ᵀ := by
      ext i j; simp [c]
    rw [Unit', e, ← c_mul, q_orth]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  · intro i j h; fin_cases i <;> fin_cases j <;> simp_all [c, r]
  · intro i
    have e : c (r (3 ^ k)) i i = ((r (3 ^ k) i i : ℝ) : ℂ) := rfl
    rw [e, Complex.ofReal_re, Complex.ofReal_im]
    refine ⟨?_, rfl⟩
    have := s_pos (3 ^ k)
    fin_cases i <;> simp [r] <;> positivity
  · exact (congrArg c (split _)).trans (c_mul _ _)
  · exact (congrArg c ((congrArg a (pow_succ' 3 k)).trans (next _))).trans (c_mul _ _)

/-- `9^k` as the square of `3^k`, tending to infinity. -/
lemma grow : Tendsto (fun k : ℕ => (((3 : ℝ) ^ k) ^ 2)⁻¹) atTop (𝓝 0) := by
  have : Tendsto (fun k : ℕ => ((9 : ℝ)⁻¹) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine this.congr fun k => ?_
  rw [← pow_mul, mul_comm, pow_mul, inv_pow]; norm_num

/-- The common factor of the quotients of successive terms. -/
lemma quotient : Tendsto (fun k : ℕ => (((3 : ℝ) ^ k) ^ 2 + 1) / (9 * ((3 : ℝ) ^ k) ^ 2 + 1)) atTop
    (𝓝 (1 / 9)) := by
  have h : Tendsto (fun k : ℕ => (1 + (((3 : ℝ) ^ k) ^ 2)⁻¹) / (9 + (((3 : ℝ) ^ k) ^ 2)⁻¹)) atTop
      (𝓝 ((1 + 0) / (9 + 0))) :=
    (tendsto_const_nhds.add grow).div (tendsto_const_nhds.add grow) (by norm_num)
  rw [add_zero, add_zero] at h
  refine h.congr fun k => ?_
  have : ((3 : ℝ) ^ k) ^ 2 ≠ 0 := by positivity
  field_simp

/-- lin.further.eg-qr-two-by-two. For the iteration from `(2 1; 1 2)`: the eigenvalues, the two
factors of the first step, the second and the third matrix with trace, determinant and rounded
entries, and the speed. In the long run a step multiplies the entry outside the diagonal by `1/3`
and both errors on the diagonal by `1/9`. The index is shifted by one, `A 0 = A₁`. -/
theorem twoSteps {A Q R : ℕ → Matrix (Fin 2) (Fin 2) ℂ} (h : Iteration (c !![2, 1; 1, 2]) A Q R) :
    ((!![2, 1; 1, 2] : Matrix _ _ ℝ) *ᵥ ![1, 1] = (3 : ℝ) • ![1, 1] ∧
      (!![2, 1; 1, 2] : Matrix _ _ ℝ) *ᵥ ![1, -1] = (1 : ℝ) • ![1, -1]) ∧
    (Q 0 = c ((1 / √5) • !![2, -1; 1, 2]) ∧ R 0 = c ((1 / √5) • !![5, 4; 0, 3]) ∧
      A 1 = c ((1 / 5 : ℝ) • !![14, 3; 3, 6]) ∧ A 1 = c !![2.8, 0.6; 0.6, 1.2] ∧
      (A 1).trace = 4 ∧ (A 1).det = 3) ∧
    (A 2 = c ((1 / 41 : ℝ) • !![122, 9; 9, 42]) ∧ |(122 / 41 : ℝ) - 2.976| < 0.0005 ∧
      |(9 / 41 : ℝ) - 0.220| < 0.0005 ∧ |(42 / 41 : ℝ) - 1.024| < 0.0005 ∧
      (0.2195 : ℝ) < 9 / 41 ∧ (9 / 41 : ℝ) < 0.2196) ∧
    ((∀ k, A k 0 1 ≠ 0 ∧ A k 0 1 = A k 1 0 ∧ A k 0 0 ≠ 3 ∧ A k 1 1 ≠ 1) ∧
      Tendsto (fun k => A (k + 1) 0 1 / A k 0 1) atTop (𝓝 (1 / 3)) ∧
      Tendsto (fun k => (A (k + 1) 0 0 - 3) / (A k 0 0 - 3)) atTop (𝓝 (1 / 9)) ∧
      Tendsto (fun k => (A (k + 1) 1 1 - 1) / (A k 1 1 - 1)) atTop (𝓝 (1 / 9))) := by
  have eA (k) : A k = c (a (3 ^ k)) := (iteration_unique h model k).1
  have eQ : Q 0 = c (q 1) := by simpa using (iteration_unique h model 0).2.1
  have eR : R 0 = c (r 1) := by simpa using (iteration_unique h model 0).2.2
  -- `s 1 = 2 √5`.
  have s1 : s 1 = 2 * √5 := by
    rw [s, show ((1 : ℝ) ^ 2 + 1) * (9 * 1 ^ 2 + 1) = 2 ^ 2 * 5 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have r5 : √(5 : ℝ) ≠ 0 := by positivity
  have A1 : A 1 = c ((1 / 5 : ℝ) • !![14, 3; 3, 6]) := by
    rw [eA]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> norm_num [a]
  have dec : (1 / 5 : ℝ) • (!![14, 3; 3, 6] : Matrix (Fin 2) (Fin 2) ℝ) =
      !![2.8, 0.6; 0.6, 1.2] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have e01 (k) : A k 0 1 = ((2 * 3 ^ k / ((3 ^ k) ^ 2 + 1) : ℝ) : ℂ) := by rw [eA]; rfl
  have e10 (k) : A k 1 0 = ((2 * 3 ^ k / ((3 ^ k) ^ 2 + 1) : ℝ) : ℂ) := by rw [eA]; rfl
  have e00 (k) : A k 0 0 - 3 = ((-2 / ((3 ^ k) ^ 2 + 1) : ℝ) : ℂ) := by
    have : ((3 : ℝ) ^ k) ^ 2 + 1 ≠ 0 := by positivity
    rw [eA, show c (a (3 ^ k)) 0 0 = (((3 * (3 ^ k) ^ 2 + 1) / ((3 ^ k) ^ 2 + 1) : ℝ) : ℂ) from rfl,
      show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_sub]
    congr 1; field_simp; ring
  have e11 (k) : A k 1 1 - 1 = ((2 / ((3 ^ k) ^ 2 + 1) : ℝ) : ℂ) := by
    have : ((3 : ℝ) ^ k) ^ 2 + 1 ≠ 0 := by positivity
    rw [eA, show c (a (3 ^ k)) 1 1 = ((((3 ^ k) ^ 2 + 3) / ((3 ^ k) ^ 2 + 1) : ℝ) : ℂ) from rfl,
      show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_sub]
    congr 1; field_simp; ring
  have lift {f : ℕ → ℂ} {g : ℕ → ℝ} {x : ℝ} (e : ∀ k, f k = (g k : ℂ))
      (t : Tendsto g atTop (𝓝 x)) : Tendsto f atTop (𝓝 (x : ℂ)) := by
    rw [show f = fun k => (g k : ℂ) from funext e]
    exact (Complex.continuous_ofReal.tendsto x).comp t
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, A1, by rw [A1, dec], ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [eQ]; congr 1; ext i j
    fin_cases i <;> fin_cases j <;> simp [q, s1] <;> field_simp <;> norm_num
  · rw [eR]; congr 1; ext i j
    fin_cases i <;> fin_cases j <;> simp [r, s1] <;> field_simp <;> norm_num
  · rw [A1]; simp [c, Matrix.trace, Fin.sum_univ_two]; norm_num
  · rw [A1]; simp [c, Matrix.det_fin_two]; norm_num
  · rw [eA]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> norm_num [a]
  · rw [abs_lt]; constructor <;> norm_num
  · rw [abs_lt]; constructor <;> norm_num
  · rw [abs_lt]; constructor <;> norm_num
  · norm_num
  · norm_num
  · intro k
    have p : (0 : ℝ) < 3 ^ k := by positivity
    refine ⟨?_, (e01 k).trans (e10 k).symm, ?_, ?_⟩
    · rw [e01, Complex.ofReal_ne_zero]; positivity
    · rw [← sub_ne_zero, e00, Complex.ofReal_ne_zero]
      exact div_ne_zero (by norm_num) (by positivity)
    · rw [← sub_ne_zero, e11, Complex.ofReal_ne_zero]; positivity
  · have := lift (f := fun k => A (k + 1) 0 1 / A k 0 1) (fun k => by
      rw [e01, e01, ← Complex.ofReal_div]) ((quotient.const_mul 3).congr fun k => by
        have : (0 : ℝ) < 3 ^ k := by positivity
        rw [pow_succ]; field_simp; ring)
    convert this using 2; norm_num
  · have := lift (f := fun k => (A (k + 1) 0 0 - 3) / (A k 0 0 - 3)) (fun k => by
      rw [e00, e00, ← Complex.ofReal_div]) (quotient.congr fun k => by
        have : (0 : ℝ) < 3 ^ k := by positivity
        rw [pow_succ]; field_simp; ring)
    convert this using 2; norm_num
  · have := lift (f := fun k => (A (k + 1) 1 1 - 1) / (A k 1 1 - 1)) (fun k => by
      rw [e11, e11, ← Complex.ofReal_div]) (quotient.congr fun k => by
        have : (0 : ℝ) < 3 ^ k := by positivity
        rw [pow_succ]; field_simp; ring)
    convert this using 2; norm_num

end Arche.Lessons.MissingAlgebra.Linear.QRExample
