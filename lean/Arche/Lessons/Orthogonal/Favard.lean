import Mathlib
import Arche.Lessons.Orthogonal.RecurrenceFull
import Arche.Lessons.Orthogonal.MomentLimit
noncomputable section
open Polynomial MeasureTheory Filter Topology Matrix
namespace Arche.Lessons.Orthogonal.Favard
open Recurrence PositiveForm RecurrenceFull

/-! The size of the matrix is `N+1`, so that `J N` is the matrix `J_{N+1}` of the text. A `Chain`
holds the polynomials `p n` with the numbers `a n` and `b n > 0` of their recurrence. -/

variable (c : Chain)

/-- The diagonal part of the matrix. -/
def Dg (N : ℕ) : Matrix (Fin (N+1)) (Fin (N+1)) ℝ := diagonal fun i => c.a i
/-- The part above the diagonal, with the entries `√b₁, …, √b_N`. -/
def Up (N : ℕ) : Matrix (Fin (N+1)) (Fin (N+1)) ℝ :=
  Matrix.of fun i j => if j.val = i.val+1 then √(c.b j) else 0
/-- The symmetric matrix with three diagonals. -/
def J (N : ℕ) : Matrix (Fin (N+1)) (Fin (N+1)) ℝ := Dg c N + Up c N + (Up c N)ᵀ

variable {N : ℕ}

lemma J_apply (i j : Fin (N+1)) : J c N i j = (if i.val = j.val then c.a i else 0) +
    (if j.val = i.val+1 then √(c.b j) else 0) + (if i.val = j.val+1 then √(c.b i) else 0) := by
  change diagonal (fun i : Fin (N+1) => c.a i) i j + _ + _ = _
  rw [diagonal_apply]
  simp only [Fin.ext_iff]
  rfl

lemma symm : (J c N)ᵀ = J c N := by
  simp only [J, transpose_add, transpose_transpose, Dg, diagonal_transpose]
  abel

lemma herm : (J c N).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, symm]

/-- The basis vector `e_n`, or `0` if `n > N`. -/
def e (N n : ℕ) : Fin (N+1) → ℝ := fun i => if i.val = n then 1 else 0

lemma mulVec_e (A : Matrix (Fin (N+1)) (Fin (N+1)) ℝ) {n : ℕ} (hn : n < N+1) (i : Fin (N+1)) :
    (A *ᵥ e N n) i = A i ⟨n, hn⟩ := by
  rw [mulVec, dotProduct, Finset.sum_eq_single ⟨n, hn⟩]
  · simp [e]
  · intro j _ hj
    simp [e, show j.val ≠ n from fun h => hj (Fin.ext h)]
  · simp

/-- `J e_n = √b_{n+1} e_{n+1} + a_n e_n + √b_n e_{n-1}`. -/
lemma J_e_zero (hN : 0 < N) : J c N *ᵥ e N 0 = √(c.b 1) • e N 1 + c.a 0 • e N 0 := by
  funext i
  rw [mulVec_e _ (by omega), J_apply]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e]
  by_cases h0 : i.val = 0
  · simp [h0]
  by_cases h1 : i.val = 1
  · simp [h1]
  · simp [h0, h1]

lemma J_e_succ {n : ℕ} (hn : n+1 < N) : J c N *ᵥ e N (n+1) =
    √(c.b (n+2)) • e N (n+2) + c.a (n+1) • e N (n+1) + √(c.b (n+1)) • e N n := by
  funext i
  rw [mulVec_e _ (by omega), J_apply]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e]
  by_cases h0 : i.val = n
  · simp [h0, show ¬ n = n+1+1 by omega]
  by_cases h1 : i.val = n+1
  · simp [h1]
  by_cases h2 : i.val = n+2
  · simp [h2]
  · simp [h0, h1, h2, show ¬ (n = i.val) by omega]

/-- `√h_n` with `h_n = b₁ ⋯ b_n`, so that `P_n = p_n / √h_n`. -/
def d (n : ℕ) : ℝ := ∏ k ∈ Finset.range n, √(c.b (k+1))

lemma d_pos (n : ℕ) : 0 < d c n := Finset.prod_pos fun k _ => Real.sqrt_pos.mpr (c.pos k)
lemma d_succ (n : ℕ) : d c (n+1) = d c n * √(c.b (n+1)) := Finset.prod_range_succ _ _

/-- Step 1: `p_n(J) e_0 = √h_n e_n`, that is `P_n(J) e_0 = e_n`, for `n ≤ N`. -/
lemma poly_e (n : ℕ) (hn : n ≤ N) : aeval (J c N) (c.p n) *ᵥ e N 0 = d c n • e N n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [c.start, d]
  | one =>
    rw [c.next, map_sub, aeval_X, aeval_C, sub_mulVec, J_e_zero c (by omega),
      Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, d_succ]
    simp [d]
  | more n h0 h1 =>
    rw [c.recu, map_sub, map_mul, map_mul, map_sub, aeval_X, aeval_C, aeval_C, sub_mulVec,
      ← mulVec_mulVec, ← mulVec_mulVec, h1 (by omega), h0 (by omega), sub_mulVec,
      mulVec_smul, J_e_succ c (by omega), Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, smul_mulVec, one_mulVec,
      d_succ c (n+1), d_succ c n]
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination d c n * e N n i * Real.mul_self_sqrt (c.pos n).le

/-- The orthonormal basis of eigenvectors `v_j`. -/
abbrev V (j : Fin (N+1)) : Fin (N+1) → ℝ := (herm c (N := N)).eigenvectorBasis j
abbrev node (j : Fin (N+1)) : ℝ := (herm c (N := N)).eigenvalues j

lemma eigen (j : Fin (N+1)) : J c N *ᵥ V c j = node c j • V c j :=
  (herm c (N := N)).mulVec_eigenvectorBasis j

lemma rows (i k : Fin (N+1)) : ∑ j, V c j i * V c j k = if i = k then 1 else 0 := by
  have t := congrArg (fun M : Matrix (Fin (N+1)) (Fin (N+1)) ℝ => M i k)
    (Unitary.coe_mul_star_self (herm c (N := N)).eigenvectorUnitary)
  simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.star_apply, V,
    Matrix.IsHermitian.eigenvectorUnitary_apply] using t

/-- `μ_{N+1}`: the point `x_j` has the weight `⟨e_0, v_j⟩²`. -/
def μ (N : ℕ) : Measure ℝ :=
  ∑ j : Fin (N+1), ENNReal.ofReal ((V c j 0)^2) • Measure.dirac (node c j)

lemma μ_integral (f : ℝ → ℝ) : Integrable f (μ c N) ∧
    (∫ x, f x ∂μ c N) = ∑ j : Fin (N+1), (V c j 0)^2 * f (node c j) := by
  have i (j : Fin (N+1)) : Integrable f
      (ENNReal.ofReal ((V c j 0)^2) • Measure.dirac (node c j)) :=
    (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  unfold μ
  refine ⟨integrable_finsetSum_measure.mpr fun j _ => i j, ?_⟩
  rw [integral_finsetSum_measure fun j _ => i j]
  simp [integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _)]

lemma μ_set (s : Set ℝ) (hs : MeasurableSet s) (h : ∀ j : Fin (N+1), node c j ∈ s) :
    μ c N s = 1 := by
  have r := rows c (0 : Fin (N+1)) 0
  simp only [ite_true] at r
  unfold μ
  rw [_root_.sum_apply]
  simp only [_root_.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs,
    Set.indicator_of_mem (h _), Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  simp only [sq, r, ENNReal.ofReal_one]

instance : IsProbabilityMeasure (μ c N) := ⟨μ_set c _ MeasurableSet.univ fun _ => trivial⟩

lemma aeval_eigen (f : ℝ[X]) (j : Fin (N+1)) :
    aeval (J c N) f *ᵥ V c j = eval (node c j) f • V c j := by
  induction f using Polynomial.induction_on with
  | C r => rw [aeval_C, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, eval_C]
  | add f g hf hg => rw [map_add, add_mulVec, hf, hg, eval_add, add_smul]
  | monomial n r h =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, ← mulVec_mulVec, eigen, mulVec_smul, h,
      smul_smul, eval_mul (p := C r * X^n), eval_X, mul_comm]

/-- Step 1: `∫ f dμ_{N+1} = ⟨f(J) e_0, e_0⟩` for all polynomials `f`. -/
theorem spectral (f : ℝ[X]) :
    (∫ x, eval x f ∂μ c N) = (aeval (J c N) f *ᵥ e N 0) ⬝ᵥ e N 0 := by
  have ex : e N 0 = ∑ j : Fin (N+1), V c j 0 • V c j := by
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rows, e]
    rcases eq_or_ne k 0 with rfl | h
    · simp
    · simp [h, h.symm]
  have last (v : Fin (N+1) → ℝ) : v ⬝ᵥ e N 0 = v 0 := by
    rw [dotProduct, Finset.sum_eq_single 0]
    · simp [e]
    · intro j _ hj; simp [e, hj]
    · simp
  rw [(μ_integral c _).2, last, ex, mulVec_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mulVec_smul, aeval_eigen]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma aeval_symm (f : ℝ[X]) : (aeval (J c N) f)ᵀ = aeval (J c N) f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, transpose_add, hf, hg]
  | monomial n r => rw [aeval_monomial, ← Algebra.smul_def, transpose_smul, transpose_pow, symm]

/-- Step 1: `∫ p_m p_n dμ_{N+1} = h_n δ_{mn}` for `m, n ≤ N`, as `J` is symmetric. -/
theorem finite_orthogonal {m n : ℕ} (hm : m ≤ N) (hn : n ≤ N) :
    (∫ x, eval x (c.p m * c.p n) ∂μ c N) = if m = n then d c n^2 else 0 := by
  rw [spectral, map_mul, ← mulVec_mulVec, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
    aeval_symm, poly_e c m hm, poly_e c n hn, dotProduct]
  simp only [Pi.smul_apply, smul_eq_mul, e]
  rw [Finset.sum_eq_single ⟨n, by omega⟩]
  · by_cases h : m = n
    · simp [h, sq]
    · simp [h, Ne.symm h]
  · intro j _ hj
    simp [show j.val ≠ n from fun h => hj (Fin.ext h)]
  · simp

/-- The integral over `μ_{N+1}` as a functional on polynomials. -/
abbrev φ (N : ℕ) : ℝ[X] →ₗ[ℝ] ℝ :=
  functional (μ := μ c N) fun k => (μ_integral c fun x => x^k).1

/-- Step 2: the integral of a polynomial of degree at most `2N` is the same for all large matrices,
since the polynomial is a combination of products `p_i p_j` with `i, j ≤ N`. -/
theorem stable {N K : ℕ} (f : ℝ[X]) (hN : f.degree < ((2*N+1 : ℕ) : WithBot ℕ))
    (hK : f.degree < ((2*K+1 : ℕ) : WithBot ℕ)) : φ c N f = φ c K f := by
  let q (r : ℕ) := c.p (r/2) * c.p (r - r/2)
  have hq (r : ℕ) : (q r).Monic ∧ (q r).degree = r := by
    refine ⟨(c.mon _).1.mul (c.mon _).1, ?_⟩
    rw [degree_mul, degree_eq_natDegree (c.mon _).1.ne_zero, degree_eq_natDegree
      (c.mon _).1.ne_zero, (c.mon _).2, (c.mon _).2]
    exact_mod_cast (by omega : r/2 + (r - r/2) = r)
  have hf : f.degree < ((2 * min N K + 1 : ℕ) : WithBot ℕ) := by
    rcases min_choice N K with h | h <;> rw [h] <;> assumption
  have := low_induction hq (LinearMap.ker (φ c N - φ c K)) (fun r hr => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    change (∫ x, eval x (c.p (r/2) * c.p (r - r/2)) ∂μ c N) =
      ∫ x, eval x (c.p (r/2) * c.p (r - r/2)) ∂μ c K
    rw [finite_orthogonal c (by omega) (by omega), finite_orthogonal c (by omega) (by omega)])
    f hf
  rwa [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at this

/-- Step 4: `|J v| ≤ (A + 2B) |v|`, one summand for each of the three diagonals. -/
theorem three_diagonals {A B : ℝ} (hA : ∀ n, |c.a n| ≤ A) (hB : ∀ n, √(c.b (n+1)) ≤ B)
    (v : Fin (N+1) → ℝ) :
    ‖WithLp.toLp 2 (J c N *ᵥ v)‖ ≤ (A + 2*B) * ‖WithLp.toLp 2 v‖ := by
  have A0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  have B0 : 0 ≤ B := (Real.sqrt_nonneg _).trans (hB 0)
  have crit (w : Fin (N+1) → ℝ) {r : ℝ} (hr : 0 ≤ r) (h : ∑ i, w i^2 ≤ r^2 * ∑ i, v i^2) :
      ‖WithLp.toLp 2 w‖ ≤ r * ‖WithLp.toLp 2 v‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simpa using h
  have sqb (n : ℕ) (x : ℝ) : (√(c.b (n+1)) * x)^2 ≤ B^2 * x^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hB n) 2) (sq_nonneg x)
  have h1 : ‖WithLp.toLp 2 (Dg c N *ᵥ v)‖ ≤ A * ‖WithLp.toLp 2 v‖ := by
    apply crit _ A0
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Dg, mulVec_diagonal, mul_pow, ← sq_abs (c.a i)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hA _) 2) (sq_nonneg _)
  have h2 : ‖WithLp.toLp 2 (Up c N *ᵥ v)‖ ≤ B * ‖WithLp.toLp 2 v‖ := by
    apply crit _ B0
    have u (i : Fin N) : (Up c N *ᵥ v) i.castSucc = √(c.b (i+1)) * v i.succ := by
      rw [mulVec, dotProduct, Finset.sum_eq_single i.succ]
      · simp [Up]
      · intro j _ hj
        simp [Up, show j.val ≠ i.val+1 from fun h => hj (Fin.ext (by simpa using h))]
      · simp
    have l : (Up c N *ᵥ v) (Fin.last N) = 0 := by
      rw [mulVec, dotProduct]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [Up, show j.val ≠ N+1 by omega]
    rw [Fin.sum_univ_castSucc, l, Fin.sum_univ_succ (fun i => v i^2), mul_add, Finset.mul_sum]
    simp only [u]
    have := Finset.sum_le_sum fun (i : Fin N) (_ : i ∈ Finset.univ) => sqb i (v i.succ)
    nlinarith [mul_nonneg (sq_nonneg B) (sq_nonneg (v 0))]
  have h3 : ‖WithLp.toLp 2 ((Up c N)ᵀ *ᵥ v)‖ ≤ B * ‖WithLp.toLp 2 v‖ := by
    apply crit _ B0
    have u (i : Fin N) : ((Up c N)ᵀ *ᵥ v) i.succ = √(c.b (i+1)) * v i.castSucc := by
      rw [mulVec, dotProduct, Finset.sum_eq_single i.castSucc]
      · simp [Up]
      · intro j _ hj
        simp [Up, show i.val ≠ j.val from fun h => hj (Fin.ext (by simpa using h.symm))]
      · simp
    have l : ((Up c N)ᵀ *ᵥ v) 0 = 0 := by
      rw [mulVec, dotProduct]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [Up]
    rw [Fin.sum_univ_succ, l, Fin.sum_univ_castSucc (fun i => v i^2), mul_add, Finset.mul_sum]
    simp only [u]
    have := Finset.sum_le_sum fun (i : Fin N) (_ : i ∈ Finset.univ) => sqb i (v i.castSucc)
    nlinarith [mul_nonneg (sq_nonneg B) (sq_nonneg (v (Fin.last N)))]
  rw [J, add_mulVec, add_mulVec, WithLp.toLp_add, WithLp.toLp_add]
  calc _ ≤ _ := norm_add₃_le
    _ ≤ A * ‖WithLp.toLp 2 v‖ + B * ‖WithLp.toLp 2 v‖ + B * ‖WithLp.toLp 2 v‖ := by gcongr
    _ = _ := by ring

/-- Step 4: all eigenvalues lie in `[-A-2B, A+2B]`. -/
lemma node_mem {A B : ℝ} (hA : ∀ n, |c.a n| ≤ A) (hB : ∀ n, √(c.b (n+1)) ≤ B)
    (j : Fin (N+1)) : node c j ∈ Set.Icc (-A-2*B) (A+2*B) := by
  have h := three_diagonals c hA hB (V c j)
  have one : ‖WithLp.toLp 2 (V c j)‖ = 1 := (herm c (N := N)).eigenvectorBasis.norm_eq_one j
  rw [eigen, WithLp.toLp_smul, norm_smul, one, mul_one, mul_one, Real.norm_eq_abs] at h
  obtain ⟨h1, h2⟩ := abs_le.mp h
  exact ⟨by linarith, h2⟩

lemma d_sq (n : ℕ) : d c n^2 = ∏ k ∈ Finset.Icc 1 n, c.b k := by
  induction n with
  | zero => simp [d]
  | succ n ih => rw [d_succ, mul_pow, ih, Real.sq_sqrt (c.pos n).le,
      Finset.prod_Icc_succ_top (by omega)]

/-- ana.orthogonal.favard.proof. Every recurrence with positive `b n` belongs to a probability
measure with finite moments, and for bounded coefficients this measure lives on
`[-A-2B, A+2B]`. -/
theorem favard (a b : ℕ → ℝ) (p : ℕ → ℝ[X]) (hb : ∀ n ≥ 1, 0 < b n) (h0 : p 0 = 1)
    (h1 : p 1 = X - C (a 0))
    (hr : ∀ n ≥ 1, p (n+1) = (X - C (a n)) * p n - C (b n) * p (n-1)) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ k : ℕ, Integrable (fun x : ℝ => x^k) μ) ∧
      (∀ m n, m ≠ n → (∫ x, eval x (p m) * eval x (p n) ∂μ) = 0) ∧
      (∀ n, (∫ x, eval x (p n)^2 ∂μ) = ∏ k ∈ Finset.Icc 1 n, b k) ∧
      ∀ A B : ℝ, (∀ n, |a n| ≤ A) → (∀ n ≥ 1, √(b n) ≤ B) →
        μ (Set.Icc (-A-2*B) (A+2*B)) = 1 := by
  let c : Chain := ⟨p, a, b, h0, h1, fun n => hb _ (by omega), fun n => hr (n+1) (by omega)⟩
  have int (N k : ℕ) : Integrable (fun x : ℝ => x^k) (μ c N) := (μ_integral c _).1
  have same (f : ℝ[X]) {N K : ℕ} (hN : f.natDegree ≤ N) (hK : f.natDegree ≤ K) :
      φ c N f = φ c K f :=
    stable c f (degree_le_natDegree.trans_lt (by exact_mod_cast (by omega)))
      (degree_le_natDegree.trans_lt (by exact_mod_cast (by omega)))
  have φX (N k : ℕ) : φ c N (X^k) = ∫ x, x^k ∂μ c N := by
    change (∫ x, eval x (X^k) ∂μ c N) = _
    simp
  -- Step 3: the moments are constant from some place on, and Helly's theorem gives a limit.
  obtain ⟨s, hs, ν, pr, T, mom⟩ := MomentLimit.moment_limit (μ c) int
    (fun k => ∫ x, x^k ∂μ c k) (fun k => by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop k] with N hN
      rw [← φX, ← φX]
      exact same _ (by simp) (by simpa using hN))
  have full (f : ℝ[X]) (N : ℕ) (hN : f.natDegree ≤ N) :
      (∫ x, eval x f ∂ν) = φ c N f := by
    have := low_induction (p := fun k => X^k) (fun k => ⟨monic_X_pow k, degree_X_pow k⟩)
      (n := N+1) (LinearMap.ker (functional (fun k => (mom k).1) - φ c N)) (fun k hk => by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero,
          same (X^k) (N := N) (K := k) (by rw [natDegree_X_pow]; omega) (by simp), φX, ← (mom k).2]
        change (∫ x, eval x (X^k) ∂ν) = _
        simp) f (degree_le_natDegree.trans_lt (by exact_mod_cast (by omega)))
    rwa [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at this
  have orth (m n : ℕ) : (∫ x, eval x (p m * p n) ∂ν) = if m = n then d c n^2 else 0 := by
    rw [full _ (max (p m * p n).natDegree (max m n)) (le_max_left _ _)]
    exact finite_orthogonal c ((le_max_left m n).trans (le_max_right _ _))
      ((le_max_right m n).trans (le_max_right _ _))
  refine ⟨ν, pr, fun k => (mom k).1, fun m n hmn => ?_, fun n => ?_, fun A B hA hB => ?_⟩
  · simpa [hmn] using orth m n
  · rw [← d_sq c n]
    simpa [sq] using orth n n
  · exact MomentLimit.interval_limit _ T fun n => μ_set c _ measurableSet_Icc
      (node_mem c hA fun k => hB _ (by omega))

end Arche.Lessons.Orthogonal.Favard
