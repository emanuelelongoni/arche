import Arche.Lessons.HyperbolicDynamics.Splitting

/-! # A norm that fits a linear map

For a linear map `B` of a real space of finite dimension and `s` larger than the absolute values of
all complex eigenvalues, the sum of the lengths of all later images of `x` under `s⁻¹ B` is a norm in
which `B` enlarges no vector by more than the factor `s`. -/

namespace Arche.Lessons.Next.N14Fixed.FittingNorm

open Filter Topology Polynomial

/-- `z` is a complex eigenvalue of the real linear map `T`: a complex zero of its characteristic
polynomial. -/
def Eig {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V] (T : Module.End ℝ V)
    (z : ℂ) : Prop := aeval z T.charpoly = 0

/-- For a real matrix these are the eigenvalues of the matrix over the complex numbers. -/
theorem eig_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) :
    Eig A.mulVecLin z ↔ Module.End.HasEigenvalue (A.map ((↑) : ℝ → ℂ)).mulVecLin z := by
  rw [Eig, Matrix.charpoly_mulVecLin, Module.End.hasEigenvalue_iff_isRoot_charpoly,
    Matrix.charpoly_mulVecLin, show A.map ((↑) : ℝ → ℂ) = A.map (algebraMap ℝ ℂ) from rfl,
    Matrix.charpoly_map, IsRoot, eval_map_algebraMap]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-! ## Step 1: the sum converges -/

/-- The powers of `s⁻¹ B` tend to zero: `lin.positive.powers-vanish` for `s⁻¹ B`. -/
theorem powers_vanish (B : Module.End ℝ V) {s : ℝ} (hs : 0 < s) (h : ∀ z, Eig B z → ‖z‖ < s)
    (x : V) : Tendsto (fun k : ℕ => ((s⁻¹ • B) ^ k) x) atTop (𝓝 0) := by
  refine Arche.Lessons.HyperbolicDynamics.Splitting.decay_inside (s⁻¹ • B)
    (B.charpoly.comp (C s * X)) ?_ (fun z hz => ?_) x
  · rw [aeval_comp]
    have : aeval (s⁻¹ • B) (C s * X) = B := by
      rw [map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_smul_comm,
        mul_inv_cancel₀ hs.ne', one_smul, one_mul]
    rw [this, LinearMap.aeval_self_charpoly]
  · rw [aeval_comp] at hz
    have := h _ hz
    simp only [map_mul, aeval_C, aeval_X, norm_mul, Complex.coe_algebraMap, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hs] at this
    exact lt_of_mul_lt_mul_left (by linarith) hs.le

/-- If the powers of `D` tend to zero at each point, some power halves all lengths. -/
theorem half (D : V →L[ℝ] V) (h : ∀ x, Tendsto (fun k : ℕ => (D ^ k) x) atTop (𝓝 0)) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ x, ‖(D ^ N) x‖ ≤ 1 / 2 * ‖x‖ := by
  let b := Module.finBasis ℝ V
  let K := ‖(b.equivFunL : V →L[ℝ] Fin (Module.finrank ℝ V) → ℝ)‖
  have hK (x : V) (i) : ‖b.repr x i‖ ≤ K * ‖x‖ :=
    (norm_le_pi_norm (b.equivFunL x) i).trans ((b.equivFunL : V →L[ℝ] Fin (Module.finrank ℝ V) → ℝ).le_opNorm x)
  have h1 : Tendsto (fun k : ℕ => (∑ i, ‖(D ^ k) (b i)‖) * K) atTop (𝓝 0) := by
    have := (tendsto_finsetSum Finset.univ fun i _ => (h (b i)).norm).mul_const K
    simpa using this
  obtain ⟨N, hN, hN1⟩ :=
    ((h1.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)).and (eventually_ge_atTop 1)).exists
  refine ⟨N, hN1, fun x => ?_⟩
  calc ‖(D ^ N) x‖ = ‖∑ i, b.repr x i • (D ^ N) (b i)‖ := by
        conv_lhs => rw [← b.sum_repr x]
        simp only [map_sum, map_smul]
    _ ≤ ∑ i, ‖b.repr x i‖ * ‖(D ^ N) (b i)‖ :=
        (norm_sum_le _ _).trans_eq (by simp only [norm_smul])
    _ ≤ ∑ i, K * ‖x‖ * ‖(D ^ N) (b i)‖ :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hK x i) (norm_nonneg _)
    _ = (∑ i, ‖(D ^ N) (b i)‖) * K * ‖x‖ := by rw [← Finset.mul_sum]; ring
    _ ≤ 1 / 2 * ‖x‖ := mul_le_mul_of_nonneg_right hN (norm_nonneg _)

/-- Step 1: all partial sums, and so the sum, are at most `C |x|`. -/
theorem sum_converges (D : V →L[ℝ] V) (h : ∀ x, Tendsto (fun k : ℕ => (D ^ k) x) atTop (𝓝 0)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x, Summable (fun k : ℕ => ‖(D ^ k) x‖) ∧ ∑' k : ℕ, ‖(D ^ k) x‖ ≤ C * ‖x‖ := by
  obtain ⟨N, hN1, hN⟩ := half D h
  obtain ⟨M, hM1, hM⟩ : ∃ M : ℝ, 1 ≤ M ∧ ∀ i < N, ∀ x, ‖(D ^ i) x‖ ≤ M * ‖x‖ := by
    refine ⟨1 + ∑ i ∈ Finset.range N, ‖D ^ i‖,
      le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _), fun i hi x => ?_⟩
    refine (D ^ i).le_of_opNorm_le ?_ x
    have := Finset.single_le_sum (f := fun i => ‖D ^ i‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.2 hi)
    linarith
  have hblock (j : ℕ) (x : V) : ‖(D ^ (j * N)) x‖ ≤ (1 / 2) ^ j * ‖x‖ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show (j + 1) * N = N + j * N by ring, pow_add]
      calc ‖(D ^ N) ((D ^ (j * N)) x)‖ ≤ 1 / 2 * ‖(D ^ (j * N)) x‖ := hN _
        _ ≤ (1 / 2) ^ (j + 1) * ‖x‖ := by rw [pow_succ]; linarith
  have hterm (j i : ℕ) (hi : i < N) (x : V) :
      ‖(D ^ (j * N + i)) x‖ ≤ M * (1 / 2) ^ j * ‖x‖ := by
    rw [add_comm, pow_add]
    calc ‖(D ^ i) ((D ^ (j * N)) x)‖ ≤ M * ‖(D ^ (j * N)) x‖ := hM i hi _
      _ ≤ M * ((1 / 2) ^ j * ‖x‖) := mul_le_mul_of_nonneg_left (hblock j x) (by linarith)
      _ = _ := by ring
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hsum (x : V) (J : ℕ) :
      ∑ k ∈ Finset.range (J * N), ‖(D ^ k) x‖ ≤ 2 * N * M * (1 - (1 / 2) ^ J) * ‖x‖ := by
    induction J with
    | zero => simp
    | succ J ih =>
      rw [add_mul, one_mul, Finset.sum_range_add]
      have : ∑ i ∈ Finset.range N, ‖(D ^ (J * N + i)) x‖ ≤ N * (M * (1 / 2) ^ J * ‖x‖) := by
        have := Finset.sum_le_card_nsmul (Finset.range N) (fun i => ‖(D ^ (J * N + i)) x‖) _
          (fun i hi => hterm J i (Finset.mem_range.1 hi) x)
        simpa using this
      rw [pow_succ]
      linarith
  have hall (x : V) (n : ℕ) : ∑ k ∈ Finset.range n, ‖(D ^ k) x‖ ≤ 2 * N * M * ‖x‖ := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.le_mul_of_pos_right n hN1)) fun _ _ _ => norm_nonneg _).trans
      ((hsum x n).trans ?_)
    have h1 : (0 : ℝ) ≤ 2 * N * M * (1 / 2) ^ n * ‖x‖ := by positivity
    linarith
  refine ⟨2 * N * M, by nlinarith, fun x => ⟨summable_of_sum_range_le (fun _ => norm_nonneg _) (hall x),
    Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) (hall x)⟩⟩

/-! ## Step 2: the sum is a norm that fits -/

/-- The norm `∑ |Dᵏ x|` of the prose, with all properties claimed for it. -/
theorem exists_norm (B : Module.End ℝ V) {s : ℝ} (hs : 0 < s) (h : ∀ z, Eig B z → ‖z‖ < s) :
    ∃ (N : Seminorm ℝ V) (C : ℝ), 1 ≤ C ∧ (∀ x, N x = 0 → x = 0) ∧ (∀ x, N (B x) ≤ s * N x) ∧
      (∀ x, ‖x‖ ≤ N x ∧ N x ≤ C * ‖x‖) ∧ ∀ (k : ℕ) (x : V), ‖(B ^ k) x‖ ≤ C * s ^ k * ‖x‖ := by
  let D : V →L[ℝ] V := LinearMap.toContinuousLinearMap (s⁻¹ • B)
  have hD (k : ℕ) (x : V) : (D ^ k) x = ((s⁻¹ • B) ^ k) x := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih => rw [pow_succ, pow_succ]; exact ih _
  obtain ⟨C, hC1, hC⟩ := sum_converges D fun x => by
    simpa only [hD] using powers_vanish B hs h x
  let N : Seminorm ℝ V := Seminorm.of (fun x => ∑' k : ℕ, ‖(D ^ k) x‖)
    (fun x y => by
      rw [← (hC x).1.tsum_add (hC y).1]
      refine (hC (x + y)).1.tsum_le_tsum (fun k => ?_) ((hC x).1.add (hC y).1)
      rw [map_add]; exact norm_add_le _ _)
    (fun c x => by simp only [map_smul, norm_smul, tsum_mul_left])
  have hN (x) : N x = ∑' k : ℕ, ‖(D ^ k) x‖ := rfl
  -- one step takes away the first term
  have hstep (x : V) : N x = ‖x‖ + N (D x) := by
    rw [hN, (hC x).1.tsum_eq_zero_add, hN]
    simp only [pow_succ]; rfl
  have hle (x : V) : ‖x‖ ≤ N x := by
    rw [hstep]; exact le_add_of_nonneg_right (apply_nonneg _ _)
  have hB (x : V) : N (B x) ≤ s * N x := by
    have h1 : B x = s • D x := by
      change B x = s • s⁻¹ • B x
      rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    rw [h1, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hs]
    refine mul_le_mul_of_nonneg_left ?_ hs.le
    have := hstep x
    linarith [norm_nonneg x]
  refine ⟨N, C, hC1, fun x hx => norm_le_zero_iff.1 ((hle x).trans hx.le), hB,
    fun x => ⟨hle x, (hC x).2⟩, fun k x => ?_⟩
  have hk : N ((B ^ k) x) ≤ s ^ k * N x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      calc N (B ((B ^ k) x)) ≤ s * N ((B ^ k) x) := hB _
        _ ≤ s * (s ^ k * N x) := mul_le_mul_of_nonneg_left ih hs.le
        _ = _ := by ring
  calc ‖(B ^ k) x‖ ≤ s ^ k * N x := (hle _).trans hk
    _ ≤ s ^ k * (C * ‖x‖) := mul_le_mul_of_nonneg_left (hC x).2 (by positivity)
    _ = _ := by ring

/-- The complex eigenvalues of a real matrix with two rows. -/
theorem eig_two (A : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    Eig A.mulVecLin z ↔ z ^ 2 - (A.trace : ℂ) * z + (A.det : ℂ) = 0 := by
  rw [Eig, Matrix.charpoly_mulVecLin, Matrix.charpoly_fin_two]
  simp

/-- `top.fixed.fitting-norm.proof`: the fitting norm, the bound for the powers, and the closing
remark that a single step may enlarge a vector by any factor `K` although `0` is the only
eigenvalue. -/
theorem fitting_norm (B : Module.End ℝ V) {s : ℝ} (hs : 0 < s) (h : ∀ z, Eig B z → ‖z‖ < s) :
    (∃ (N : Seminorm ℝ V) (C : ℝ), 1 ≤ C ∧ (∀ x, N x = 0 → x = 0) ∧ (∀ x, N (B x) ≤ s * N x) ∧
      (∀ x, ‖x‖ ≤ N x ∧ N x ≤ C * ‖x‖) ∧ ∀ (k : ℕ) (x : V), ‖(B ^ k) x‖ ≤ C * s ^ k * ‖x‖) ∧
    ∀ K : ℝ, 0 < K → ∃ (T : Module.End ℝ (Fin 2 → ℝ)) (x : Fin 2 → ℝ),
      (∀ z, Eig T z → z = 0) ∧ x ≠ 0 ∧ ‖T x‖ = K * ‖x‖ := by
  refine ⟨exists_norm B hs h, fun K hK => ⟨(!![0, K; 0, 0] : Matrix _ _ ℝ).mulVecLin, ![0, 1],
    fun z hz => ?_, fun h => by simpa using congrFun h 1, ?_⟩⟩
  · rw [eig_two] at hz
    simpa [Matrix.trace_fin_two, Matrix.det_fin_two] using hz
  · simp [Pi.norm_def, Fin.univ_succ, abs_of_pos hK]

/-- The example in the remarks: `B(x, y) = (x/2 + 100 y, y/2)` has the only eigenvalue `1/2`, sends
`(0, 1)` to `(100, 1/2)`, and shrinks `max(|x|, 1000 |y|)` at least by the factor `0.6`. -/
theorem example_remark (T : Module.End ℝ (Fin 2 → ℝ))
    (hT : T = (!![1 / 2, 100; 0, 1 / 2] : Matrix _ _ ℝ).mulVecLin) :
    (∀ z, Eig T z ↔ z = 1 / 2) ∧ T ![0, 1] = ![100, 1 / 2] ∧
    ∀ x y : ℝ, T ![x, y] = ![x / 2 + 100 * y, y / 2] ∧
      max |x / 2 + 100 * y| (1000 * |y / 2|) ≤ 0.6 * max |x| (1000 * |y|) := by
  subst hT
  refine ⟨fun z => ?_, ?_, fun x y => ⟨?_, ?_⟩⟩
  · rw [eig_two]
    simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one]
    push_cast
    rw [show z ^ 2 - (1 / 2 + 1 / 2) * z + (1 / 2 * (1 / 2) - 100 * 0) = (z - 1 / 2) ^ 2 by ring,
      sq_eq_zero_iff, sub_eq_zero]
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp <;> ring
  · have h1 := le_max_left |x| (1000 * |y|)
    have h2 := le_max_right |x| (1000 * |y|)
    have h3 := abs_add_le (x / 2) (100 * y)
    rw [abs_div, abs_mul, abs_two, abs_of_pos (by norm_num : (0 : ℝ) < 100)] at h3
    refine max_le (by linarith) ?_
    rw [abs_div, abs_two]
    linarith [abs_nonneg y]

end Arche.Lessons.Next.N14Fixed.FittingNorm
