import Arche.Lessons.Next.C4Numeric.Iteration

/-!
`lin.numeric.false-each-step`: a repetition may converge although its first steps make vectors
much longer.
-/

set_option autoImplicit false

open Matrix Finset Filter Topology
noncomputable section
namespace Arche.Lessons.Next.C4Numeric.EachStep

open Arche.Lessons.Next.C4Numeric.Iteration

/-- The matrix of the witness. -/
def W : Matrix (Fin 2) (Fin 2) ℝ := !![1/2, 100; 0, 1/2]

lemma W_pow (k : ℕ) : W ^ k = (1 / 2 ^ k : ℝ) • !![1, 200 * (k : ℝ); 0, 1] := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih, W]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

lemma W_spectrum : spectrum ℂ (W.map Complex.ofReal) = {(1/2 : ℂ)} := by
  ext z
  rw [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Set.mem_singleton_iff]
  have : (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z - W.map Complex.ofReal).det
      = (z - 1/2) ^ 2 := by
    rw [det_fin_two]
    simp [W, algebraMap_matrix_apply]
    ring
  rw [this, pow_eq_zero_iff two_ne_zero, sub_eq_zero]

/-- With an orthonormal basis of eigenvectors for numbers of absolute value at most `1`, no
vector becomes longer. -/
lemma orthonormal {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [Fintype ι] (T : E →ₗ[𝕜] E) (e : OrthonormalBasis ι 𝕜 E) (μ : ι → 𝕜)
    (he : ∀ i, T (e i) = μ i • e i) (hμ : ∀ i, ‖μ i‖ ≤ 1) (x : E) : ‖T x‖ ≤ ‖x‖ := by
  have hT : T x = ∑ i, (μ i * e.repr x i) • e i := by
    conv_lhs => rw [← e.sum_repr x]
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, he, smul_smul, mul_comm]
  have coord (i : ι) : e.repr (T x) i = μ i * e.repr x i := by
    classical
    rw [hT, map_sum]
    simp only [map_smul, e.repr_self, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [sum_eq_single i (fun j _ hj => by simp [hj.symm]) (by simp)]
    simp
  rw [← e.repr.norm_map (T x), ← e.repr.norm_map x, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (sum_le_sum fun i _ => ?_)
  rw [coord, norm_mul]
  have := mul_le_of_le_one_left (norm_nonneg (e.repr x i)) (hμ i)
  gcongr

variable {n : ℕ}

lemma lin_apply {𝕜 : Type*} [RCLike 𝕜] (G : Matrix (Fin n) (Fin n) 𝕜)
    (x : EuclideanSpace 𝕜 (Fin n)) : toEuclideanLin G x = WithLp.toLp 2 (G *ᵥ x.ofLp) := rfl

/-- The norm `∑_{i<K} |G^i x|`: one step takes away `|x|` and adds `|G^K x|`. -/
lemma norm_complex (G : Matrix (Fin n) (Fin n) ℂ) (h : ∀ z ∈ spectrum ℂ G, ‖z‖ < 1) :
    ∃ N : Seminorm ℂ (Fin n → ℂ), (∀ x, N x = 0 → x = 0) ∧ ∀ x, x ≠ 0 → N (G *ᵥ x) < N x := by
  have lim := (Arche.Lessons.Positive.Powers.scaling G).mpr h
  -- some power makes every nonzero vector shorter
  obtain ⟨K, K0, hK⟩ : ∃ K, 0 < K ∧ ∀ x, x ≠ 0 → ‖G ^ K *ᵥ x‖ < ‖x‖ := by
    have small (i j : Fin n) : ∀ᶠ k : ℕ in atTop, ‖(G ^ k) i j‖ < 1 / (n + 1) := by
      have := ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp lim i)) j).norm
      have z : ‖(0 : Matrix (Fin n) (Fin n) ℂ) i j‖ = 0 := norm_zero
      rw [z] at this
      exact this.eventually (gt_mem_nhds (by positivity))
    obtain ⟨K, hK, K0⟩ := ((eventually_all.mpr fun i => eventually_all.mpr (small i)).and
      (eventually_gt_atTop 0)).exists
    refine ⟨K, K0, fun x hx => (pi_norm_lt_iff (norm_pos_iff.mpr hx)).mpr fun i => ?_⟩
    have nx := norm_pos_iff.mpr hx
    calc ‖(G ^ K *ᵥ x) i‖ ≤ ∑ j : Fin n, 1 / ((n : ℝ) + 1) * ‖x‖ := by
          change ‖∑ j, (G ^ K) i j * x j‖ ≤ _
          refine norm_sum_le_of_le _ fun j _ => ?_
          rw [norm_mul]
          exact mul_le_mul (hK i j).le (norm_le_pi_norm x j) (norm_nonneg _) (by positivity)
      _ = n / (n + 1) * ‖x‖ := by simp; ring
      _ < ‖x‖ := by
          have : (n : ℝ) / (n + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
          exact mul_lt_of_lt_one_left nx this
  let N : Seminorm ℂ (Fin n → ℂ) := Seminorm.of (fun x => ∑ i ∈ range K, ‖G ^ i *ᵥ x‖)
    (fun x y => by
      rw [← sum_add_distrib]
      exact sum_le_sum fun i _ => by rw [mulVec_add]; exact norm_add_le _ _)
    (fun a x => by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [mulVec_smul, norm_smul])
  have val (x : Fin n → ℂ) : N x = ∑ i ∈ range K, ‖G ^ i *ᵥ x‖ := rfl
  refine ⟨N, fun x hx => ?_, fun x hx => ?_⟩
  · rw [val, sum_eq_zero_iff_of_nonneg fun _ _ => norm_nonneg _] at hx
    simpa using hx 0 (mem_range.mpr K0)
  · have e : N (G *ᵥ x) + ‖x‖ = N x + ‖G ^ K *ᵥ x‖ := by
      have a := sum_range_succ (fun i => ‖G ^ i *ᵥ x‖) K
      rw [sum_range_succ'] at a
      simp only [pow_zero, one_mulVec] at a
      rw [val, val, ← a]
      simp only [mulVec_mulVec, pow_succ]
    linarith [hK x hx]

/-- The same for a real matrix and a norm on the real vectors. -/
lemma norm_real (G : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ z ∈ spectrum ℂ (G.map Complex.ofReal), ‖z‖ < 1) :
    ∃ N : Seminorm ℝ (Fin n → ℝ), (∀ x, N x = 0 → x = 0) ∧ ∀ x, x ≠ 0 → N (G *ᵥ x) < N x := by
  obtain ⟨N, h0, hN⟩ := norm_complex _ h
  let ι : (Fin n → ℝ) → Fin n → ℂ := fun x i => (x i : ℂ)
  have inj {x : Fin n → ℝ} (hx : ι x = 0) : x = 0 := by
    ext i
    have := congrFun hx i
    simpa [ι] using this
  refine ⟨Seminorm.of (fun x => N (ι x)) (fun x y => ?_) (fun a x => ?_), fun x hx => ?_,
    fun x hx => ?_⟩
  · have : ι (x + y) = ι x + ι y := by ext i; simp [ι]
    rw [this]
    exact map_add_le_add N _ _
  · have : ι (a • x) = (a : ℂ) • ι x := by ext i; simp [ι]
    rw [this, map_smul_eq_mul, Complex.norm_real]
  · exact inj (h0 _ hx)
  · have : ι (G *ᵥ x) = G.map Complex.ofReal *ᵥ ι x := by
      ext i
      simp [ι, mulVec, dotProduct]
    change N (ι (G *ᵥ x)) < N (ι x)
    rw [this]
    exact hN _ fun e => hx (inj e)

/-- A real symmetric matrix with small eigenvalues makes no vector longer. -/
lemma symmetric (G : Matrix (Fin n) (Fin n) ℝ) (hs : G.IsSymm)
    (h : ∀ z ∈ spectrum ℂ (G.map Complex.ofReal), ‖z‖ < 1) (x : EuclideanSpace ℝ (Fin n)) :
    ‖toEuclideanLin G x‖ ≤ ‖x‖ := by
  have hH : G.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hs
  refine orthonormal (toEuclideanLin G) hH.eigenvectorBasis hH.eigenvalues (fun i => ?_)
    (fun i => ?_) x
  · have := hH.mulVec_eigenvectorBasis i
    ext j
    simpa [lin_apply] using congrFun this j
  · have mem : ((hH.eigenvalues i : ℝ) : ℂ) ∈ spectrum ℂ (G.map Complex.ofReal) := by
      have m := hH.eigenvalues_mem_spectrum_real i
      rw [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at m ⊢
      have := congrArg Complex.ofRealHom m
      rw [RingHom.map_det, map_zero] at this
      rw [← this]
      congr 1
      ext a b
      by_cases hab : a = b <;> simp [algebraMap_matrix_apply, hab]
    simpa using (h _ mem).le

/-- lin.numeric.false-each-step.witness: the matrix, its eigenvalues, the long vector, the powers,
the negation of the claim, and the three sentences of "What is true". -/
theorem falseEachStep :
    spectrum ℂ (W.map Complex.ofReal) = {(1/2 : ℂ)} ∧
    W *ᵥ ![0, 1] = ![100, 1/2] ∧
    (‖(!₂[100, 1/2] : EuclideanSpace ℝ (Fin 2))‖ = √10000.25 ∧
      ‖(!₂[0, 1] : EuclideanSpace ℝ (Fin 2))‖ = 1 ∧
      ‖(1/2 : ℝ) • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))‖ = 1/2 ∧
      100 < √10000.25 ∧ √10000.25 < 100.002) ∧
    (∀ k : ℕ, W ^ k = (1 / 2 ^ k : ℝ) • !![1, 200 * (k : ℝ); 0, 1]) ∧
    ((W ^ 1) 0 1 = 100 ∧ (W ^ 2) 0 1 = 100 ∧ (W ^ 3) 0 1 = 75 ∧ (W ^ 4) 0 1 = 50 ∧
      (W ^ 5) 0 1 = 31.25 ∧ (W ^ 20) 0 1 < 0.004) ∧
    (¬ ∀ (n : ℕ) (G : Matrix (Fin n) (Fin n) ℝ),
      (∀ z ∈ spectrum ℂ (G.map Complex.ofReal), ‖z‖ < 1) →
        ∀ x : EuclideanSpace ℝ (Fin n), ‖toEuclideanLin G x‖ ≤ ‖x‖) ∧
    (∀ (n : ℕ) (G : Matrix (Fin n) (Fin n) ℝ), G.IsSymm →
      (∀ z ∈ spectrum ℂ (G.map Complex.ofReal), ‖z‖ < 1) →
        ∀ x : EuclideanSpace ℝ (Fin n), ‖toEuclideanLin G x‖ ≤ ‖x‖) ∧
    (∀ (n : ℕ) (G : Matrix (Fin n) (Fin n) ℂ)
      (e : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) (μ : Fin n → ℂ),
      (∀ i, toEuclideanLin G (e i) = μ i • e i) → (∀ z ∈ spectrum ℂ G, ‖z‖ < 1) →
        ∀ x : EuclideanSpace ℂ (Fin n), ‖toEuclideanLin G x‖ ≤ ‖x‖) ∧
    (∀ (n : ℕ) (G : Matrix (Fin n) (Fin n) ℂ), (∀ z ∈ spectrum ℂ G, ‖z‖ < 1) →
      ∃ N : Seminorm ℂ (Fin n → ℂ), (∀ x, N x = 0 → x = 0) ∧ ∀ x, x ≠ 0 → N (G *ᵥ x) < N x) ∧
    (∀ (n : ℕ) (G : Matrix (Fin n) (Fin n) ℝ),
      (∀ z ∈ spectrum ℂ (G.map Complex.ofReal), ‖z‖ < 1) →
      ∃ N : Seminorm ℝ (Fin n → ℝ), (∀ x, N x = 0 → x = 0) ∧ ∀ x, x ≠ 0 → N (G *ᵥ x) < N x) := by
  have image : W *ᵥ ![0, 1] = ![100, 1/2] := by
    ext i; fin_cases i <;> simp [W, mulVec, dotProduct, Fin.sum_univ_two]
  have len : ‖(!₂[100, 1/2] : EuclideanSpace ℝ (Fin 2))‖ = √10000.25 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num
  have one : ‖(!₂[0, 1] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num
  have big : 100 < √10000.25 := Real.lt_sqrt_of_sq_lt (by norm_num)
  refine ⟨W_spectrum, image, ⟨len, one, ?_, big, ?_⟩, W_pow, ?_, ?_, fun n G => symmetric G, ?_,
    fun n G => norm_complex G, fun n G => norm_real G⟩
  · rw [norm_smul, one]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  · simp only [W_pow]
    norm_num
  · intro claim
    have := claim 2 W (by rw [W_spectrum]; rintro z rfl; norm_num) !₂[0, 1]
    have e : toEuclideanLin W !₂[0, 1] = !₂[100, 1/2] := by
      rw [lin_apply]
      exact congrArg (WithLp.toLp 2) image
    rw [e, len, one] at this
    linarith
  · intro n G e μ he h
    refine orthonormal _ e μ he fun i => (h (μ i) ?_).le
    rw [← Matrix.spectrum_mulVecLin, ← Module.End.hasEigenvalue_iff_mem_spectrum]
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := (e i).ofLp)
      ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h0 => ?_⟩
    · have := congrArg WithLp.ofLp (he i)
      simpa [lin_apply] using this
    · exact e.toBasis.ne_zero i (by ext j; simpa using congrFun h0 j)

end Arche.Lessons.Next.C4Numeric.EachStep
