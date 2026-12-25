import Arche.Lessons.First.W5Exchange.Derivative
import Arche.Lessons.First.W5Exchange.DoubleSum
import Arche.Lessons.First.W5Exchange.Majorant
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

set_option autoImplicit false

/-!
# The exponential of a bounded linear map

Certificate for `ana.operators.exponential.proof`. The scalars `𝕜` are `ℝ` or `ℂ`, and `exp A` is
defined here as the sum of the series `∑ Aᵏ/k!`. Nothing about Mathlib's exponential in a Banach
algebra is used, only the series of the number `e^r`. The three cited theorems on exchanges of limits
are the certified ones of `W5Exchange`. The variable `t` is real. For the derivative
the space `V` is used as a real normed space, with `t • v = (t : 𝕜) • v` (`IsScalarTower ℝ 𝕜 V`).
This is no restriction: for `𝕜 = ℝ` it is `V` itself, and for `𝕜 = ℂ` Mathlib supplies it, as the
two examples at the end show.
-/

namespace Arche.Lessons.First.W5Operators.Exponential

open Filter Topology Finset
open scoped Nat
open Arche.Lessons.First.W5Near.Series Arche.Lessons.First.W5Exchange

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- The term `Aᵏ/k!` of the series. -/
noncomputable def term (A : V →L[𝕜] V) (k : ℕ) : V →L[𝕜] V := ((k ! : 𝕜)⁻¹) • A ^ k

/-- The sum of the series `∑ Aᵏ/k!`. -/
noncomputable def exp (A : V →L[𝕜] V) : V →L[𝕜] V := ∑' k, term A k

/-! ### Step 1. The series converges -/

/-- `‖Aᵏ‖ ≤ ‖A‖ᵏ`, where the identity has at most the norm `1`. -/
theorem norm_pow_le_pow (A : V →L[𝕜] V) (k : ℕ) : ‖A ^ k‖ ≤ ‖A‖ ^ k := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simpa [ContinuousLinearMap.one_def] using ContinuousLinearMap.norm_id_le (𝕜 := 𝕜) (E := V)
  · exact norm_pow_le' A hk

theorem norm_term_le (A : V →L[𝕜] V) (k : ℕ) : ‖term A k‖ ≤ ‖A‖ ^ k / k ! := by
  rw [term, norm_smul, norm_inv, RCLike.norm_natCast, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le_pow A k) (by positivity)

/-- The series of the number `e^r`. -/
theorem hasSum_real (r : ℝ) : HasSum (fun k : ℕ => r ^ k / k !) (Real.exp r) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp r

theorem summable_norm_term (A : V →L[𝕜] V) : Summable fun k => ‖term A k‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_term_le A) (hasSum_real ‖A‖).summable

theorem tsum_norm_term_le (A : V →L[𝕜] V) : ∑' k, ‖term A k‖ ≤ Real.exp ‖A‖ :=
  (hasSum_real ‖A‖).tsum_eq ▸
    (summable_norm_term A).tsum_le_tsum (norm_term_le A) (hasSum_real ‖A‖).summable

variable [CompleteSpace V]

theorem hasSum_exp (A : V →L[𝕜] V) : HasSum (term A) (exp A) :=
  (summable_norm_term A).of_norm.hasSum

omit [CompleteSpace V] in
theorem norm_exp_le (A : V →L[𝕜] V) : ‖exp A‖ ≤ Real.exp ‖A‖ :=
  (norm_tsum_le_tsum_norm (summable_norm_term A)).trans (tsum_norm_term_le A)

/-! ### Step 2. The product rule -/

omit [CompleteSpace V] in
/-- Every finite part of the table `AʲBᵏ/(j!k!)` has a total length of at most `e^‖A‖ e^‖B‖`. -/
theorem finite_part_le (A B : V →L[𝕜] V) (F : Finset (ℕ × ℕ)) :
    ∑ p ∈ F, ‖term A p.1 * term B p.2‖ ≤ Real.exp ‖A‖ * Real.exp ‖B‖ := by
  have sub : F ⊆ F.image Prod.fst ×ˢ F.image Prod.snd := fun p hp =>
    mem_product.2 ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩
  have part : ∀ (C : V →L[𝕜] V) (s : Finset ℕ), ∑ k ∈ s, ‖term C k‖ ≤ Real.exp ‖C‖ := fun C s =>
    ((summable_norm_term C).sum_le_tsum s fun _ _ => norm_nonneg _).trans (tsum_norm_term_le C)
  calc ∑ p ∈ F, ‖term A p.1 * term B p.2‖
      ≤ ∑ p ∈ F.image Prod.fst ×ˢ F.image Prod.snd, ‖term A p.1 * term B p.2‖ :=
        sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => norm_nonneg _
    _ ≤ ∑ p ∈ F.image Prod.fst ×ˢ F.image Prod.snd, ‖term A p.1‖ * ‖term B p.2‖ :=
        sum_le_sum fun _ _ => norm_mul_le _ _
    _ = (∑ j ∈ F.image Prod.fst, ‖term A j‖) * ∑ k ∈ F.image Prod.snd, ‖term B k‖ := by
        rw [sum_mul_sum, sum_product]
    _ ≤ _ := mul_le_mul (part A _) (part B _) (sum_nonneg fun _ _ => norm_nonneg _)
        (Real.exp_pos _).le

omit [NormedSpace 𝕜 V] [CompleteSpace V] in
/-- The pairs `(j,k)` with `j + k < n`, added diagonal by diagonal. -/
theorem sum_diagonals (b : ℕ × ℕ → V) (n : ℕ) :
    ∑ p ∈ range n ×ˢ range n with p.1 + p.2 < n, b p
      = ∑ m ∈ range n, ∑ p ∈ antidiagonal m, b p := by
  rw [← sum_fiberwise_of_maps_to (t := range n) (g := fun p : ℕ × ℕ => p.1 + p.2)
    fun p hp => mem_range.2 (mem_filter.1 hp).2]
  refine sum_congr rfl fun m hm => sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [mem_filter, mem_product, mem_range, mem_antidiagonal] at hm ⊢
  omega

omit [NormedSpace 𝕜 V] [CompleteSpace V] in
/-- The partial sums that end with a full diagonal converge to the sum of the table. -/
theorem diagonals {b : ℕ × ℕ → V} {M : ℝ} {s : V}
    (hM : ∀ F : Finset (ℕ × ℕ), ∑ p ∈ F, ‖b p‖ ≤ M) {σ : ℕ ≃ ℕ × ℕ}
    (hs : ConvergesTo (fun i => b (σ i)) s) :
    ConvergesTo (fun m => ∑ p ∈ antidiagonal m, b p) s := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨F₀, h₀⟩ := DoubleSum.rest_small hM (half_pos hε)
  obtain ⟨N, hN⟩ := DoubleSum.box_contains F₀
  refine ⟨2 * N, fun n hn => ?_⟩
  have sub : F₀ ⊆ (range n ×ˢ range n).filter fun p => p.1 + p.2 < n := fun p hp => by
    have := mem_product.1 (hN N le_rfl N le_rfl hp)
    simp only [mem_filter, mem_product, mem_range] at this ⊢
    omega
  rw [← sum_diagonals, dist_eq_norm]
  calc _ = ‖(∑ p ∈ range n ×ˢ range n with p.1 + p.2 < n, b p - ∑ p ∈ F₀, b p)
        - (s - ∑ p ∈ F₀, b p)‖ := by congr 1; abel
    _ ≤ _ := norm_sub_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le (DoubleSum.near_of_subset h₀ sub)
        (DoubleSum.enumeration_near h₀ hs)
    _ = ε := add_halves ε

/-- Rows first gives `exp(A) exp(B)`, so the diagonals have this sum too. -/
theorem rows_diagonals (A B : V →L[𝕜] V) :
    ConvergesTo (fun n => ∑ p ∈ antidiagonal n, term A p.1 * term B p.2) (exp A * exp B) := by
  obtain ⟨s, hσ, ⟨r, hr, -, hrs⟩, -⟩ := DoubleSum.double_sum_pairs (finite_part_le A B)
  have row : ∀ j, r j = term A j * exp B := fun j =>
    tendsto_nhds_unique (hr j).2 ((hasSum_exp B).mul_left (term A j)).tendsto_sum_nat
  have total : s = exp A * exp B := by
    rw [funext row] at hrs
    exact tendsto_nhds_unique hrs ((hasSum_exp A).mul_right (exp B)).tendsto_sum_nat
  exact total ▸ diagonals (finite_part_le A B) (hσ Nat.pairEquiv.symm).2

omit [CompleteSpace V] in
/-- The binomial theorem: a diagonal has the sum `(A+B)ⁿ/n!`, because `A` and `B` commute. -/
theorem diagonal {A B : V →L[𝕜] V} (h : A * B = B * A) (n : ℕ) :
    ∑ p ∈ antidiagonal n, term A p.1 * term B p.2 = term (A + B) n := by
  rw [term, Commute.add_pow' h, smul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [← mem_antidiagonal.1 hp, term, term, smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul 𝕜,
    smul_smul]
  congr 1
  have key : ((p.1 + p.2).choose p.1 : 𝕜) * p.1 ! * p.2 ! = (p.1 + p.2)! := by
    rw [Nat.choose_symm_add]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial p.1 p.2
  have h1 : (p.1 ! : 𝕜) ≠ 0 := by exact_mod_cast p.1.factorial_ne_zero
  have h2 : (p.2 ! : 𝕜) ≠ 0 := by exact_mod_cast p.2.factorial_ne_zero
  have h3 : ((p.1 + p.2)! : 𝕜) ≠ 0 := by exact_mod_cast (p.1 + p.2).factorial_ne_zero
  field_simp
  rw [← key]
  ring

/-- If `AB = BA`, then `exp(A+B) = exp(A) exp(B)`. -/
theorem exp_add {A B : V →L[𝕜] V} (h : A * B = B * A) : exp (A + B) = exp A * exp B := by
  have key := rows_diagonals A B
  rw [funext (diagonal h)] at key
  exact tendsto_nhds_unique (hasSum_exp (A + B)).tendsto_sum_nat key

omit [CompleteSpace V] in
theorem exp_zero : exp (0 : V →L[𝕜] V) = 1 := by
  rw [exp, tsum_eq_single 0 fun k hk => by simp [term, hk]]
  simp [term]

theorem exp_mul_exp_neg (A : V →L[𝕜] V) : exp A * exp (-A) = 1 := by
  rw [← exp_add (by simp), add_neg_cancel, exp_zero]

theorem exp_neg_mul_exp (A : V →L[𝕜] V) : exp (-A) * exp A = 1 := by
  rw [← exp_add (by simp), neg_add_cancel, exp_zero]

/-! ### Step 3. The derivative -/

/-- `A exp(B) = exp(B) A` if `A` and `B` commute, term by term. -/
theorem mul_exp_comm (A B : V →L[𝕜] V) (h : Commute A B) : A * exp B = exp B * A := by
  have hs := (hasSum_exp B).summable
  rw [exp, ← hs.tsum_mul_left, ← hs.tsum_mul_right]
  exact tsum_congr fun k => ((h.pow_right k).smul_right _).eq

variable [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V]

omit [CompleteSpace V] in
/-- The terms of the series for `exp(tA)` are `tᵏ Aᵏ/k!`. -/
theorem term_smul (A : V →L[𝕜] V) (t : ℝ) (k : ℕ) : term ((t : 𝕜) • A) k = t ^ k • term A k := by
  ext v
  simp only [term, smul_pow, _root_.smul_apply]
  rw [smul_comm, RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.ofReal_pow]

/-- The partial sum `f_n(t) = ∑ tᵏAᵏ/k!` over `k ≤ n`. -/
noncomputable def partialSum (A : V →L[𝕜] V) (n : ℕ) (t : ℝ) : V →L[𝕜] V :=
  ∑ k ∈ range (n + 1), t ^ k • term A k

omit [CompleteSpace V] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V] in
theorem succ_smul_term (A : V →L[𝕜] V) (k : ℕ) :
    ((k + 1 : ℕ) : 𝕜) • term A (k + 1) = A * term A k := by
  rw [term, term, smul_smul, mul_smul_comm, ← pow_succ', Nat.factorial_succ]
  congr 1
  have h1 : ((k + 1 : ℕ) : 𝕜) ≠ 0 := by exact_mod_cast k.succ_ne_zero
  push_cast at h1 ⊢
  rw [mul_inv, mul_inv_cancel_left₀ h1]

omit [CompleteSpace V] in
/-- `f_n'(t) = A f_{n-1}(t)`, written as the sum of `tᵏ A Aᵏ/k!` over `k < n`. -/
theorem hasDerivAt_partialSum (A : V →L[𝕜] V) (n : ℕ) (t : ℝ) :
    HasDerivAt (partialSum A n) (∑ k ∈ range n, t ^ k • (A * term A k)) t := by
  have h : HasDerivAt (partialSum A n)
      (∑ k ∈ range (n + 1), ((k : ℝ) * t ^ (k - 1)) • term A k) t := by
    unfold partialSum
    refine HasDerivAt.fun_sum fun k _ => ?_
    exact HasDerivAt.smul_const (hasDerivAt_pow k t) (term A k)
  convert h using 1
  rw [sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, zero_smul, add_zero, Nat.add_sub_cancel]
  refine sum_congr rfl fun k _ => ?_
  rw [← succ_smul_term, mul_comm, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]

omit [CompleteSpace V] in
/-- On `|t| ≤ R` the terms of the derivatives are bounded by `R^k ‖A‖^(k+1)/k!`. -/
theorem norm_deriv_term_le (A : V →L[𝕜] V) {R t : ℝ} (ht : |t| ≤ R) (k : ℕ) :
    ‖t ^ k • (A * term A k)‖ ≤ ‖A‖ * ((R * ‖A‖) ^ k / k !) := by
  have hR : 0 ≤ R := (abs_nonneg t).trans ht
  rw [norm_smul, norm_pow, Real.norm_eq_abs]
  calc |t| ^ k * ‖A * term A k‖ ≤ R ^ k * (‖A‖ * (‖A‖ ^ k / k !)) := by
        gcongr
        exact (norm_mul_le _ _).trans (by gcongr; exact norm_term_le A k)
    _ = _ := by rw [mul_pow]; ring

/-- `t ↦ exp(tA)` has the derivative `A exp(tA)`. -/
theorem hasDerivAt_exp (A : V →L[𝕜] V) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp ((s : 𝕜) • A)) (A * exp ((t : 𝕜) • A)) t := by
  -- the interval `|s| ≤ R`
  set R := |t| + 1
  have limit : ∀ s : ℝ, ∑' k, s ^ k • (A * term A k) = A * exp ((s : 𝕜) • A) := fun s => by
    rw [exp, ← (hasSum_exp ((s : 𝕜) • A)).summable.tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [term_smul]
    ext v
    simp only [_root_.smul_apply, mul_apply_eq_comp]
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul]
  have summable : ∀ s : ℝ, Summable fun k => s ^ k • (A * term A k) := fun s =>
    .of_norm_bounded ((hasSum_real (|s| * ‖A‖)).summable.mul_left ‖A‖)
      fun k => norm_deriv_term_le A le_rfl k
  have uniform : TendstoUniformlyOn (fun n (s : ℝ) => ∑ k ∈ range n, s ^ k • (A * term A k))
      (fun s : ℝ => A * exp ((s : 𝕜) • A)) atTop (Set.Icc (-R) R) := by
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    refine Majorant.uniformly (S := Set.Icc (-R) R)
      (f := fun k s => (s : ℝ) ^ k • (A * term A k))
      (M := fun k => ‖A‖ * ((R * ‖A‖) ^ k / k !)) (T := ‖A‖ * Real.exp (R * ‖A‖))
      (fun k s => norm_deriv_term_le A (abs_le.2 s.2) k)
      ((hasSum_real (R * ‖A‖)).mul_left ‖A‖).tendsto_sum_nat fun s => ?_
    have := (summable s).hasSum.tendsto_sum_nat
    rwa [limit] at this
  have pointwise : ∀ s : ℝ, Tendsto (fun n => partialSum A n s) atTop (𝓝 (exp ((s : 𝕜) • A))) :=
    fun s => by
      have := (hasSum_exp ((s : 𝕜) • A)).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      refine this.congr fun n => ?_
      exact sum_congr rfl fun k _ => term_smul A s k
  have hR : 0 < R := by positivity
  obtain ⟨F, hF, hd⟩ := Derivative.exchange_derivative (I := Set.Icc (-R) R) Set.ordConnected_Icc
    ⟨-R, ⟨le_rfl, by linarith⟩, R, ⟨by linarith, le_rfl⟩, by linarith⟩ (Metric.isBounded_Icc _ _)
    (fun n s _ => (hasDerivAt_partialSum A n s).hasDerivWithinAt) uniform
    ⟨0, ⟨by linarith, hR.le⟩, _, pointwise 0⟩
  -- the uniform limit of the `f_n` is `exp(sA)`
  have hFe : ∀ s ∈ Set.Icc (-R) R, exp ((s : 𝕜) • A) = F s := fun s hs =>
    tendsto_nhds_unique (pointwise s) (hF.tendsto_at hs)
  have inside : -R < t ∧ t < R := abs_lt.1 (lt_add_one |t|)
  have ht : t ∈ Set.Icc (-R) R := ⟨inside.1.le, inside.2.le⟩
  exact ((hd t ht).congr hFe (hFe t ht)).hasDerivAt (Icc_mem_nhds inside.1 inside.2)

/-! ### Step 4. The equation -/

omit [CompleteSpace V] in
/-- The product rule for `T(t) v(t)`. -/
theorem product_rule {T : ℝ → V →L[𝕜] V} {T' : V →L[𝕜] V} {v : ℝ → V} {v' : V} {t : ℝ}
    (hT : HasDerivAt T T' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => T s (v s)) (T' (v t) + T t v') t :=
  HasDerivAt.clm_apply
    ((ContinuousLinearMap.restrictScalarsL 𝕜 V V ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hT) hv

/-- `x(t) = exp(tA)x₀` solves the equation. -/
theorem solves (A : V →L[𝕜] V) (x₀ : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp ((s : 𝕜) • A) x₀) (A (exp ((t : 𝕜) • A) x₀)) t := by
  simpa using product_rule (hasDerivAt_exp A t) (hasDerivAt_const t x₀)

/-- For a solution `y` the function `z(t) = exp(-tA) y(t)` has the derivative zero. -/
theorem hasDerivAt_zero (A : V →L[𝕜] V) {y : ℝ → V} (hy : ∀ t, HasDerivAt y (A (y t)) t) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (-((s : 𝕜) • A)) (y s)) 0 t := by
  have h := hasDerivAt_exp (-A) t
  rw [mul_exp_comm (-A) _ ((Commute.refl (-A)).smul_right _)] at h
  simp only [smul_neg] at h
  convert product_rule h (hy t) using 1
  simp

/-- The solution is the only one. -/
theorem unique (A : V →L[𝕜] V) (x₀ : V) {y : ℝ → V} (hy : ∀ t, HasDerivAt y (A (y t)) t)
    (h0 : y 0 = x₀) (t : ℝ) : y t = exp ((t : 𝕜) • A) x₀ := by
  -- `z` is constant, by the mean value inequality with the bound `0`
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (fun s _ => (hasDerivAt_zero A hy s).hasDerivWithinAt) (fun s _ => by simp)
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
  have h' : exp (-((t : 𝕜) • A)) (y t) = x₀ := by
    rw [h, h0]
    simp [exp_zero]
  rw [← h', ← mul_apply_eq_comp, exp_mul_exp_neg, one_apply_eq_self]

/-- `ana.operators.exponential.proof`. All four parts of `ana.operators.exponential`. -/
theorem exponential (A : V →L[𝕜] V) :
    ((Summable fun k : ℕ => ‖((k ! : 𝕜)⁻¹) • A ^ k‖) ∧
      HasSum (fun k : ℕ => ((k ! : 𝕜)⁻¹) • A ^ k) (exp A) ∧ ‖exp A‖ ≤ Real.exp ‖A‖) ∧
    ((∀ B : V →L[𝕜] V, A * B = B * A → exp (A + B) = exp A * exp B) ∧
      exp A * exp (-A) = 1 ∧ exp (-A) * exp A = 1) ∧
    (∀ t : ℝ, HasDerivAt (fun s : ℝ => exp ((s : 𝕜) • A)) (A * exp ((t : 𝕜) • A)) t ∧
      A * exp ((t : 𝕜) • A) = exp ((t : 𝕜) • A) * A) ∧
    ∀ (x₀ : V) (x : ℝ → V),
      ((∀ t, HasDerivAt x (A (x t)) t) ∧ x 0 = x₀) ↔ x = fun t : ℝ => exp ((t : 𝕜) • A) x₀ := by
  refine ⟨⟨summable_norm_term A, hasSum_exp A, norm_exp_le A⟩,
    ⟨fun B h => exp_add h, exp_mul_exp_neg A, exp_neg_mul_exp A⟩,
    fun t => ⟨hasDerivAt_exp A t, mul_exp_comm A _ ((Commute.refl A).smul_right _)⟩,
    fun x₀ x => ⟨fun h => funext (unique A x₀ h.1 h.2), ?_⟩⟩
  rintro rfl
  exact ⟨solves A x₀, by simp [exp_zero]⟩

/-- A real Banach space needs no further structure. -/
example {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] (A : W →L[ℝ] W)
    (t : ℝ) : HasDerivAt (fun s : ℝ => exp (s • A)) (A * exp (t • A)) t :=
  ((exponential A).2.2.1 t).1

/-- A complex Banach space needs no further structure. -/
example {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W] (A : W →L[ℂ] W)
    (t : ℝ) : HasDerivAt (fun s : ℝ => exp ((s : ℂ) • A)) (A * exp ((t : ℂ) • A)) t :=
  ((exponential A).2.2.1 t).1

end Arche.Lessons.First.W5Operators.Exponential
