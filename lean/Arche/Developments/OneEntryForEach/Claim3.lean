import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint

set_option autoImplicit false

namespace Arche.Developments.OneEntryForEach.Claim3

open Filter Topology

/-!
Certificate for the claim `m3` of `dev.lin.spectral.infinite.one-entry-for-each-number`, stated in
the section "Almost finite". The scalars are the real or the complex numbers.
-/

/-- The space of the lists `x_0, x_1, ...` for which the sum of the `|x_i| ^ 2` is finite. -/
abbrev L2 (K : Type*) [RCLike K] := lp (fun _ : ℕ => K) 2

variable {K : Type*} [RCLike K]

/-- A list lies in the space exactly if the sum of the squares is finite. -/
theorem mem_iff (x : ℕ → K) : Memℓp x 2 ↔ Summable fun i => ‖x i‖ ^ 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp

/-- The square of the length is the sum of the squares of the entries. -/
theorem norm_sq (x : L2 K) : ‖x‖ ^ 2 = ∑' i, ‖x i‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x

/-- If each entry of `y` is at most `c` times the entry of `x`, then `|y| ≤ c |x|`. -/
theorem norm_le_of_entries {x y : L2 K} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, ‖y i‖ ≤ c * ‖x i‖) :
    ‖y‖ ≤ c * ‖x‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, norm_sq, norm_sq, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun i => ?_) ((mem_iff _).1 y.2) (((mem_iff _).1 x.2).mul_left _)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h i) 2

/-- The diagonal operator that multiplies the entry `x_i` by `a_i`, for numbers `a_i` with
`|a_i| ≤ 1`. -/
noncomputable def diag (a : ℕ → K) (ha : ∀ i, ‖a i‖ ≤ 1) : L2 K →L[K] L2 K :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun i => a i * x i, (mem_iff _).2 <| by
        refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun i => ?_) ((mem_iff _).1 x.2)
        rw [norm_mul]
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_of_le_one_left (norm_nonneg _) (ha i)) 2⟩
      map_add' := by
        intro x y
        ext i
        simp [mul_add]
      map_smul' := by
        intro c x
        ext i
        simp [mul_left_comm] } 1 (by
    intro x
    refine norm_le_of_entries zero_le_one fun i => ?_
    change ‖a i * x i‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (ha i) (norm_nonneg _))

@[simp] theorem diag_apply (a : ℕ → K) (ha : ∀ i, ‖a i‖ ≤ 1) (x : L2 K) (i : ℕ) :
    diag a ha x i = a i * x i := rfl

/-- The numbers `1/(i+1)` are at most 1. -/
theorem norm_entry (i : ℕ) : ‖(1 / (i + 1) : K)‖ = 1 / ((i : ℝ) + 1) := by
  have : ((i : K) + 1) = ((i + 1 : ℕ) : K) := by push_cast; rfl
  rw [this, norm_div, norm_one, RCLike.norm_natCast]
  push_cast
  rfl

theorem norm_entry_le (i : ℕ) : ‖(1 / (i + 1) : K)‖ ≤ 1 := by
  rw [norm_entry, div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]

/-- `T` multiplies the entry `x_i` by `1/(i+1)`. -/
noncomputable def T : L2 K →L[K] L2 K := diag (fun i => 1 / (i + 1)) norm_entry_le

/-- `Tk k` multiplies `x_i` by `1/(i+1)` for `i < k` and puts 0 for `i ≥ k`. -/
noncomputable def Tk (k : ℕ) : L2 K →L[K] L2 K :=
  diag (fun i => if i < k then 1 / (i + 1) else 0) (fun i => by
    split_ifs
    · exact norm_entry_le i
    · simp)

/-- `T x - Tk k x` is at most as long as `|x| / (k + 1)`. -/
theorem norm_sub_le (k : ℕ) (x : L2 K) : ‖T x - Tk k x‖ ≤ ‖x‖ / (k + 1) := by
  have h : ‖T x - Tk k x‖ ≤ (1 / ((k : ℝ) + 1)) * ‖x‖ := by
    refine norm_le_of_entries (by positivity) fun i => ?_
    change ‖(1 / (i + 1) : K) * x i - (if i < k then (1 / (i + 1) : K) else 0) * x i‖ ≤ _
    split_ifs with hi
    · rw [sub_self, norm_zero]
      positivity
    · rw [zero_mul, sub_zero, norm_mul, norm_entry]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have : (k : ℝ) ≤ i := by exact_mod_cast not_lt.1 hi
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
  rwa [one_div, inv_mul_eq_div] at h

/-- The image of `Tk k` is spanned by the first `k` lists with a single 1, so it has finite
dimension. -/
theorem finite_image (k : ℕ) :
    FiniteDimensional K (LinearMap.range (Tk k : L2 K →L[K] L2 K).toLinearMap) := by
  have hle : LinearMap.range (Tk k : L2 K →L[K] L2 K).toLinearMap ≤
      Submodule.span K ((fun i => lp.single 2 i (1 : K)) '' (Finset.range k : Set ℕ)) := by
    rintro _ ⟨x, rfl⟩
    have : (Tk k : L2 K →L[K] L2 K).toLinearMap x =
        ∑ i ∈ Finset.range k, ((1 / (i + 1) : K) * x i) • lp.single 2 i (1 : K) := by
      ext j
      change (if j < k then (1 / (j + 1) : K) else 0) * x j = _
      rw [FunLike.coe_sum, Finset.sum_apply]
      simp [lp.single_apply, Pi.single_apply]
    rw [this]
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, by simpa using hi, rfl⟩)
  have : FiniteDimensional K (Submodule.span K
      ((fun i => lp.single 2 i (1 : K)) '' (Finset.range k : Set ℕ)) : Submodule K (L2 K)) :=
    FiniteDimensional.span_of_finite K ((Finset.finite_toSet _).image _)
  exact Submodule.finiteDimensional_of_le hle

/-- Where a self-adjoint operator almost reaches its largest stretch `m`, its square almost
multiplies by `m ^ 2`. -/
theorem almost_eigenvector {H : Type*} [NormedAddCommGroup H] [InnerProductSpace K H]
    (A : H →L[K] H) (hA : ∀ x y, inner K (A x) y = inner K x (A y)) (x : ℕ → H)
    (hx : ∀ n, ‖x n‖ = 1) (hm : Tendsto (fun n => ‖A (x n)‖) atTop (𝓝 ‖A‖)) :
    Tendsto (fun n => A (A (x n)) - ((‖A‖ ^ 2 : ℝ) : K) • x n) atTop (𝓝 0) := by
  have hle : ∀ n, ‖A (A (x n)) - ((‖A‖ ^ 2 : ℝ) : K) • x n‖ ^ 2 ≤
      ‖A‖ ^ 4 - ‖A‖ ^ 2 * ‖A (x n)‖ ^ 2 := by
    intro n
    have h1 : RCLike.re (inner K (A (A (x n))) (((‖A‖ ^ 2 : ℝ) : K) • x n)) =
        ‖A‖ ^ 2 * ‖A (x n)‖ ^ 2 := by
      rw [inner_smul_right, hA, RCLike.re_ofReal_mul, ← norm_sq_eq_re_inner]
    have h2 : ‖A (A (x n))‖ ^ 2 ≤ (‖A‖ * ‖A (x n)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2
    rw [norm_sub_sq (𝕜 := K), h1, norm_smul, hx, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
    nlinarith
  have hlim : Tendsto (fun n => ‖A‖ ^ 4 - ‖A‖ ^ 2 * ‖A (x n)‖ ^ 2) atTop (𝓝 0) := by
    have := ((hm.pow 2).const_mul (‖A‖ ^ 2)).const_sub (‖A‖ ^ 4)
    convert this using 2
    ring
  have hsq := squeeze_zero (fun n => by positivity) hle hlim
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [Real.sqrt_sq, norm_nonneg] using hsq.sqrt

/-- The claim `m3`. -/
theorem certificate {K : Type*} [RCLike K] :
    -- what `T` and `Tk k` do
    (∀ (x : L2 K) (i : ℕ), T x i = 1 / (i + 1) * x i) ∧
    (∀ (k : ℕ) (x : L2 K) (i : ℕ), Tk k x i = if i < k then 1 / (i + 1) * x i else 0) ∧
    -- they differ by at most `1/(k+1)`
    (∀ (k : ℕ) (x : L2 K), ‖T x - Tk k x‖ ≤ ‖x‖ / (k + 1)) ∧
    (∀ k : ℕ, ‖(T : L2 K →L[K] L2 K) - Tk k‖ ≤ 1 / (k + 1)) ∧
    -- and `Tk k` has an image of finite dimension
    (∀ k : ℕ, FiniteDimensional K (LinearMap.range (Tk k : L2 K →L[K] L2 K).toLinearMap)) ∧
    -- a self-adjoint `A` and unit vectors on which it almost reaches its norm
    (∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace K H] [CompleteSpace H]
      (A : H →L[K] H), (∀ x y, inner K (A x) y = inner K x (A y)) →
      ∀ x : ℕ → H, (∀ n, ‖x n‖ = 1) → Tendsto (fun n => ‖A (x n)‖) atTop (𝓝 ‖A‖) →
        Tendsto (fun n => A (A (x n)) - ((‖A‖ ^ 2 : ℝ) : K) • x n) atTop (𝓝 0)) := by
  refine ⟨fun _ _ => rfl, fun k x i => ?_, norm_sub_le, fun k => ?_, finite_image,
    fun H _ _ _ A hA x hx hm => almost_eigenvector A hA x hx hm⟩
  · change (if i < k then (1 / (i + 1) : K) else 0) * x i = _
    split_ifs <;> simp
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    rw [one_div, inv_mul_eq_div]
    exact norm_sub_le k x

end Arche.Developments.OneEntryForEach.Claim3
