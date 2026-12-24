import Arche.Lessons.Distributions.Shared
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
open Set Filter TopologicalSpace Metric
open scoped Topology ContDiff
open Arche.Lessons.Distributions.Partial Arche.Lessons.Distributions.TestFunctions
open Arche.Lessons.Distributions.Shared
namespace Arche.Lessons.Distributions.TestMetric

/-!
# The complete metric space `𝒟_K`

Step 1 of `ana.distributions.limits.proof`: the metric `∑ 2^{-N} min(1, ‖φ - ψ‖_N)`.
-/

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord n E]

/-- If all partial derivatives of a sequence of smooth functions converge uniformly, the limit is
smooth and the limits are its derivatives. -/
theorem limit_smooth [FiniteDimensional ℝ E] {f : ℕ → E → ℂ} (hf : ∀ j, ContDiff ℝ ∞ (f j))
    {g : List (Fin n) → E → ℂ} (h : ∀ w, TendstoUniformly (fun j => W w (f j)) (g w) atTop) :
    ContDiff ℝ ∞ (g []) ∧ ∀ w, W w (g []) = g w := by
  let L (i : Fin n) : ℂ →L[ℝ] E →L[ℝ] ℂ :=
    StrongDual.smulRightL ℝ E ℂ (LinearMap.toContinuousLinearMap (coord i : E →ₗ[ℝ] ℝ))
  have Lapp (i : Fin n) (z : ℂ) (v : E) : L i z v = (coord i v : ℝ) • z := rfl
  -- The derivative of a smooth function in the coordinates.
  have full (f : E → ℂ) (x : E) : fderiv ℝ f x = ∑ i, L i (pd i f x) := by
    ext v
    conv_lhs => rw [← sum_coord v]
    simp [Lapp, pd]
  have der (w : List (Fin n)) (x : E) : HasFDerivAt (g w) (∑ i, L i (g (i :: w) x)) x := by
    refine hasFDerivAt_of_tendstoUniformly (l := atTop) (f := fun j => W w (f j))
      (f' := fun j x => ∑ i, L i (W (i :: w) (f j) x))
      (g' := fun x => ∑ i, L i (g (i :: w) x)) ?_ (fun j y => ?_)
      (fun y => (h w).tendsto_at y) x
    · rw [Metric.tendstoUniformly_iff]
      intro ε hε
      let B := ∑ i, ‖L i‖
      have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => norm_nonneg (L i)
      have ev : ∀ᶠ j in atTop, ∀ i, ∀ y, dist (g (i :: w) y) (W (i :: w) (f j) y) < ε / (B + 1) :=
        eventually_all.2 fun i => Metric.tendstoUniformly_iff.1 (h (i :: w)) _ (by positivity)
      filter_upwards [ev] with j hj y
      rw [dist_eq_norm, ← Finset.sum_sub_distrib]
      calc ‖∑ i, (L i (g (i :: w) y) - L i (W (i :: w) (f j) y))‖
          ≤ ∑ i, ‖L i‖ * (ε / (B + 1)) := norm_sum_le_of_le _ fun i _ => by
            rw [← map_sub]
            exact ((L i).le_opNorm _).trans (mul_le_mul_of_nonneg_left
              (by rw [← dist_eq_norm]; exact (hj i y).le) (norm_nonneg _))
        _ = ε * (B / (B + 1)) := by rw [← Finset.sum_mul]; ring
        _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).2 (by linarith)) hε
        _ = ε := mul_one _
    · rw [show (∑ i, L i (W (i :: w) (f j) y)) = fderiv ℝ (W w (f j)) y from (full _ _).symm]
      exact ((W_smooth (hf j) w).differentiable (by simp) y).hasFDerivAt
  have words (w : List (Fin n)) : W w (g []) = g w := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      ext x
      rw [W_cons, ih, pd, (der w x).fderiv]
      simp [Lapp, coord_e]
  refine ⟨contDiff_infty.2 fun k => ?_, words⟩
  have all (k : ℕ) : ∀ w, ContDiff ℝ k (g w) := by
    induction k with
    | zero => exact fun w => contDiff_zero.2 (continuous_iff_continuousAt.2 fun x =>
        (der w x).continuousAt)
    | succ k ih =>
      intro w
      rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by push_cast; rfl,
        contDiff_succ_iff_fderiv]
      refine ⟨fun x => (der w x).differentiableAt, by simp, ?_⟩
      rw [show fderiv ℝ (g w) = fun x => ∑ i, L i (g (i :: w) x) from
        funext fun x => (der w x).fderiv]
      exact ContDiff.sum fun i _ => (L i).contDiff.comp (ih (i :: w))
  exact all k []

/-- The space `𝒟_K` of the test functions that are `0` outside of `K`. -/
@[ext] structure DK (U : Opens E) (K : Set E) where
  /-- the test function -/
  val : Test U
  /-- it is `0` outside of `K` -/
  off : ∀ x ∉ K, val x = 0

variable {U : Opens E} {K : Set E}

/-- The `N`-th term of the metric. -/
noncomputable def term (φ ψ : DK U K) (N : ℕ) : ℝ :=
  (1 / 2) ^ N * min 1 (cnorm N (φ.val - ψ.val : Test U))

lemma term_nonneg (φ ψ : DK U K) (N : ℕ) : 0 ≤ term φ ψ N :=
  mul_nonneg (by positivity) (le_min zero_le_one (cnorm_nonneg _ _))

lemma term_le (φ ψ : DK U K) (N : ℕ) : term φ ψ N ≤ (1 / 2) ^ N :=
  mul_le_of_le_one_right (by positivity) (min_le_left _ _)

lemma term_summable (φ ψ : DK U K) : Summable (term φ ψ) :=
  .of_nonneg_of_le (term_nonneg φ ψ) (term_le φ ψ) (summable_geometric_of_lt_one (by norm_num) (by norm_num))

/-- The metric `d(φ, ψ) = ∑_N 2^{-N} min(1, ‖φ - ψ‖_N)` on `𝒟_K`. -/
noncomputable instance : MetricSpace (DK U K) where
  dist φ ψ := ∑' N, (1 / 2) ^ N * min 1 (cnorm N (φ.val - ψ.val : Test U))
  dist_self φ := by
    have h (N : ℕ) : cnorm N (φ.val - φ.val : Test U) = 0 := by rw [sub_self]; exact cnorm_zero N
    simp only [h]; simp
  dist_comm φ ψ := by
    congr 1; ext N; rw [← cnorm_neg, neg_sub]
  dist_triangle φ ψ χ := by
    change ∑' N, term φ χ N ≤ ∑' N, term φ ψ N + ∑' N, term ψ χ N
    rw [← (term_summable φ ψ).tsum_add (term_summable ψ χ)]
    refine (term_summable φ χ).tsum_le_tsum (fun N => ?_) ((term_summable φ ψ).add (term_summable ψ χ))
    rw [term, term, term, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h := cnorm_add (φ.val - ψ.val) (ψ.val - χ.val) N
    rw [sub_add_sub_cancel] at h
    have h1 := cnorm_nonneg N (φ.val - ψ.val : Test U)
    have h2 := cnorm_nonneg N (ψ.val - χ.val : Test U)
    rcases le_total 1 (cnorm N (φ.val - ψ.val : Test U)) with a | a <;>
    rcases le_total 1 (cnorm N (ψ.val - χ.val : Test U)) with b | b <;>
    simp only [min_eq_left a, min_eq_right a, min_eq_left b, min_eq_right b] <;>
    [exact (min_le_left _ _).trans (by linarith); exact (min_le_left _ _).trans (by linarith);
     exact (min_le_left _ _).trans (by linarith); exact (min_le_right _ _).trans h]
  eq_of_dist_eq_zero {φ ψ} h := by
    change ∑' N, term φ ψ N = 0 at h
    have h0 : term φ ψ 0 ≤ 0 := h ▸ (term_summable φ ψ).le_tsum 0 fun N _ => term_nonneg φ ψ N
    have h1 : cnorm 0 (φ.val - ψ.val : Test U) ≤ 0 := by
      by_contra! H
      have : 0 < term φ ψ 0 := mul_pos (by positivity) (lt_min one_pos H)
      linarith
    ext x
    have := (apply_le (φ.val - ψ.val) 0 x).trans h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

lemma dist_eq (φ ψ : DK U K) : dist φ ψ = ∑' N, term φ ψ N := rfl

/-- A small distance makes `‖φ - ψ‖_N` small. -/
lemma cnorm_lt {φ ψ : DK U K} {N : ℕ} {η : ℝ} (hη : η ≤ 1) (h : dist φ ψ < (1 / 2) ^ N * η) :
    cnorm N (φ.val - ψ.val : Test U) < η := by
  have h0 : term φ ψ N ≤ dist φ ψ := (term_summable φ ψ).le_tsum N fun N _ => term_nonneg φ ψ N
  have h1 := lt_of_mul_lt_mul_left (h0.trans_lt h) (by positivity)
  exact (min_lt_iff.1 h1).resolve_left (not_lt.2 hη)

/-- `d(φ_j, φ) → 0` implies `‖φ_j - φ‖_N → 0` for each `N`. -/
lemma cnorm_tendsto {u : ℕ → DK U K} {φ : DK U K} (h : Tendsto u atTop (𝓝 φ)) (N : ℕ) :
    Tendsto (fun j => cnorm N ((u j).val - φ.val : Test U)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at h ⊢
  intro η hη
  obtain ⟨J, hJ⟩ := h ((1 / 2) ^ N * min η 1) (by positivity)
  refine ⟨J, fun j hj => ?_⟩
  rw [Real.dist_0_eq_abs, abs_of_nonneg (cnorm_nonneg _ _)]
  exact (cnorm_lt (min_le_right _ _) (hJ j hj)).trans_le (min_le_left _ _)

/-- Since `‖φ‖_0 ≤ ⋯ ≤ ‖φ‖_N` and the rest of the sum is small, `‖φ - ψ‖_N ≤ r` implies
`d(φ, ψ) ≤ 2r + 2^{-N}`. -/
lemma dist_le {φ ψ : DK U K} {N : ℕ} {r : ℝ} (h : cnorm N (φ.val - ψ.val : Test U) ≤ r) :
    dist φ ψ ≤ 2 * r + (1 / 2) ^ N := by
  have hr : 0 ≤ r := (cnorm_nonneg _ _).trans h
  have hs : Summable fun k : ℕ => (1 / 2 : ℝ) ^ k :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  rw [dist_eq, ← (term_summable φ ψ).sum_add_tsum_nat_add (N + 1)]
  refine add_le_add ?_ ?_
  · calc ∑ k ∈ Finset.range (N + 1), term φ ψ k
        ≤ ∑ k ∈ Finset.range (N + 1), (1 / 2) ^ k * r := Finset.sum_le_sum fun k hk =>
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
            ((cnorm_mono _ (by simpa [Nat.lt_succ_iff] using hk)).trans h)) (by positivity)
      _ = (∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ k) * r := (Finset.sum_mul ..).symm
      _ ≤ 2 * r := mul_le_mul_of_nonneg_right
          ((hs.sum_le_tsum _ fun _ _ => by positivity).trans tsum_geometric_two.le) hr
  · refine (((summable_nat_add_iff (N + 1)).2 (term_summable φ ψ)).tsum_le_tsum
      (fun k => term_le φ ψ _) ((summable_nat_add_iff (N + 1)).2 hs)).trans (le_of_eq ?_)
    simp only [pow_add _ _ (N + 1)]
    rw [tsum_mul_right, tsum_geometric_two, pow_succ]; ring

/-- `𝒟_K` is complete. In a Cauchy sequence all partial derivatives converge uniformly. -/
theorem complete [FiniteDimensional ℝ E] (hK : IsCompact K) (hU : K ⊆ (U : Set E)) :
    CompleteSpace (DK U K) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have small (N : ℕ) {η : ℝ} (hη : 0 < η) :
      ∃ J, ∀ i ≥ J, ∀ j ≥ J, cnorm N ((u i).val - (u j).val : Test U) < η := by
    obtain ⟨J, hJ⟩ := Metric.cauchySeq_iff.1 hu ((1 / 2) ^ N * min η 1) (by positivity)
    exact ⟨J, fun i hi j hj =>
      (cnorm_lt (min_le_right _ _) (hJ i hi j hj)).trans_le (min_le_left _ _)⟩
  have small' (w : List (Fin n)) {η : ℝ} (hη : 0 < η) :
      ∃ J, ∀ i ≥ J, ∀ j ≥ J, ∀ x, ‖W w (u i).val x - W w (u j).val x‖ < η := by
    obtain ⟨J, hJ⟩ := small w.length hη
    refine ⟨J, fun i hi j hj x => ?_⟩
    rw [← W_sub]
    exact (W_le _ le_rfl x).trans_lt (hJ i hi j hj)
  have lim (w : List (Fin n)) (x : E) : ∃ z, Tendsto (fun j => W w (u j).val x) atTop (𝓝 z) :=
    cauchySeq_tendsto_of_complete <| Metric.cauchySeq_iff.2 fun η hη => by
      obtain ⟨J, hJ⟩ := small' w hη
      exact ⟨J, fun i hi j hj => by rw [dist_eq_norm]; exact hJ i hi j hj x⟩
  choose g hg using lim
  have unif (w : List (Fin n)) : TendstoUniformly (fun j => W w (u j).val) (g w) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro η hη
    obtain ⟨J, hJ⟩ := small' w (half_pos hη)
    filter_upwards [eventually_ge_atTop J] with j hj x
    refine lt_of_le_of_lt ?_ (half_lt_self hη)
    refine le_of_tendsto ((hg w x).dist tendsto_const_nhds) ?_
    filter_upwards [eventually_ge_atTop J] with i hi
    rw [dist_eq_norm]; exact (hJ i hi j hj x).le
  obtain ⟨hs, hw⟩ := limit_smooth (fun j => (u j).val.smooth) unif
  have off : ∀ x ∉ K, g [] x = 0 := fun x hx =>
    tendsto_nhds_unique (hg [] x) (by simp [(u _).off x hx])
  refine ⟨⟨mkTest (g []) hs.contDiffOn K hK hU off, off⟩, Metric.tendsto_atTop.2 fun η hη => ?_⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hη) (by norm_num : (1 / 2 : ℝ) < 1)
  have ev : ∀ᶠ j in atTop, ∀ α : {α : Fin n → ℕ // order α ≤ N}, ∀ x,
      dist (g (word α.1) x) (W (word α.1) (u j).val x) < η / 4 :=
    eventually_all.2 fun α => Metric.tendstoUniformly_iff.1 (unif _) _ (by positivity)
  obtain ⟨J, hJ⟩ := eventually_atTop.1 ev
  refine ⟨J, fun j hj => (dist_le (N := N) (r := η / 4) (cnorm_le fun α hα x => ?_)).trans_lt
    (by linarith)⟩
  have h1 := hJ j hj ⟨α, hα⟩ x
  rw [dist_comm, dist_eq_norm] at h1
  rw [D, W_sub]
  rw [show W (word α) (mkTest (g []) hs.contDiffOn K hK hU off : Test U) = g (word α) from hw _]
  exact h1.le

end Arche.Lessons.Distributions.TestMetric
