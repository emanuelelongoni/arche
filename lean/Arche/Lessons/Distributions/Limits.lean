import Arche.Lessons.Distributions.TestMetric
import Arche.Lessons.FourierSeries.Baire
open Set Filter TopologicalSpace Metric
open scoped Topology ContDiff
open Arche.Lessons.Distributions.Partial Arche.Lessons.Distributions.TestFunctions
open Arche.Lessons.Distributions.Shared
open Arche.Lessons.Distributions.TestMetric
namespace Arche.Lessons.Distributions.Limits

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord n E]
  {U : Opens E} {K : Set E}

/-- Step 1. Every distribution is continuous on the metric space `𝒟_K`. -/
theorem continuous_on (T : Distr U) (hK : IsCompact K) (hU : K ⊆ (U : Set E)) :
    Continuous fun φ : DK U K => T φ.val := by
  obtain ⟨N, C, -, h⟩ := T.estimate hK hU
  refine continuous_iff_seqContinuous.2 fun u φ hu => ?_
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm (fun j => ?_) (by simpa using (cnorm_tendsto hu N).const_mul C)
  change ‖T (u j).val - T φ.val‖ ≤ _
  rw [← map_sub]
  exact h _ fun x hx => by simp [(u j).off x hx, φ.off x hx]

/-- Step 2. If the values `T_j(φ)` converge for each test function, there is one estimate on `𝒟_K` for
all `T_j`. -/
theorem common_bound [FiniteDimensional ℝ E] (T : ℕ → Distr U) (S : Test U → ℂ)
    (hS : ∀ φ, Tendsto (fun j => T j φ) atTop (𝓝 (S φ))) (hK : IsCompact K)
    (hU : K ⊆ (U : Set E)) : ∃ N C, ∀ j, Estimate (T j).1 K N C := by
  have := complete hK hU
  have : Nonempty (DK U K) := ⟨⟨0, fun _ _ => rfl⟩⟩
  -- The closed sets `A_m`.
  let A (m : ℕ) : Set (DK U K) := {φ | ∀ j, ‖T j φ.val‖ ≤ m}
  have closed (m : ℕ) : IsClosed (A m) := by
    simp only [A, ofPred_forall]
    exact isClosed_iInter fun j =>
      isClosed_le (continuous_on (T j) hK hU).norm continuous_const
  have cover : ⋃ m, A m = univ := by
    refine eq_univ_of_forall fun φ => mem_iUnion.2 ?_
    obtain ⟨B, hB⟩ := (hS φ.val).norm.bddAbove_range
    obtain ⟨m, hm⟩ := exists_nat_ge B
    exact ⟨m, fun j => (hB ⟨j, rfl⟩).trans hm⟩
  -- Baire's theorem.
  obtain ⟨m, ψ, s, hs, ball_sub⟩ := FourierSeries.Baire.cover A closed cover
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hs) (by norm_num : (1 / 2 : ℝ) < 1)
  let r := s / 4
  have hr : 0 < r := by positivity
  -- The ball contains all `ψ + φ` with `‖φ‖_N ≤ r`.
  have inside (φ : Test U) (hφ : ∀ x ∉ K, φ x = 0) (h : cnorm N φ ≤ r) (j : ℕ) :
      ‖T j φ‖ ≤ 2 * m := by
    let χ : DK U K := ⟨ψ.val + φ, fun x hx => by simp [ψ.off x hx, hφ x hx]⟩
    have h1 : χ ∈ A m := ball_sub (mem_ball.2 ((dist_le (N := N) (r := r)
      (by simpa [χ] using h)).trans_lt (by simp only [r]; linarith)))
    have h2 : ψ ∈ A m := ball_sub (mem_ball_self hs)
    have e : T j φ = T j χ.val - T j ψ.val := by
      rw [← map_sub]; simp [χ]
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith [h1 j, h2 j])
  refine ⟨N, 2 * m / r, fun j φ hφ => ?_⟩
  rcases (cnorm_nonneg N φ).eq_or_lt with h0 | h0
  · have : φ = 0 := by
      ext x
      exact norm_le_zero_iff.1 ((apply_le φ N x).trans h0.ge)
    subst this
    change ‖T j 0‖ ≤ _
    rw [show T j 0 = 0 from map_zero _, ← h0]; simp
  · -- Scale `φ` to the norm `r`.
    have hc : (0 : ℝ) < r / cnorm N φ := by positivity
    have := inside (((r / cnorm N φ : ℝ) : ℂ) • φ) (fun x hx => by simp [hφ x hx]) (by
      rw [cnorm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le, div_mul_cancel₀ _ h0.ne']) j
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le, div_mul_eq_mul_div,
      div_le_iff₀ h0] at this
    change ‖T j φ‖ ≤ _
    rw [div_mul_eq_mul_div, le_div_iff₀ hr]
    linarith

/-- `ana.distributions.limits.proof`. If `T_j(φ)` converges for each test function `φ ∈ 𝒟(U)`, the
limit is a distribution, and on each `𝒟_K` there is one estimate for all `T_j`. -/
theorem limits [FiniteDimensional ℝ E] (U : Opens E) (T : ℕ → Distr U) (S : Test U → ℂ)
    (hS : ∀ φ, Tendsto (fun j => T j φ) atTop (𝓝 (S φ))) :
    (∃ S' : Distr U, ∀ φ, S' φ = S φ) ∧
    ∀ K, IsCompact K → K ⊆ (U : Set E) → ∃ N C, ∀ j, ∀ φ : Test U, (∀ x ∉ K, φ x = 0) →
      ‖T j φ‖ ≤ C * cnorm N φ := by
  have bound K (hK : IsCompact K) (hU : K ⊆ (U : Set E)) := common_bound T S hS hK hU
  refine ⟨⟨⟨{ toFun := S, map_add' := fun φ ψ => ?_, map_smul' := fun c φ => ?_ },
    fun K hK hU => ?_⟩, fun _ => rfl⟩, bound⟩
  · refine tendsto_nhds_unique (hS (φ + ψ)) ?_
    simpa only [map_add] using (hS φ).add (hS ψ)
  · refine tendsto_nhds_unique (hS (c • φ)) ?_
    exact ((hS φ).const_smul c).congr fun j => (map_smul (T j).1 c φ).symm
  · obtain ⟨N, C, h⟩ := bound K hK hU
    exact ⟨N, C, fun φ hφ => le_of_tendsto (hS φ).norm (.of_forall fun j => h j φ hφ)⟩

end Arche.Lessons.Distributions.Limits
