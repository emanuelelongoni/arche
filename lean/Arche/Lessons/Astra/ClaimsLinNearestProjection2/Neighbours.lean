import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsLinNearestProjection2.Neighbours

open scoped InnerProductSpace
open Submodule

private theorem line {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] (v w : V) :
    let p := (inner 𝕜 w v / inner 𝕜 w w) • w
    (∀ c : 𝕜, ‖v - p‖ ≤ ‖v - c • w‖) ∧ ‖p‖ ≤ ‖v‖ := by
  dsimp only
  rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, ← starProjection_singleton]
  refine ⟨?_, norm_starProjection_apply_le _ _⟩
  intro c
  rw [starProjection_minimal]
  exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩
    (⟨c • w, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)⟩ : 𝕜 ∙ w)

theorem certificate :
    (∀ {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
      (P : V →ₗ[𝕜] V) [FiniteDimensional 𝕜 (LinearMap.range P)],
      ((∀ v, P (P v) = P v) ∧ (∀ v w, inner 𝕜 w (P v) = inner 𝕜 (P w) v)) ↔
      P = (LinearMap.range P).starProjection.toLinearMap) ∧
    (∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      (K : Set V), K.Nonempty → IsClosed K → Convex ℝ K → ∀ v : V,
      ∃! p : V, p ∈ K ∧ ‖v - p‖ = ⨅ w : K, ‖v - w‖) ∧
    (∀ {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
      (v w : V), w ≠ 0 →
      let p := (inner 𝕜 w v / inner 𝕜 w w) • w
      (∀ c : 𝕜, ‖v - p‖ ≤ ‖v - c • w‖) ∧ ‖p‖ ≤ ‖v‖) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ x : EuclideanSpace ℝ (Fin n),
      let constant := fun c : ℝ => WithLp.toLp 2 (fun _ : Fin n => c)
      ∀ c : ℝ, ‖x - constant ((∑ i, x i) / n)‖ ≤ ‖x - constant c‖) ∧
    (let P := fun q : ℝ × ℝ => (q.1, q.1)
     let d₂ := fun q : ℝ × ℝ => (0 - q.1)^2 + (2 - q.2)^2
     (∀ q, P (P q) = P q) ∧ P (0, 2) = (0, 0) ∧ d₂ (1, 1) < d₂ (P (0, 2))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro 𝕜 V _ _ _ P _
    constructor
    · rintro ⟨hi, hs⟩
      have hp : P.IsSymmetricProjection := ⟨LinearMap.ext hi, fun v w => (hs w v).symm⟩
      exact (LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range.mp hp).choose_spec
    · intro he
      have hp : P.IsSymmetricProjection :=
        LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range.mpr ⟨inferInstance, he⟩
      exact ⟨fun v => DFunLike.congr_fun hp.isIdempotentElem v, fun v w => (hp.isSymmetric w v).symm⟩
  · intro V _ _ _ K ne hc h v
    obtain ⟨p, hp, ep⟩ := exists_norm_eq_iInf_of_complete_convex ne hc.isComplete h v
    refine ⟨p, ⟨hp, ep⟩, ?_⟩
    rintro q ⟨hq, eq⟩
    have a := (norm_eq_iInf_iff_real_inner_le_zero h hp).mp ep q hq
    have b := (norm_eq_iInf_iff_real_inner_le_zero h hq).mp eq p hp
    rw [← neg_sub q p, inner_neg_right] at b
    have hle : inner ℝ (q - p) (q - p) ≤ 0 := by
      conv_lhs => lhs; rw [show q - p = (v - p) - (v - q) by abel]
      rw [inner_sub_left]
      linarith
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (le_antisymm hle real_inner_self_nonneg))
  · intro 𝕜 V _ _ _ v w _
    exact line (𝕜 := 𝕜) v w
  · intro n _ x constant c
    have h := (line (𝕜 := ℝ) x (constant 1)).1 c
    have he (r : ℝ) : r • constant 1 = constant r := by
      ext i
      simp [constant]
    rw [he, he] at h
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h
    simpa [constant] using h
  · exact ⟨fun _ => rfl, rfl, by norm_num⟩

end Arche.Lessons.Astra.ClaimsLinNearestProjection2.Neighbours
