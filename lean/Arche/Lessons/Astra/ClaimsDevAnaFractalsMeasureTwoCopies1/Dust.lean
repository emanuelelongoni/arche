import Mathlib
import Arche.Lessons.Fractals.Connected

open Set MeasureTheory MeasureTheory.Measure
open Arche.Lessons.Fractals.Connected

namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsMeasureTwoCopies1.Dust

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A connected shadow inside C is constant: the Cantor set embeds into binary sequences. -/
private lemma shadow {X : Type*} [TopologicalSpace X] {E : Set X} (he : IsPreconnected E)
    (f : X → ℝ) (hf : Continuous f) (hs : ∀ x ∈ E, f x ∈ cantorSet)
    {x y : X} (hx : x ∈ E) (hy : y ∈ E) : f x = f y := by
  have hC : IsTotallyDisconnected cantorSet := by
    rw [← totallyDisconnectedSpace_subtype_iff, totallyDisconnectedSpace_iff]
    exact cantorSetHomeomorphNatToBool.isEmbedding.isTotallyDisconnected
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  exact hC (f '' E) (image_subset_iff.mpr hs) (he.image f hf.continuousOn)
    (mem_image_of_mem f hx) (mem_image_of_mem f hy)

theorem certificate :
    (∀ E : Set Plane, IsConnected E → ∀ x ∈ E, ∀ y ∈ E, ENNReal.ofReal ‖x-y‖ ≤ μH[1] E) ∧
    (∀ E : Set Plane, dimH E < 1 → ∀ S ⊆ E, IsConnected S → S.Subsingleton) ∧
    (∀ E : Set Plane, (∀ x ∈ E, ∀ i, x i ∈ cantorSet) → IsPreconnected E → E.Subsingleton) ∧
    IsTotallyDisconnected (cantorSet ×ˢ cantorSet) := by
  refine ⟨?_, fun _ h _ hs hc => smallDimension h hs hc, ?_, ?_⟩
  · intro E h x hx y hy
    rw [← dist_eq_norm, ← edist_dist]
    exact distanceBound h hx hy
  · intro E hs h x hx y hy
    ext i
    exact shadow h (fun z => z i) (by fun_prop) (fun z hz => hs z hz i) hx hy
  · intro E hs h x hx y hy
    exact Prod.ext (shadow h Prod.fst continuous_fst (fun _ hz => (hs hz).1) hx hy)
      (shadow h Prod.snd continuous_snd (fun _ hz => (hs hz).2) hx hy)

end Arche.Lessons.Astra.ClaimsDevAnaFractalsMeasureTwoCopies1.Dust
