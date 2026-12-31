import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Patch
import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Motion
import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Embedded
import TauCeti.Geometry.Manifold.SmoothIsotopy.Extension
import TauCeti.Geometry.Manifold.Immersion.Differential

namespace Arche.Lessons.Astra.TopSurgeryFourDimensions1.MoveCurves
noncomputable section

open Set Metric Filter Function Module Manifold TauCeti
open scoped Manifold ContDiff Topology
open Arche.Lessons.Astra.TopSurgeryFourDimensions1 Arche.Lessons.Astra.TopSurgeryFourDimensions1.Shared


variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]

variable [T2Space Y] [CompactSpace Y]

/-- Step 4. Extend the track velocity and follow its flow. The final
map carries the curves with their given parametrizations. -/
theorem follow {f₀ f₁ : Circle → Y} (c₀ : ContMDiff (𝓡 1) I ∞ f₀)
    (c₁ : ContMDiff (𝓡 1) I ∞ f₁) {B : Circle × ℝ → Y}
    (c : ContMDiff ((𝓡 1).prod 𝓘(ℝ,ℝ)) I ∞ B)
    (e : ∀ z, B (z,0) = f₀ z) (f : ∀ z, B (z,1) = f₁ z)
    (inj : ∀ t, Injective (fun z => B (z,t)) ∧ ∀ z, mfderiv (𝓡 1) I (fun s => B (s,t)) z ≠ 0) :
    ∃ H : Diffeomorph I I Y Y ∞, ∀ z, H (f₀ z) = f₁ z := by
  let c₀' : C^∞⟮𝓡 1, Circle; I, Y⟯ := ⟨f₀,c₀⟩
  let c₁' : C^∞⟮𝓡 1, Circle; I, Y⟯ := ⟨f₁,c₁⟩
  have sm (t : ℝ) : IsSmoothEmbedding (𝓡 1) I ∞ (fun z => B (z,t)) := by
    have cs : ContMDiff (𝓡 1) I ∞ (fun z => B (z,t)) :=
      c.comp (contMDiff_id.prodMk contMDiff_const)
    exact ⟨cs.isImmersion_of_injective_mfderiv (by simp) (fun z => Regular.regular ((inj t).2 z)),
      (cs.continuous.isClosedEmbedding (inj t).1).isEmbedding⟩
  let A : SmoothIsotopy c₀' c₁' :=
    { toContMDiffMap := ⟨fun z => B (z.2,z.1),
        c.comp (contMDiff_snd.prodMk
          ((contMDiff_subtypeVal_Icc (x := 0) (y := 1)).comp contMDiff_fst))⟩
      map_zero_left := e
      map_one_left := f
      isSmoothEmbedding := fun t => sm t }
  obtain ⟨Φ,_,_,_,last⟩ := A.exists_diffeotopy_final_apply_eq (m := ⊤)
    isCompact_univ le_top le_top
  exact ⟨Φ.final,fun z => last z (mem_univ _)⟩

/-- Two homotopic smooth simple regular closed curves in a closed
manifold of dimension at least four differ by an ambient diffeomorphism. -/
theorem certificate [ConnectedSpace Y] (hd : 4 ≤ finrank ℝ E) (f₀ f₁ : C(Circle,Y))
    (c₀ : ContMDiff (𝓡 1) I ∞ f₀) (c₁ : ContMDiff (𝓡 1) I ∞ f₁)
    (i₀ : Injective f₀) (i₁ : Injective f₁)
    (r₀ : ∀ z, mfderiv (𝓡 1) I f₀ z ≠ 0) (r₁ : ∀ z, mfderiv (𝓡 1) I f₁ z ≠ 0)
    (h : f₀.Homotopic f₁) :
    ∃ H : Diffeomorph I I Y Y ∞, ∀ z, H (f₀ z) = f₁ z := by
  obtain ⟨F,cf,l,r⟩ := Patch.smooth_homotopy h c₀ c₁
  obtain ⟨k,_,Φ,ρ,pos,cΦ,z,sur⟩ := Motion.motion (Y := Y) I hd
  have ends (t : ℝ) (gt : gate t = 0) :
      Injective (fun z => F (z,t)) ∧ ∀ z, mfderiv (𝓡 1) I (fun s => F (s,t)) z ≠ 0 := by
    by_cases q : t ≤ 1/3
    · rw [show (fun z => F (z,t)) = f₀ from funext (l t q)]
      exact ⟨i₀,r₀⟩
    have b : 2/3 ≤ t := by
      by_contra! h'
      exact (gate_pos (t := t) ⟨by linarith,by linarith⟩).ne' gt
    rw [show (fun z => F (z,t)) = f₁ from funext (r t b)]
    exact ⟨i₁,r₁⟩
  obtain ⟨B,cb,e,inj⟩ := Embedded.remove cΦ z pos sur hd cf ends
  exact follow c₀ c₁ cb
    (fun s => (e 0 (gate_left (by norm_num)) s).trans (l 0 (by norm_num) s))
    (fun s => (e 1 (gate_right (by norm_num)) s).trans (r 1 (by norm_num) s)) inj

end
end Arche.Lessons.Astra.TopSurgeryFourDimensions1.MoveCurves
