import Mathlib
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Fields

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Gradient
noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace
open Arche.Lessons.Manifolds.ChartFields Arche.Lessons.Manifolds.Flow
open Fields

abbrev V2 := EuclideanSpace ℝ (Fin 2)

variable {H M : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V2 H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [IsManifold I 1 M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] {f : M → ℝ}

/-- The differential applied to a field. -/
def along (f : M → ℝ) (Y : Field I M) (p : M) : ℝ := mfderiv I 𝓘(ℝ) f p (Y p)

lemma chart_eval (hf : ContMDiff I 𝓘(ℝ) ∞ f) (c : Chart I M V2)
    {x : V2} (hx : x ∈ c.target) (v : V2) :
    fderiv ℝ (f ∘ c.symm) x (d c (c.symm x) v) = (mfderiv I 𝓘(ℝ) f (c.symm x) v : ℝ) := by
  have h := mfderiv_comp_apply x ((hf (c.symm x)).mdifferentiableAt (by simp))
    (c.symm.mdifferentiableAt (by simp) hx) (d c (c.symm x) v)
  rw [mfderiv_eq_fderiv] at h
  have back : e c x (d c (c.symm x) v) = v := by
    have hh : e c (c (c.symm x)) (d c (c.symm x) v) = v := e_d c (c.map_target hx) v
    rwa [right_inv c hx] at hh
  exact h.trans (congrArg (mfderiv I 𝓘(ℝ) f (c.symm x)) back)

lemma in_chart (hf : ContMDiff I 𝓘(ℝ) ∞ f) (c : Chart I M V2)
    {x : V2} (hx : x ∈ c.target) (Y : Field I M) :
    ⟪gradient (f ∘ c.symm) x, loc c Y x⟫ = along f Y (c.symm x) := by
  rw [inner_gradient_left]
  exact chart_eval hf c hx _

lemma critical_iff (hf : ContMDiff I 𝓘(ℝ) ∞ f) (c : Chart I M V2)
    {x : V2} (hx : x ∈ c.target) :
    fderiv ℝ (f ∘ c.symm) x = 0 ↔ mfderiv I 𝓘(ℝ) f (c.symm x) = 0 := by
  constructor
  · intro h
    apply ContinuousLinearMap.ext
    intro v
    have hh := chart_eval hf c hx v
    rw [h] at hh
    exact hh.symm
  · intro h
    apply ContinuousLinearMap.ext
    intro v
    have hh := chart_eval hf c hx (e c x v)
    rw [d_e c hx,h] at hh
    exact hh

lemma smooth_along (hf : ContMDiff I 𝓘(ℝ) ∞ f) {Y : Field I M} (hY : Smooth I Y) :
    ContMDiff I 𝓘(ℝ) ∞ (along f Y) := by
  intro p
  let c := chart I p
  have hp : p ∈ c.source := mem_chart p
  have hx : c p ∈ c.target := c.map_source hp
  have h : ContDiffAt ℝ ∞ (f ∘ c.symm) (c p) := by
    rw [← contMDiffAt_iff_contDiffAt]
    exact (hf _).comp _ (c.symm.contMDiffOn.contMDiffAt (c.open_target.mem_nhds hx))
  have g : ContDiffAt ℝ ∞ (fun x => fderiv ℝ (f ∘ c.symm) x (loc c Y x)) (c p) :=
    (h.fderiv_right (by simp)).clm_apply (loc_smooth c hx (hY _))
  apply (g.contMDiffAt.comp p (c.contMDiffOn.contMDiffAt
    (c.open_source.mem_nhds hp))).congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hp] with q hq
  have eq := in_chart hf c (c.map_source hq) Y
  rw [inner_gradient_left,left_inv c hq] at eq
  exact eq.symm

/-- A spanning family defines a positive definite cometric. Applying it
to df gives a smooth field, and pairing with df gives the sum of squares. -/
theorem exists_field (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    ∃ X : Field I M, Smooth I X ∧
      (∀ p, X p = 0 ↔ mfderiv I 𝓘(ℝ) f p = 0) ∧
      (∀ p, mfderiv I 𝓘(ℝ) f p ≠ 0 → 0 < along f X p) ∧
      ∀ (c : Chart I M V2) (x : V2), x ∈ c.target → mfderiv I 𝓘(ℝ) f (c.symm x) ≠ 0 →
        0 < ⟪gradient (f ∘ c.symm) x, loc c X x⟫ := by
  obtain ⟨n,Y,hY,span⟩ := spanning (M := M) I
  let X : Field I M := fun p => ∑ i, along f (Y i) p • Y i p
  have smooth : Smooth I X := by
    exact ContMDiff.sum_section (t := fun i => along f (Y i) • Y i) (s := Finset.univ)
      (fun i _ => (smooth_along hf (hY i)).smul_section (hY i))
  have pos (p : M) (hp : mfderiv I 𝓘(ℝ) f p ≠ 0) : 0 < along f X p := by
    let A : V2 →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) f p
    have some : ∃ i, A (Y i p) ≠ 0 := by
      by_contra! h
      apply hp
      exact ContinuousLinearMap.ext fun v => span p A.ker h v
    obtain ⟨j,hj⟩ := some
    let Z : Fin n → V2 := fun i => Y i p
    change 0 < A (∑ i, A (Z i) • Z i)
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, ← sq]
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j,Finset.mem_univ _,sq_pos_of_ne_zero hj⟩
  refine ⟨X,smooth,fun p => ⟨fun h => ?_,fun h => ?_⟩,pos,fun c x hx hp => ?_⟩
  · by_contra hp
    have hpos := pos p hp
    unfold along at hpos
    rw [h,map_zero] at hpos
    exact lt_irrefl _ hpos
  · unfold X
    exact Finset.sum_eq_zero fun i _ => by
      have z : along f (Y i) p = 0 := by unfold along; rw [h]; rfl
      rw [z,zero_smul]
  · rw [in_chart hf c hx]
    exact pos _ hp

end
end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Gradient
