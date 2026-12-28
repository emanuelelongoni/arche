import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust4.Models
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust4.Hessian
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust4.Charts
noncomputable section
open Descent Models Critical Set
open scoped ContDiff Manifold
open Arche.Lessons.VectorFields

def Landscape {X : Type} [TopologicalSpace X] (q : P → X) : Prop :=
  ∃ (_ : ChartedSpace P X), IsManifold 𝓘(ℝ,P) ∞ X ∧
    (∀ x, ((chartAt P x).symm : P → X) = q ∧ chartAt P x x ∈ tile) ∧
    ∃ F : X → ℝ, ContMDiff 𝓘(ℝ,P) 𝓘(ℝ,ℝ) ∞ F ∧
      (∀ x, F ∘ (chartAt P x).symm = height) ∧
      {x | fderiv ℝ (F ∘ (chartAt P x).symm) (chartAt P x x) = 0} =
        {q (0,0),q (0,1/2),q (1/2,0),q (1/2,1/2)}

lemma make {X : Type} [TopologicalSpace X] (q : P → X) (h : exhibits q)
    (loc : IsLocalHomeomorph q) (tr : ContMDiffTransitions 𝓘(ℝ,P) ∞ q) :
    Landscape q := by
  obtain ⟨⟨F,hF,d⟩,bij,eq,_⟩ := h
  choose g mem right using fun x => bij.surjOn (mem_univ x)
  have r : Function.RightInverse g q := right
  let : ChartedSpace P X := loc.chartedSpaceOfRightInverse r
  have inv (x : X) : ((chartAt P x).symm : P → X) = q := by
    change ⇑(loc.localInverseAt (g x)).symm = q
    simp
  have base (x : X) : chartAt P x x = g x := by
    change loc.localInverseAt (g x) x = g x
    nth_rw 2 [← r x]
    simp
  refine ⟨inferInstance,loc.isManifold_of_rightInverse r tr,
    fun x => ⟨inv x,by rw [base]; exact mem x⟩, F,?_,fun x => by rw [inv,hF],?_⟩
  · intro x
    rw [contMDiffAt_iff_source]
    change ContMDiffWithinAt _ _ _ (F ∘ (chartAt P x).symm) _ _
    rw [inv]
    exact d.contDiffAt.contMDiffAt.contMDiffWithinAt
  · rw [← eq]
    ext x
    simp only [mem_ofPred_eq,inv,hF,base]
    constructor
    · intro hx
      exact ⟨g x,⟨mem x,hx⟩,right x⟩
    · rintro ⟨y,⟨hy,he⟩,rfl⟩
      rw [bij.injOn (mem _) hy (right _)]
      exact he


lemma coverT : IsLocalHomeomorph torus := by
  intro p
  obtain ⟨e,h,eq⟩ := AddCircle.isLocalHomeomorph_coe (1:ℝ) p.1
  obtain ⟨d,k,ed⟩ := AddCircle.isLocalHomeomorph_coe (1:ℝ) p.2
  exact ⟨e.prod d,⟨h,k⟩,funext fun x => Prod.ext (congrFun eq x.1) (congrFun ed x.2)⟩

theorem transitions : ContMDiffTransitions 𝓘(ℝ,P) ∞ torus ∧
    ContMDiffTransitions 𝓘(ℝ,P) ∞ FalseField.q := by
  constructor
  · intro x y e
    obtain ⟨a,b⟩ := Prod.mk.inj (show ((y.1:T),(y.2:T)) = ((x.1:T),(x.2:T)) from e.symm)
    obtain ⟨k,hk⟩ := (modOne _ _).mp a
    obtain ⟨l,hl⟩ := (modOne _ _).mp b
    refine ⟨fun z => (z.1 + k,z.2 + l),Prod.ext hk hl,?_,Filter.Eventually.of_forall ?_⟩
    · apply ContDiffAt.contMDiffAt
      fun_prop
    · intro z
      exact Prod.ext ((modOne _ _).mpr ⟨k,rfl⟩) ((modOne _ _).mpr ⟨l,rfl⟩)
  · intro x y e
    obtain ⟨k,l,he⟩ := (FalseField.q_eq y x).mp e.symm
    refine ⟨FalseField.motion k l,he,?_,Filter.Eventually.of_forall fun p =>
      (FalseField.q_eq _ _).mpr ⟨k,l,rfl⟩⟩
    apply ContDiffAt.contMDiffAt
    change ContDiffAt ℝ ∞ (fun p : P => (p.1+k, (FalseField.sg k:ℝ) * p.2 + l)) x
    fun_prop

theorem examples : Landscape torus ∧ Landscape FalseField.q :=
  ⟨make _ both.1 coverT transitions.1,
    make _ both.2 FalseField.chart.isCoveringMap.isLocalHomeomorph transitions.2⟩
end
end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust4.Charts
