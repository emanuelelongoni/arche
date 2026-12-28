import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust4.Shared
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust4.Coordinates

namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust4.Examples
noncomputable section

open Set Filter IsManifold
open scoped Manifold ContDiff Topology
open Arche.Lessons.Manifolds.ChartFields
open Arche.Lessons.ManifoldForms.Descend Arche.Lessons.ManifoldForms.Index
open Arche.Lessons.VectorFields
open Descent Models Coordinates Shared

variable {X : Type} [TopologicalSpace X]

/-- A smooth closed surface with the indicated quotient coordinates.
The counts use exactly the same Morse indices as in the general problem. -/
def Example (q : P → X) : Prop :=
  CompactSpace X ∧ ConnectedSpace X ∧ T2Space X ∧ SecondCountableTopology X ∧
  ∃ (_ : ChartedSpace E X), IsManifold (𝓡 2) ∞ X ∧
    (∀ x, ((chartAt E x).symm : E → X) = q ∘ xy) ∧
    ∃ (F : X → ℝ) (k : X → ℕ), F ∘ q = Critical.height ∧ ContMDiff (𝓡 2) 𝓘(ℝ) ∞ F ∧
      Indices F k ∧ {p | Crit (𝓡 2) F p} =
        {q (0,0),q (0,1/2),q (1/2,0),q (1/2,1/2)} ∧
      points F k 0 = {q (1/2,1/2)} ∧ points F k 1 = {q (0,1/2),q (1/2,0)} ∧
      points F k 2 = {q (0,0)} ∧ Counts F k 1 2 1

lemma localCrit [T2Space X] [SecondCountableTopology X] [ChartedSpace E X] [IsManifold (𝓡 2) ∞ X]
    {F : X → ℝ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ F) (x : X) (φ : Chart (𝓡 2) X E)
    (hx : x ∈ φ.source) :
    Crit (𝓡 2) F x ↔ fderiv ℝ (F ∘ φ.symm) (φ x) = 0 := by
  let _ : IsManifold (𝓡 2) 1 X := IsManifold.of_le (n := ∞) (by simp)
  have he (v : E) := df_e hf φ (mem_target φ hx) v
  constructor
  · intro h
    apply ContinuousLinearMap.ext
    intro v
    rw [← he v,left_inv φ hx,show df (𝓡 2) F x = 0 from h]
    rfl
  · intro h
    apply ContinuousLinearMap.ext
    intro v
    have d := he (d φ x v)
    rw [left_inv φ hx,e_d φ hx,h] at d
    exact d

lemma count_eq [ChartedSpace E X] {q : P → X} {F : X → ℝ} {k : X → ℕ}
    (inj : InjOn q tile)
    (pit : points F k 0 = {q (1/2,1/2)}) (passes : points F k 1 = {q (0,1/2),q (1/2,0)})
    (peak : points F k 2 = {q (0,0)}) : Counts F k 1 2 1 := by
  have ne : q (0,1/2) ≠ q (1/2,0) := fun he => by
    have h := inj (by norm_num [tile]) (by norm_num [tile]) he
    norm_num at h
  simp [Counts,number,pit,passes,peak,Nat.card_coe_set_eq]
  simpa only [one_div] using ne

theorem make [CompactSpace X] [ConnectedSpace X] [T2Space X] [SecondCountableTopology X]
    (q : P → X) (h : exhibits q) (loc : IsLocalHomeomorph q)
    (transitions : ContMDiffTransitions 𝓘(ℝ,P) ∞ q) : Example q := by
  obtain ⟨⟨F,hF,_⟩,bij,eq,_⟩ := h
  choose g mem right using fun x => bij.surjOn (mem_univ x)
  let r := xy.symm ∘ g
  let Q := q ∘ xy
  have hr (x : X) : xy (r x) = g x := xy.apply_symm_apply _
  have inv : Function.RightInverse r Q := fun x => by
    change q (xy (r x)) = x
    rw [hr,right]
  have cover : IsLocalHomeomorph Q := loc.comp xy.toHomeomorph.isLocalHomeomorph
  let _ : ChartedSpace E X := cover.chartedSpaceOfRightInverse inv
  let _ : IsManifold (𝓡 2) ∞ X := cover.isManifold_of_rightInverse inv (tr transitions)
  have back (x : X) : ((chartAt E x).symm : E → X) = Q := by
    change ⇑(cover.localInverseAt (r x)).symm = Q
    simp
  have base (x : X) : chartAt E x x = r x := by
    change cover.localInverseAt (r x) x = r x
    nth_rw 2 [← inv x]
    simp
  have localF (x : X) : F ∘ (chartAt E x).symm = hill := by
    rw [back]
    change (F ∘ q) ∘ xy = _
    rw [hF]
    rfl
  have smooth : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ F := by
    intro x
    rw [contMDiffAt_iff_source]
    change ContMDiffWithinAt _ _ _ (F ∘ (chartAt E x).symm) _ _
    rw [localF]
    exact sm.contDiffAt.contMDiffAt.contMDiffWithinAt
  have char (x : X) : Crit (𝓡 2) F x ↔ fderiv ℝ hill (r x) = 0 := by
    rw [localCrit smooth x (chart (𝓡 2) x) (mem_chart x)]
    change fderiv ℝ (F ∘ (chartAt E x).symm) (chartAt E x x) = 0 ↔ _
    rw [localF,base]
  let k := index ∘ r
  have ok : Indices F k := by
    intro x hc
    let φ := chart (𝓡 2) x
    have matEq : hess F φ x = mat (r x) := by
      change Matrix.of (fun i j => fderiv ℝ (fderiv ℝ (F ∘ (chartAt E x).symm))
        (chartAt E x x) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) = _
      rw [localF,base]
      rfl
    refine ⟨hc,φ,mem_chart x,?_,?_⟩
    · rw [matEq]
      exact (indices (r x) (by rw [hr]; exact mem _) ((char _).mp hc)).1
    rw [matEq]
    rfl
  have critEq (x : X) : Crit (𝓡 2) F x ↔ fderiv ℝ Critical.height (g x) = 0 := by
    rw [char,crit,hr]
  have all : {p | Crit (𝓡 2) F p} = {q (0,0),q (0,1/2),q (1/2,0),q (1/2,1/2)} := by
    rw [← eq]
    ext x
    change Crit _ _ x ↔ _
    rw [critEq]
    constructor
    · exact fun hz => ⟨g x,⟨mem x,hz⟩,right x⟩
    rintro ⟨p,⟨hp,he⟩,rfl⟩
    rw [bij.injOn (mem _) hp (right _)]
    exact he
  have cls (x : X) (hc : Crit (𝓡 2) F x) :
      (k x = 0 ↔ x = q (1/2,1/2)) ∧ (k x = 1 ↔ x = q (0,1/2) ∨ x = q (1/2,0)) ∧
      (k x = 2 ↔ x = q (0,0)) := by
    have seen (p : P) (hp : p ∈ tile) : xy (r x) = p ↔ x = q p := by
      rw [hr]
      exact ⟨fun h => (right x).symm.trans (congrArg q h),
        fun h => bij.injOn (mem x) hp ((right x).trans h)⟩
    have z := (indices (r x) (by rw [hr]; exact mem _) ((char _).mp hc)).2
    rw [seen _ (by norm_num [tile]),seen _ (by norm_num [tile]),
      seen _ (by norm_num [tile]),seen _ (by norm_num [tile])] at z
    exact z
  have piece (n : ℕ) (s : Set X) (sub : s ⊆ {p | Crit (𝓡 2) F p})
      (hs : ∀ x, Crit (𝓡 2) F x → (k x = n ↔ x ∈ s)) : points F k n = s := by
    ext x
    exact ⟨fun h => (hs _ h.1).mp h.2,fun hx => ⟨sub hx,(hs _ (sub hx)).mpr hx⟩⟩
  have pit : points F k 0 = {q (1/2,1/2)} :=
    piece _ _ (by rw [all]; simp) (fun x hx => (cls x hx).1)
  have passes : points F k 1 = {q (0,1/2),q (1/2,0)} :=
    piece _ _ (by rw [all]; intro x hx; simp only [mem_insert_iff,mem_singleton_iff] at *; tauto)
      (fun x hx => (cls x hx).2.1)
  have peak : points F k 2 = {q (0,0)} :=
    piece _ _ (by rw [all]; simp) (fun x hx => (cls x hx).2.2)
  exact ⟨inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    back,F,k,hF,smooth,ok,all,pit,passes,peak,count_eq bij.injOn pit passes peak⟩

theorem both_examples : Example torus ∧ Example FalseField.q := by
  constructor
  · exact make _ both.1 Charts.coverT Charts.transitions.1
  obtain ⟨_,_,cp,cn,t2,sc,loc,_⟩ := FalseField.witness
  exact make _ both.2 loc Charts.transitions.2

end
end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust4.Examples
