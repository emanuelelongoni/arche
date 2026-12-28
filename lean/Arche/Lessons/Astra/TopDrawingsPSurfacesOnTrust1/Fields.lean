import Arche.Lessons.Manifolds.Flow
import Arche.Lessons.Manifolds.Partition
import Arche.Lessons.Manifolds.Transversal

set_option autoImplicit false
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Fields
noncomputable section

set_option linter.unusedSectionVars false
open Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology
open Arche.Lessons.Manifolds Arche.Lessons.Manifolds.ChartFields
open Arche.Lessons.Manifolds.Flow
universe u
variable {E : Type u} {H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [IsManifold I 1 M] [I.Boundaryless] [T2Space M]
  [CompactSpace M] {n : ℕ}

abbrev Field (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :=
  (x : M) → TangentSpace I x

/-- Bumped coordinate fields from finitely many charts span at every point.
A positive scalar multiple on the smaller open set suffices. -/
theorem spanning (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [IsManifold I 1 M]
    [I.Boundaryless] : ∃ n : ℕ, ∃ X : Fin n → Field I M, (∀ i, Smooth I (X i)) ∧
      ∀ p : M, ∀ S : Submodule ℝ E, (∀ i, X i p ∈ S) → ∀ v, v ∈ S := by
  classical
  choose b hb _ pos _ sub using fun p : M =>
    Partition.bump_at (I := I) (chart I p).open_source (mem_chart p)
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover (fun p => {q | 0 < b p q})
    (fun p => isOpen_lt continuous_const (hb p).continuous)
    (fun p _ => mem_iUnion.mpr ⟨p,pos p⟩)
  let B := Module.finBasis ℝ E
  let J := ↥t × Fin (Module.finrank ℝ E)
  let g := Fintype.equivFin J
  let Y : J → Field I M := fun j => b j.1.val • push (chart I j.1.val) (fun _ => B j.2)
  refine ⟨_,Y ∘ g.symm,fun i => ?_,fun p S hS v => ?_⟩
  · let j := g.symm i
    exact (hb j.1.val).contMDiffOn.smul_section_of_tsupport (chart I j.1.val).open_source
      (sub j.1.val) (fun x hx => (push_smooth _ hx contDiffAt_const).contMDiffWithinAt)
  obtain ⟨q,hq,hpos⟩ := mem_iUnion₂.mp (ht (mem_univ p))
  change 0 < b q p at hpos
  have hp := sub q (subset_tsupport (b q) (show p ∈ support (b q) from hpos.ne'))
  let A := e (chart I q) (chart I q p)
  have he (i) : A (B i) ∈ S := by
    have h := hS (g (⟨q,hq⟩,i))
    rw [comp_apply,g.symm_apply_apply] at h
    change b q p • A (B i) ∈ S at h
    simpa [hpos.ne'] using S.smul_mem (b q p)⁻¹ h
  have h : ∀ w, A w ∈ S := by
    intro w
    rw [← B.sum_repr w,map_sum]
    exact S.sum_mem fun i _ => by rw [map_smul]; exact S.smul_mem _ (he _)
  simpa only [A,e_d _ hp] using h (d (chart I q) p v)

abbrev Params (n : ℕ) := Fin n → ℝ
variable (X : Fin n → Field I M)

def move : List (Fin n) → Params n → M → M
  | [],_ => id
  | i :: l,s => φ (X i) (s i) ∘ move l s

variable (hX : ∀ i, Smooth I (X i))
include hX

lemma at_zero (p : M) (l : List (Fin n)) (s : Params n) (h : ∀ i ∈ l, s i = 0) :
    move X l s p = p := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [move,comp_apply,h i (by simp),ih (fun j hj => h j (by simp [hj]))]
    exact (maximal (hX i) p).2.1

lemma diffeo (l : List (Fin n)) (s : Params n) :
    ∃ d : Diffeomorph I I M M ∞, ⇑d = move X l s := by
  induction l with
  | nil => exact ⟨Diffeomorph.refl _ _ _,rfl⟩
  | cons i l ih =>
    obtain ⟨d,hd⟩ := ih
    obtain ⟨g,hg,_⟩ := (flow_compact (hX i)).2 (s i)
    exact ⟨d.trans g,by change ⇑g ∘ ⇑d = _; rw [hd,hg,move]⟩

lemma smooth_move (l : List (Fin n)) :
    ContMDiff (𝓘(ℝ, Params n).prod I) I ∞ (fun z : Params n × M => move X l z.1 z.2) := by
  induction l with
  | nil => exact contMDiff_snd
  | cons i l ih =>
    have h := (Flow.smooth (hX i)).2
    rw [show D (X i) = univ by ext; simp [D,(flow_compact (hX i)).1],contMDiffOn_univ] at h
    have d : ContMDiff 𝓘(ℝ, Params n) 𝓘(ℝ) ∞ (fun s : Params n => s i) :=
      (ContinuousLinearMap.proj i : Params n →L[ℝ] ℝ).contDiff.contMDiff
    exact h.comp ((d.comp contMDiff_fst).prodMk ih)

lemma axis (l : List (Fin n)) (hl : l.Nodup) {i : Fin n} (hi : i ∈ l) (t : ℝ) (p : M) :
    move X l (Pi.single i t) p = φ (X i) t p := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rw [move,comp_apply]
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp hl
    rcases List.mem_cons.mp hi with rfl|h
    · rw [Pi.single_eq_same,at_zero X hX p l _ (fun k hk =>
        Pi.single_eq_of_ne (by rintro rfl; contradiction) _)]
    · rw [Pi.single_eq_of_ne (show j ≠ i by rintro rfl; contradiction),ih hl h]
      exact (maximal (hX j) _).2.1

lemma onto (span : ∀ p : M, ∀ S : Submodule ℝ E, (∀ i, X i p ∈ S) → ∀ v, v ∈ S)
    (p : M) : Surjective (mfderiv 𝓘(ℝ, Params n) I (fun s => move X (List.finRange n) s p) 0) := by
  let l := List.finRange n
  let f := fun s => move X l s p
  let A : Params n →L[ℝ] E := mfderiv 𝓘(ℝ, Params n) I f 0
  suffices h : ∀ i, X i p ∈ LinearMap.range A.toLinearMap from span p _ h
  intro i
  let g : ℝ →L[ℝ] Params n := ContinuousLinearMap.single ℝ (fun _ : Fin n => ℝ) i
  have hf : ContMDiff 𝓘(ℝ, Params n) I ∞ f :=
    (smooth_move X hX l).comp (contMDiff_id.prodMk contMDiff_const)
  have he : f ∘ ⇑g = fun t => φ (X i) t p :=
    funext fun t => axis X hX l (List.nodup_finRange _) (List.mem_finRange i) t p
  have hm := maximal (hX i) p
  have hd := (hm.2.2 0 hm.1.zero).hasMFDerivAt (hm.1.isOpen.mem_nhds hm.1.zero)
  have eq := mfderiv_comp_apply (0 : ℝ) (g := f) (f := ⇑g)
    ((hf _).mdifferentiableAt (by simp)) (g.hasFDerivAt.hasMFDerivAt.mdifferentiableAt) 1
  refine ⟨g 1,?_⟩
  change A (g 1) = X i p
  have hu : @Eq E (mfderiv 𝓘(ℝ) I (f ∘ ⇑g) 0 1) (mfderiv 𝓘(ℝ, Params n) I f (g 0)
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, Params n) g 0 1)) := eq
  rw [he,hd.mfderiv,g.hasFDerivAt.hasMFDerivAt.mfderiv,map_zero] at hu
  refine hu.symm.trans ?_
  change (1 : ℝ) • (X i (φ (X i) 0 p) : E) = (X i p : E)
  rw [one_smul,hm.2.1]


end
end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Fields
