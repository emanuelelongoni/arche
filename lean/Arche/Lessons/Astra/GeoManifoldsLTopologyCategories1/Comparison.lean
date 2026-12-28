import Mathlib
import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.Theorem
import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.MayerVietoris
import TauCeti.Geometry.Manifold.SmoothGoodCover.DeRham
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import TauCeti.Geometry.Manifold.Metrizable
import TauCeti.Order.SupClosed
import Arche.Lessons.Astra.GeoManifoldsLTopologyCategories1.Inclusion

noncomputable section
open Set TopologicalSpace TauCeti CategoryTheory
open scoped Manifold ContDiff
namespace Arche.Lessons.Astra.GeoManifoldsLTopologyCategories1.Comparison

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M]

/-- Transport the comparison along a change of manifold, using naturality. -/
theorem transport {N : Type} [TopologicalSpace N] [ChartedSpace H N] [T2Space N]
    [SigmaCompactSpace N] [IsManifold I ∞ N] (e : M ≃ₘ⟮I, I⟯ N) (k : ℕ)
    (h : Function.Bijective (deRhamHom I N k)) :
    Function.Bijective (deRhamHom I M k) := by
  let f : TopCat.of M ⟶ TopCat.of N := TopCat.ofHom ⟨e,e.continuous⟩
  have : IsIso f := TopCat.isIso_of_bijective_of_isClosedMap f e.toHomeomorph.bijective
    e.toHomeomorph.isClosedMap
  let G := singularCohomologyFunctor (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) k
  have he := ConcreteCategory.bijective_of_isIso (G.map f.op)
  let L := deRhamCohomology.equivOfDiffeomorph e k
  have hcomp : Function.Bijective (deRhamHom I M k ∘ L) := by
    have eq : deRhamHom I M k ∘ L = (ConcreteCategory.hom (G.map f.op)) ∘ deRhamHom I N k :=
      funext fun z => deRhamHom_map e.contMDiff k z
    rw [eq]
    exact he.comp h
  exact (Function.Bijective.of_comp_iff _ L.bijective).mp hcomp

def Good (U : Opens M) : Prop :=
  ∀ [SigmaCompactSpace U] k, Function.Bijective (deRhamHom I U k)

/-- Use the two-set Mayer–Vietoris comparison on the union as its own manifold. -/
lemma union (U V : Opens M) (hu : Good I U) (hv : Good I V)
    (hi : Good I (U ⊓ V)) : Good I (U ⊔ V) := by
  intro _ k
  let f : C((U ⊔ V : Opens M), M) := ⟨Subtype.val, continuous_subtypeVal⟩
  let W := Opens.comap f
  have hcover : W U ⊔ W V = ⊤ := by
    rw [← map_sup]
    exact eq_top_iff.mpr fun x _ => x.property
  have lift (A : Opens M) (ha : A ≤ U ⊔ V) (hg : Good I A) : Good I (W A) := by
    intro _ j
    have := TauCeti.Manifold.sigmaCompactSpace_opens I A
    exact transport I (Diffeomorph.nestedOpen ha) j (hg j)
  have hwi : Good I (W U ⊓ W V) := by
    rw [← map_inf]
    exact lift _ (inf_le_left.trans le_sup_left) hi
  have := TauCeti.Manifold.sigmaCompactSpace_opens I (W U)
  have := TauCeti.Manifold.sigmaCompactSpace_opens I (W V)
  have := TauCeti.Manifold.sigmaCompactSpace_opens I (W U ⊓ W V)
  exact bijective_deRhamHom_of_sup_eq_top I _ _ hcover
    (fun j => lift U le_sup_left hu j) (fun j => lift V le_sup_right hv j)
    (fun j => hwi j) k

variable (C : SmoothGoodCover I (M := M)) [Finite C.Index]
include C

/-- Simultaneous induction for the two comparisons. Every nonempty intersection
only needs a smooth contraction, as supplied by radial contraction in a chart. -/
theorem comparisons :
    QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex I M).ι (ModuleCat.of ℝ ℝ)) ∧
    ∀ k, Function.Bijective (deRhamHom I M k) := by
  classical
  let P (U : Opens M) := Inclusion.P I U ∧ Good I U
  have empty (U : Opens M) [IsEmpty U] : P U :=
    ⟨Inclusion.empty I U, fun j => bijective_deRhamHom_of_isEmpty I U j⟩
  let B : Set (Opens M) := {A | ∃ s : Finset C.Index, s.Nonempty ∧ s.inf C.openSet = A}
  have hb : InfClosed B := by
    rintro _ ⟨s,hs,rfl⟩ _ ⟨t,_,rfl⟩
    exact ⟨s ∪ t,hs.mono Finset.subset_union_left,Finset.inf_union⟩
  have hbase : ∀ U ∈ B, P U := by
    rintro _ ⟨s,hs,rfl⟩
    rcases ((s.inf C.openSet : Opens M) : Set M).eq_empty_or_nonempty with h|h
    · have : IsEmpty ↥(s.inf C.openSet) := ⟨fun x => by
        have hx := x.property
        change x.val ∈ ((s.inf C.openSet : Opens M) : Set M) at hx
        simp [h] at hx⟩
      exact empty _
    refine ⟨Inclusion.contract I _ _ _ (C.smooth s hs h) (C.at_zero s hs h) (C.at_one s hs h),?_⟩
    intro _ k
    let F := fun p : ↥(s.inf C.openSet) × Icc (0 : ℝ) 1 =>
      C.contract s hs h (1 - p.2.val, p.1)
    have hf : ContMDiff (I.prod (𝓡∂ 1)) I ∞ F := (C.smooth s hs h).comp
      ((contMDiff_const.sub ((contMDiff_subtypeVal_Icc (x := 0) (y := 1)).comp
        contMDiff_snd)).prodMk contMDiff_fst)
    exact bijective_deRhamHom_of_contraction I _ hf (c := C.center s hs h)
      (fun x => by simp [F]) (fun x => by simp [F]) k
  have step (U V : Opens M) (a : P U) (b : P V) (d : P (U ⊓ V)) : P (U ⊔ V) :=
    ⟨Inclusion.union I U V a.1 b.1 d.1, union I U V a.2 b.2 d.2⟩
  let := Fintype.ofFinite C.Index
  have : IsEmpty ↥(⊥ : Opens M) := Subtype.isEmpty_false
  have hall := finset_sup_of_inf_closed P hb (empty ⊥) hbase step
    (Finset.univ.image C.openSet) (by
      intro A ha
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact ⟨{i},Finset.singleton_nonempty i,Finset.inf_singleton⟩)
  rw [Finset.sup_image, Function.id_comp, Finset.sup_univ_eq_iSup, C.iSup_openSet] at hall
  have := TauCeti.Manifold.sigmaCompactSpace_opens I (⊤ : Opens M)
  exact ⟨Inclusion.globalize I hall.1, fun k =>
    transport I (Diffeomorph.ofTop (I := I) (n := ∞) ⊤ rfl).symm k (hall.2 k)⟩

theorem finiteDR (k : ℕ) : FiniteDimensional ℝ (deRhamCohomology I M k) := by
  let := Fintype.ofFinite C.Index
  have hf := C.finiteDimensional_deRhamCohomology_finsetSup Finset.univ k
  rw [Finset.sup_univ_eq_iSup, C.iSup_openSet] at hf
  exact FiniteDimensional.of_injective _
    (deRhamCohomology.equivOfDiffeomorph (Diffeomorph.ofTop (I := I) (n := ∞) ⊤ rfl) k).injective

end Arche.Lessons.Astra.GeoManifoldsLTopologyCategories1.Comparison
