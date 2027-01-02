import Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Cover
import Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Projective
import Arche.Lessons.Astra.TopBundlesLTopologyCategories1.RingPS
noncomputable section
namespace Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Bundle
open Arche.Lessons.CharacteristicClasses
open Function Arche.Lessons.Singular Arche.Lessons.Singular.Pairs Arche.Lessons.Singular.Chains
open Arche.Lessons.CharacteristicClasses.Cochains hiding rep
open Arche.Lessons.CharacteristicClasses.Relative
open Arche.Lessons.CharacteristicClasses.Cup hiding one
open Arche.Lessons.CharacteristicClasses.Cohomology
variable {R : Type} [CommRing R] {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
open ProductPS MV Power Iterate
variable {n d i k : ℕ} {U V : Set Y}

open Arche.Lessons.VectorBundles.Shared Arche.Lessons.VectorBundles.Shared.VBundle
open Projective RealClass ComplexClass Hyper
variable {K : Type} [RCLike K] {m : ℕ}

def FiniteAtlas (E : VBundle.{0,0} K X) (k : ℕ) :=
  ∃ s : Finset (Set X), (∀ U ∈ s, IsOpen U ∧ Nonempty (E.FrameOn U k)) ∧
    ∀ x, ∃ U ∈ s, x ∈ U

lemma atlas [CompactSpace X] {E : VBundle.{0,0} K X} (h : E.HasRank k) : FiniteAtlas E k := by
  classical
  have aux (x : X) : ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Nonempty (E.FrameOn U k) := by
    obtain ⟨U,op,hx,l,⟨f⟩⟩ := E.exists_frame x
    have eq : l = k := (f.finrank_eq hx).symm.trans (h x)
    subst l
    exact ⟨U,op,hx,⟨f⟩⟩
  choose U op cov fr using aux
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U op (fun x _ => Set.mem_iUnion.mpr ⟨x,cov x⟩)
  refine ⟨s.image U,?_,fun x => ?_⟩
  · intro V hv
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hv
    exact ⟨op x,fr x⟩
  · obtain ⟨y,hy,h⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact ⟨U y,Finset.mem_image.mpr ⟨y,hy,rfl⟩,h⟩

def real (E : VBundle.{0,0} ℝ X) := w₁ (L E) (Projective.rank E)
def complex (E : VBundle.{0,0} ℂ X) := -c₁ (L E) (Projective.rank E)

lemma localFree (E : VBundle.{0,0} K X) (a : HC R (P E) ∅ d)
    (b : HC R (PS K m) ∅ d)
    (prod : ∀ Y : Type, ∀ [TopologicalSpace Y], Free (ContinuousMap.fst : C(Y × PS K m,Y))
      (pul ContinuousMap.snd d b) (m+1))
    (h : ∀ (U : Set X) (o : IsOpen U) (f : E.FrameOn U (m+1)),
      pul (Projective.into o f) d a = pul ContinuousMap.snd d b)
    (cover : FiniteAtlas E (m+1)) : Free (π E) a (m+1) := by
  obtain ⟨s,op,cov⟩ := cover
  apply Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Cover.finite s (fun U hu => (op U hu).1) _ cov
  intro U hu T o sub
  let f := (op U hu).2.some.restrict sub
  refine Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Cover.transfer (Projective.chart o f) (Homeomorph.refl T) rfl ?_ (prod T)
  exact (pull_comp (Projective.chart o f).toContinuousMap (val _) _ _ (Set.mapsTo_empty _ _) _ a).trans
    (h T o f)

lemma realFree (E : VBundle.{0,0} ℝ X) (h : FiniteAtlas E (m+1)) :
    Free (π E) (real E) (m+1) := by
  refine localFree E _ (Taut.realA m) (Taut.real_product m) ?_ h
  intro U o f
  rw [real,Taut.realA]
  exact ((w₁_pull _ _ (Set.mapsTo_empty _ _)).symm.trans
    (w₁_iso _ _ (local_iso o f).some)).trans (w₁_pull _ _ (Set.mapsTo_empty _ _))

lemma complexFree (E : VBundle.{0,0} ℂ X) (h : FiniteAtlas E (m+1)) :
    Free (π E) (complex E) (m+1) := by
  refine localFree E _ (Taut.complexA m) (Taut.complex_product m) ?_ h
  intro U o f
  rw [complex,Taut.complexA,map_neg,map_neg]
  exact congrArg Neg.neg (((c₁_pull _ _ (Set.mapsTo_empty _ _)).symm.trans
    (c₁_iso _ _ (local_iso o f).some)).trans (c₁_pull _ _ (Set.mapsTo_empty _ _)))

theorem certificate :
    (∀ (m : ℕ) (Y : Type) [TopologicalSpace Y],
      Free (ContinuousMap.fst : C(Y × PS ℝ m,Y)) (pul ContinuousMap.snd 1 (Taut.realA m)) (m+1)) ∧
    (∀ (m : ℕ) (Y : Type) [TopologicalSpace Y],
      Free (ContinuousMap.fst : C(Y × PS ℂ m,Y)) (pul ContinuousMap.snd 2 (Taut.complexA m)) (m+1)) ∧
    (∀ m : ℕ, RingPS.Truncated (Taut.realA m) m ∧ RingPS.Truncated (Taut.complexA m) m) ∧
    (∀ (X : Type) [TopologicalSpace X] (m : ℕ) (E : VBundle.{0,0} ℝ X),
      FiniteAtlas E (m+1) → Free (π E) (real E) (m+1) ∧
        ∀ n, Injective (pul (R := ZMod 2) (π E) n)) ∧
    (∀ (X : Type) [TopologicalSpace X] (m : ℕ) (E : VBundle.{0,0} ℂ X),
      FiniteAtlas E (m+1) → Free (π E) (complex E) (m+1) ∧
        ∀ n, Injective (pul (R := ℤ) (π E) n)) :=
  ⟨Taut.real_product,Taut.complex_product,fun m => ⟨RingPS.real_ring m,RingPS.complex_ring m⟩,
    fun _ _ _ E h => ⟨realFree E h,Classes.inject (realFree E h)⟩,
    fun _ _ _ E h => ⟨complexFree E h,Classes.inject (complexFree E h)⟩⟩

end Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Bundle
