import Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Taut

noncomputable section
namespace Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Projective
open Function Matrix Arche.Lessons.VectorBundles.Shared Arche.Lessons.VectorBundles.Projections
open Arche.Lessons.VectorBundles.Shared.VBundle Arche.Lessons.VectorBundles.Cocycles
open Arche.Lessons.CharacteristicClasses.Hyper
open scoped LinearAlgebra.Projectivization

variable {K X : Type} [RCLike K] [TopologicalSpace X] {m : ℕ}
    {E : VBundle.{0,0} K X} {U : Set X}

structure P (E : VBundle.{0,0} K X) where
  base : X
  line : ℙ K (E.Fib base)

abbrev Away (E : VBundle.{0,0} K X) := {v : E.Total // v.vec ≠ 0}

def mk (v : Away E) : P E := ⟨v.1.base,Projectivization.mk K v.1.vec v.2⟩

instance (E : VBundle.{0,0} K X) : TopologicalSpace (P E) :=
  .coinduced (mk (E := E)) inferInstance

lemma quotient (E : VBundle.{0,0} K X) : Topology.IsQuotientMap (mk (E := E)) := by
  refine ⟨⟨rfl⟩,?_⟩
  rintro ⟨x,ℓ⟩
  induction ℓ using Projectivization.ind with
  | h v hv => exact ⟨⟨⟨x,v⟩,hv⟩,rfl⟩

def π (E : VBundle.{0,0} K X) : C(P E,X) :=
  ⟨P.base,(quotient E).continuous_iff.mpr (E.cont_base.comp continuous_subtypeVal)⟩

private def coords (f : E.FrameOn U (m+1)) (x : (π E) ⁻¹' U) : PS K m :=
  let a := (f.equiv ⟨x.1.base,x.2⟩).symm
  Projectivization.map a.toLinearMap a.injective x.1.line

private lemma cont_coords (o : IsOpen U) (f : E.FrameOn U (m+1)) : Continuous (coords f) := by
  apply ((quotient E).restrictPreimage_isOpen (o.preimage (π E).continuous)).continuous_iff.mpr
  exact Projectivization.continuous_mk
    (f.cont_symm.comp ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk
      fun x => x.2)) (fun x => (map_ne_zero_iff _ (LinearEquiv.injective _)).mpr x.1.2)

private def fromChart (f : E.FrameOn U (m+1)) (y : U × PS K m) : P E :=
  ⟨y.1,Projectivization.map (f.equiv y.1).toLinearMap (f.equiv y.1).injective y.2⟩

private lemma cont_fromChart (f : E.FrameOn U (m+1)) : Continuous (fromChart f) := by
  have hq := (IsOpenQuotientMap.id (X := U)).prodMap
    (Projectivization.isOpenQuotientMap_mk' (K := K) (V := V K m))
  apply hq.continuous_comp_iff.mp
  exact (quotient E).continuous.comp
    ((f.cont.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).subtype_mk
      fun p => (map_ne_zero_iff _ (f.equiv p.1).injective).mpr p.2.2)

private lemma invert {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module K A] [Module K B]
    (e : A ≃ₗ[K] B) (x : ℙ K A) :
    Projectivization.map e.symm.toLinearMap e.symm.injective
      (Projectivization.map e.toLinearMap e.injective x) = x := by
  induction x using Projectivization.ind with | h v hv =>
  rw [Projectivization.map_mk,Projectivization.map_mk]
  simp

def chart (o : IsOpen U) (f : E.FrameOn U (m+1)) : U × PS K m ≃ₜ ((π E) ⁻¹' U) where
  toFun y := ⟨fromChart f y,y.1.2⟩
  invFun x := (⟨x.1.base,x.2⟩,coords f x)
  left_inv y := Prod.ext rfl (invert (f.equiv y.1) y.2)
  right_inv x := Subtype.ext (congrArg (P.mk x.1.base)
    (invert (f.equiv ⟨x.1.base,x.2⟩).symm x.1.line))
  continuous_toFun := (cont_fromChart f).subtype_mk _
  continuous_invFun := (((π E).continuous.comp continuous_subtypeVal).subtype_mk _).prodMk
    (cont_coords o f)

def into (o : IsOpen U) (f : E.FrameOn U (m+1)) : C(U × PS K m,P E) :=
  ⟨fun y => (chart o f y).1, continuous_subtypeVal.comp (chart o f).continuous⟩

lemma base_into (o : IsOpen U) (f : E.FrameOn U (m+1)) (y : U × PS K m) :
    π E (into o f y) = y.1 := rfl

abbrev LF (x : P E) := ↥(x.line.submodule)

instance lTop (E : VBundle.{0,0} K X) : TopologicalSpace (Pt (LF (E := E))) :=
  .induced (fun e => (e.base,(⟨e.base.base,e.vec.val⟩ : E.Total))) inferInstance

lemma l_cont {Z : Type*} [TopologicalSpace Z] {g : Z → Pt (LF (E := E))} :
    Continuous g ↔ Continuous (fun z => (g z).base) ∧
    Continuous (fun z => (⟨(g z).base.base,(g z).vec.val⟩ : E.Total)) :=
  continuous_induced_rng.trans continuous_prodMk

private lemma sub_map {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module K A] [Module K B]
    (e : A ≃ₗ[K] B) (x : ℙ K A) :
    x.submodule.map e.toLinearMap =
      (Projectivization.map e.toLinearMap e.injective x).submodule := by
  induction x using Projectivization.ind with | h v hv =>
  rw [Projectivization.map_mk,Projectivization.submodule_mk,Projectivization.submodule_mk,
    Submodule.map_span,Set.image_singleton]

private def localLinear (f : E.FrameOn U (m+1)) (x : (π E) ⁻¹' U) :
    LF x.1 ≃ₗ[K] (Taut.taut K m).Fib (coords f x) :=
  (f.equiv ⟨x.1.base,x.2⟩).symm.ofSubmodules x.1.line.submodule (fix (Taut.P (coords f x)))
    (by rw [Taut.fix_eq]; exact sub_map _ _)

private def patch (f : E.FrameOn U (m+1)) (W : Set (PS K m)) : Set (P E) :=
  {x | ∃ hx : x ∈ (π E) ⁻¹' U, coords f ⟨x,hx⟩ ∈ W}

private lemma patch_open (o : IsOpen U) (f : E.FrameOn U (m+1))
    {W : Set (PS K m)} (hw : IsOpen W) : IsOpen (patch f W) := by
  have eq : patch f W = Subtype.val '' (coords f ⁻¹' W) := by
    ext x
    exact ⟨fun ⟨hx,h⟩ => ⟨⟨x,hx⟩,h,rfl⟩,by rintro ⟨y,hy,rfl⟩; exact ⟨y.2,hy⟩⟩
  rw [eq]
  exact (o.preimage (π E).continuous).isOpenMap_subtypeVal _ (hw.preimage (cont_coords o f))

private def localFrame (o : IsOpen U) (f : E.FrameOn U (m+1))
    {W : Set (PS K m)} (g : (Taut.taut K m).FrameOn W 1) :
    Frame K (LF (E := E)) (patch f W) 1 := by
  let j : patch f W → ((π E) ⁻¹' U) := fun x => ⟨x.1,x.2.choose⟩
  let t : patch f W → W := fun x => ⟨coords f (j x),x.2.choose_spec⟩
  have cj : Continuous j := continuous_subtypeVal.subtype_mk _
  have ct : Continuous t := ((cont_coords o f).comp cj).subtype_mk _
  refine ⟨fun x => (g.equiv (t x)).trans (localLinear f (j x)).symm,?_,?_⟩
  · apply l_cont.mpr
    have a := continuous_subtypeVal.comp (continuous_fst (X := patch f W) (Y := Fin 1 → K))
    have b := (proj_continuous_iff.mp
      (g.cont.comp ((ct.comp continuous_fst).prodMk continuous_snd))).2
    exact ⟨a,f.cont.comp ((((π E).continuous.comp a).subtype_mk
      fun q => q.1.2.choose).prodMk b)⟩
  · let Z := {e : Pt (LF (E := E)) // e.base ∈ patch f W}
    have h := l_cont.mp (continuous_subtypeVal (p := fun e : Pt (LF (E := E)) => e.base ∈ patch f W))
    have b : Continuous (fun z : Z => (⟨z.1.base,z.2⟩ : patch f W)) := h.1.subtype_mk _
    have a : Continuous (fun z : Z => (⟨coords f (j ⟨z.1.base,z.2⟩),
        localLinear f (j ⟨z.1.base,z.2⟩) z.1.vec⟩ : (Taut.taut K m).Total)) :=
      proj_continuous_iff.mpr ⟨(cont_coords o f).comp (cj.comp b),
        f.cont_symm.comp (h.2.subtype_mk fun z => z.2.choose)⟩
    exact g.cont_symm.comp (a.subtype_mk fun z => z.2.choose_spec)

def L (E : VBundle.{0,0} K X) : VBundle.{0,0} K (P E) where
  Fib := LF
  top := lTop E
  cont_base := (l_cont.mp continuous_id).1
  exists_frame x := by
    obtain ⟨U,o,hx,k,⟨f⟩⟩ := E.exists_frame x.base
    cases k with
    | zero =>
      have h := f.finrank_eq hx
      have d := x.line.submodule.finrank_le
      rw [x.line.finrank_submodule,h] at d
      omega
    | succ m =>
      obtain ⟨W,hw,h,⟨g⟩⟩ := Taut.rank.exists_frame (coords f ⟨x,hx⟩)
      exact ⟨patch f W,patch_open o f hw,⟨hx,h⟩,1,⟨localFrame o f g⟩⟩

lemma rank (E : VBundle.{0,0} K X) : (L E).HasRank 1 := fun x => x.line.finrank_submodule

private def linearChart (o : IsOpen U) (f : E.FrameOn U (m+1)) (y : U × PS K m) :
    (Taut.taut K m).Fib y.2 ≃ₗ[K] (L E).Fib (into o f y) :=
  (f.equiv y.1).ofSubmodules (fix (Taut.P y.2)) (into o f y).line.submodule
    (by rw [Taut.fix_eq]; exact sub_map _ _)

theorem local_iso (o : IsOpen U) (f : E.FrameOn U (m+1)) :
    Isom ((L E).pull (into o f)) ((Taut.taut K m).pull ContinuousMap.snd) := by
  apply Isom.symm
  refine ⟨⟨linearChart o f,?_,?_⟩⟩
  · have h := pull_continuous_iff (E := Taut.taut K m)
      (h := (ContinuousMap.snd : C(U × PS K m,PS K m))) |>.mp continuous_id
    exact pull_continuous_iff.mpr ⟨h.1,l_cont.mpr ⟨(into o f).continuous.comp h.1,
      f.cont.comp ((continuous_fst.comp h.1).prodMk (proj_continuous_iff.mp h.2).2)⟩⟩
  · have h := pull_continuous_iff (E := L E) (h := into o f) |>.mp continuous_id
    exact pull_continuous_iff.mpr ⟨h.1,proj_continuous_iff.mpr ⟨continuous_snd.comp h.1,
      f.cont_symm.comp ((l_cont.mp h.2).2.subtype_mk fun x => x.base.1.2)⟩⟩

end Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Projective
