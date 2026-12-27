import Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Projective

noncomputable section
namespace Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Geometry
open Function Set Topology Arche.Lessons.VectorBundles.Shared
open Arche.Lessons.VectorBundles.Shared.VBundle Arche.Lessons.VectorBundles.Cocycles
open Arche.Lessons.CharacteristicClasses.Hyper Projective
open scoped LinearAlgebra.Projectivization

variable {K X Y : Type} [RCLike K] [TopologicalSpace X] [TopologicalSpace Y]
    {E : VBundle.{0,0} K X} {F : VBundle.{0,0} K Y} {f : C(Y,X)}

lemma zero_cont (E : VBundle.{0,0} K X) : Continuous (fun x => (⟨x,0⟩ : E.Total)) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨U,o,hx,k,⟨g⟩⟩ := E.exists_frame x
  have h : ContinuousOn (fun x => (⟨x,0⟩ : E.Total)) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (g.cont.comp (continuous_id.prodMk (continuous_const (y := (0 : Fin k → K))))).congr fun y => by simp
  exact h.continuousAt (o.mem_nhds hx)

def inclusion (E : VBundle.{0,0} K X) : Hom (L E) (E.pull (π E)) where
  lin x := x.line.submodule.subtype
  cont := pull_continuous_iff.mpr (l_cont (E := E) |>.mp continuous_id)

lemma inclusion_inj (E : VBundle.{0,0} K X) (x : P E) : Injective ((inclusion E).lin x) :=
  Subtype.val_injective

variable (i : Hom F (E.pull f)) (hi : ∀ y, Injective (i.lin y))

def pmap : C(P F,P E) where
  toFun x := ⟨f x.base,Projectivization.map (i.lin x.base) (hi x.base) x.line⟩
  continuous_toFun := by
    apply (quotient F).continuous_iff.mpr
    exact (quotient E).continuous.comp
      (((pull_continuous_iff.mp i.cont).2.comp continuous_subtypeVal).subtype_mk
        fun v => (map_ne_zero_iff _ (hi v.1.base)).mpr v.2)

lemma pmap_mk (v : Away F) : pmap i hi (mk v) =
    mk (E := E) ⟨⟨f v.val.base, i.lin v.val.base v.val.vec⟩,
      (map_ne_zero_iff _ (hi v.1.base)).mpr v.2⟩ := rfl

lemma base_pmap (y : P F) : π E (pmap i hi y) = f (π F y) := rfl

lemma line_pmap (x : P F) : x.line.submodule.map (i.lin x.base) =
    (pmap i hi x).line.submodule := by
  rcases x with ⟨x,ℓ⟩
  change ℓ.submodule.map (i.lin x) = (Projectivization.map (i.lin x) (hi x) ℓ).submodule
  induction ℓ using Projectivization.ind with | h v hv =>
  rw [Projectivization.map_mk,Projectivization.submodule_mk,Projectivization.submodule_mk,
    Submodule.map_span,Set.image_singleton]

theorem iso_pmap : Isom (L F) ((L E).pull (pmap i hi)) := by
  let g (x : P F) := ((i.lin x.base).domRestrict x.line.submodule).codRestrict
    (pmap i hi x).line.submodule (fun w => (line_pmap i hi x).le ⟨w,w.2,rfl⟩)
  refine isom_of_bijective ⟨g,?_⟩ (fun x => ⟨fun _ _ h =>
    Subtype.ext (hi x.base (congrArg Subtype.val h)),?_⟩)
  · have h := l_cont (E := F) |>.mp continuous_id
    exact pull_continuous_iff.mpr ⟨h.1,l_cont.mpr ⟨(pmap i hi).continuous.comp h.1,
      (pull_continuous_iff.mp i.cont).2.comp h.2⟩⟩
  · intro y
    obtain ⟨v,hv,e⟩ := (line_pmap i hi x).ge y.property
    exact ⟨⟨v,hv⟩,Subtype.ext e⟩

def induced (e : Iso F (E.pull f)) : C(P F,P E) :=
  pmap e.toHom (fun x => (e.lin x).injective)

theorem induced_iso (e : Iso F (E.pull f)) : Isom (L F) ((L E).pull (induced e)) :=
  iso_pmap e.toHom _

lemma ps_t2 (K : Type) [RCLike K] (m : ℕ) : T2Space (PS K m) := by
  apply T2Space.of_injective_continuous _ (Taut.P (K := K) (m := m)).continuous
  intro x y h
  apply Projectivization.submodule_injective
  rw [← Taut.fix_eq,← Taut.fix_eq,h]

lemma ps_compact (K : Type) [RCLike K] (m : ℕ) : CompactSpace (PS K m) := by
  let S := Metric.sphere (0 : V K m) 1
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have nz (v : S) : v.1 ≠ 0 := norm_pos_iff.mp
    ((mem_sphere_zero_iff_norm.mp v.2).symm ▸ zero_lt_one)
  let q : S → PS K m := fun v => Projectivization.mk K v.1 (nz v)
  refine Function.Surjective.compactSpace (f := q) (Projectivization.continuous_mk continuous_subtypeVal nz) ?_
  intro x
  induction x using Projectivization.ind with | h v hv =>
  have h : (‖v‖⁻¹ : K) • v ∈ S := by
    rw [mem_sphere_zero_iff_norm,norm_smul,norm_inv,RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  exact ⟨⟨_,h⟩,(Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr ⟨_,rfl⟩⟩

instance hausdorff (E : VBundle.{0,0} K X) [T2Space X] : T2Space (P E) := by
  constructor
  intro x y h
  by_cases he : π E x = π E y
  · obtain ⟨U,o,hx,k,⟨g⟩⟩ := E.exists_frame (π E x)
    cases k with
    | zero =>
      have d := x.line.submodule.finrank_le
      have a : Module.finrank K (E.Fib x.base) = 0 := g.finrank_eq hx
      rw [x.line.finrank_submodule,a] at d
      omega
    | succ m =>
      have : T2Space (PS K m) := ps_t2 K m
      let S := (π E) ⁻¹' U
      have : T2Space S := T2Space.of_injective_continuous (chart o g).symm.injective
        (chart o g).symm.continuous
      have hs := (o.preimage (π E).continuous).isOpenMap_subtypeVal
      have ne : (⟨x,hx⟩ : S) ≠ ⟨y,(show π E y ∈ U from he ▸ hx)⟩ := fun e => h (congrArg Subtype.val e)
      obtain ⟨u,v,hu,hv,ux,vy,d⟩ := t2_separation ne
      exact ⟨Subtype.val '' u,Subtype.val '' v,hs u hu,hs v hv,⟨_,ux,rfl⟩,⟨_,vy,rfl⟩,
        Set.disjoint_image_of_injective Subtype.val_injective d⟩
  · obtain ⟨u,v,hu,hv,hx,hy,d⟩ := t2_separation he
    exact ⟨(π E) ⁻¹' u,(π E) ⁻¹' v,hu.preimage (π E).continuous,hv.preimage (π E).continuous,
      hx,hy,d.preimage _⟩

private lemma compact_lift {U C : Set X} (o : IsOpen U) (sub : C ⊆ U) (hc : IsCompact C)
    {k : ℕ} (g : E.FrameOn U k) : IsCompact ((π E) ⁻¹' C) := by
  cases k with
  | zero =>
    suffices h : (π E) ⁻¹' C = ∅ by rw [h]; exact isCompact_empty
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    have a : Module.finrank K (E.Fib x.base) = 0 := g.finrank_eq (sub hx)
    have d := x.line.submodule.finrank_le
    rw [x.line.finrank_submodule,a] at d
    omega
  | succ m =>
    have : CompactSpace C := isCompact_iff_compactSpace.mp hc
    have : CompactSpace (PS K m) := ps_compact K m
    let j : C × PS K m → P E := fun y => into o g (Set.inclusion sub y.1,y.2)
    have hj : Continuous j := (into o g).continuous.comp
      (((continuous_inclusion sub).comp continuous_fst).prodMk continuous_snd)
    suffices h : (π E) ⁻¹' C = Set.range j by rw [h]; exact isCompact_range hj
    ext x
    constructor
    · intro hx
      let z : (π E) ⁻¹' U := ⟨x,sub hx⟩
      exact ⟨(⟨π E x,hx⟩,((chart o g).symm z).2),congrArg Subtype.val ((chart o g).apply_symm_apply z)⟩
    · rintro ⟨y,rfl⟩
      exact y.1.2

instance compact (E : VBundle.{0,0} K X) [CompactSpace X] [T2Space X] : CompactSpace (P E) := by
  have local_cover (x : X) : ∃ C : Set X, C ∈ 𝓝 x ∧ IsCompact ((π E) ⁻¹' C) := by
    obtain ⟨U,o,hx,k,⟨g⟩⟩ := E.exists_frame x
    obtain ⟨C,hc,xC,sub⟩ := exists_compact_subset o hx
    exact ⟨C,mem_interior_iff_mem_nhds.mp xC,compact_lift o sub hc g⟩
  choose C hc h using local_cover
  obtain ⟨s,hs⟩ := CompactSpace.elim_nhds_subcover C hc
  constructor
  have t := s.isCompact_biUnion (f := fun x => (π E) ⁻¹' C x) (fun i _ => h i)
  simpa only [← preimage_iUnion,hs,Set.top_eq_univ,preimage_univ] using t

lemma smul_cont (E : VBundle.{0,0} K X) :
    Continuous (fun p : K × E.Total => (⟨p.2.base,p.1 • p.2.vec⟩ : E.Total)) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨U,o,hx,k,⟨g⟩⟩ := E.exists_frame p.2.base
  let W := {q : K × E.Total | q.2.base ∈ U}
  have h : ContinuousOn (fun q : K × E.Total => (⟨q.2.base,q.1 • q.2.vec⟩ : E.Total)) W := by
    rw [continuousOn_iff_continuous_domRestrict]
    have a : Continuous (fun q : W => q.1.2) := continuous_snd.comp continuous_subtypeVal
    have b : Continuous (fun q : W => q.1.1) := continuous_fst.comp continuous_subtypeVal
    apply (g.continuous_iff E.cont_base (fun q => q.2)).mpr
    have c := E.cont_base.comp a
    refine ⟨c,?_⟩
    exact (b.smul (g.cont_symm.comp (a.subtype_mk fun q => q.2))).congr fun q =>
      (map_smul (g.equiv ⟨q.1.2.base,q.2⟩).symm q.1.1 q.1.2.vec).symm
  exact h.continuousAt ((o.preimage (E.cont_base.comp continuous_snd)).mem_nhds hx)

end Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Geometry
