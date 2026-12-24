import Mathlib

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
namespace Arche.Lessons.Monads.Compact

open Set Filter Topology
universe u

/-- cat.monads.compact.proof. Distinct ultrafilters are separated by a
basic open and its complement. -/
theorem separated (X : Type u) : T2Space (Ultrafilter X) := by
  constructor
  intro p q ne
  have notle : ¬ (p : Filter X) ≤ (q : Filter X) :=
    fun h => ne (Ultrafilter.coe_le_coe.mp h)
  change ¬ ∀ ⦃s : Set X⦄, s ∈ q → s ∈ p at notle
  push Not at notle
  obtain ⟨s,hq,hp⟩ := notle
  exact ⟨_,_,(ultrafilter_isClosed_basic s).isOpen_compl,ultrafilter_isOpen_basic s,
    hp,hq,disjoint_compl_left⟩

/-- cat.monads.compact.proof. A cover with no finite subcover would
produce an ultrafilter containing all the complementary basic sets. -/
theorem compactBeta (X : Type u) : CompactSpace (Ultrafilter X) := by
  classical
  constructor
  apply isCompact_iff_finite_subcover.mpr
  intro I U op cover
  by_contra no
  let S : Set (Set X) := {A | ∃ i, {p : Ultrafilter X | Aᶜ ∈ p} ⊆ U i}
  have finite : ∀ t : Finset (Set X), (↑t : Set (Set X)) ⊆ S →
      (⋂₀ (↑t : Set (Set X))).Nonempty := by
    intro t ht
    have choices : ∀ A : ↥t, ∃ i, {p : Ultrafilter X | A.valᶜ ∈ p} ⊆ U i :=
      fun A => ht A.property
    choose i hi using choices
    have h := fun h => no ⟨t.attach.image i,h⟩
    obtain ⟨p,_,hp⟩ := Set.not_subset.mp h
    have allmem : ∀ A ∈ t, A ∈ p := by
      intro A ha
      by_contra hn
      let a : ↥t := ⟨A,ha⟩
      exact hp (mem_iUnion₂.mpr ⟨i a,Finset.mem_image_of_mem _ (Finset.mem_attach _ a),
        hi a (Ultrafilter.compl_mem_iff_notMem.mpr hn)⟩)
    exact Filter.nonempty_of_mem ((Filter.sInter_mem (f := (p : Filter X))
      t.finite_toSet).mpr allmem)
  obtain ⟨p,hp⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty S finite
  obtain ⟨i,hi⟩ := mem_iUnion.mp (cover (mem_univ p))
  obtain ⟨_,⟨A,rfl⟩,ha,hsub⟩ := ultrafilterBasis_is_basis.mem_nhds_iff.mp
    ((op i).mem_nhds hi)
  have hc : Aᶜ ∈ p := hp (show Aᶜ ∈ S from ⟨i,by rwa [compl_compl]⟩)
  exact (Ultrafilter.compl_mem_iff_notMem.mp hc) ha

variable {X : Type u} {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K]

def bar (f : X → K) (p : Ultrafilter X) : K := (p.map f).lim

lemma cont (f : X → K) : Continuous (bar f) := by
  apply continuous_def.mpr
  intro V hv
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨W,hw,inW,cl⟩ := normal_exists_closure_subset
    (isClosed_singleton (X := K) (x := bar f p)) hv (singleton_subset_iff.mpr hp)
  have hw' : f ⁻¹' W ∈ p :=
    (p.map f).le_nhds_lim (hw.mem_nhds (inW (mem_singleton _)))
  filter_upwards [(ultrafilter_isOpen_basic (f ⁻¹' W)).mem_nhds hw'] with q hq
  exact cl (mem_closure_iff_ultrafilter.mpr ⟨q.map f,hq,(q.map f).le_nhds_lim⟩)

lemma extendsPure (f : X → K) (x : X) : bar f (pure x) = f x := by
  apply Ultrafilter.lim_eq_iff_le_nhds.mpr
  rw [Ultrafilter.map_pure]
  exact pure_le_nhds _

def beta (X : Type u) : CompHaus.{u} :=
  letI := separated X
  letI := compactBeta X
  CompHaus.of (Ultrafilter X)

def bij (X : Type u) (K : CompHaus.{u}) : (beta X ⟶ K) ≃ (X ⟶ (forget CompHaus).obj K) where
  toFun k := TypeCat.ofHom fun x => k (pure x : Ultrafilter X)
  invFun f := CompHausLike.ofHom _ ⟨bar (K := K) f, cont (K := K) f⟩
  left_inv k := by
    let f : X → K := fun x => k (pure x : Ultrafilter X)
    have eq : bar f = (k : Ultrafilter X → K) :=
      denseRange_pure.equalizer (cont f) k.hom.hom.continuous (funext (extendsPure f))
    ext p
    exact congrFun eq p
  right_inv f := by
    ext x
    exact extendsPure (K := K) f x

def ad := Adjunction.adjunctionOfEquivLeft (G := forget CompHaus.{u}) (F_obj := beta)
  bij (by intros; rfl)

/-- cat.monads.compact.proof. The comparison action is extension of the identity. -/
theorem evaluation (K : CompHaus.{u}) (p : Ultrafilter K) :
    (ad.counit.app K) p = p.lim := by
  change (p.map id).lim = _
  simp

lemma quotientHausdorff {A B Z : Type u} [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace B] [CompactSpace B] [T2Space B] [TopologicalSpace Z]
    (f g : A → B) (hf : Continuous f) (hg : Continuous g)
    (h : B → Z) (q : IsQuotientMap h) (s : Z → B) (t : B → A)
    (eq : ∀ a, h (f a) = h (g a)) (ft : ∀ b, f (t b) = b)
    (gt : ∀ b, g (t b) = s (h b)) : T2Space Z := by
  let D := {p : A × A | g p.1 = g p.2}
  let E := {p : B × B | h p.1 = h p.2}
  have image : E = Prod.map f f '' D := by
    ext ⟨b,c⟩
    constructor
    · intro e
      change h b = h c at e
      refine ⟨(t b,t c),show g (t b) = g (t c) by rw [gt,gt,e],?_⟩
      simp [ft]
    · rintro ⟨⟨a,a'⟩,ha,he⟩
      change g a = g a' at ha
      rw [← he]
      exact (eq a).trans ((congrArg h ha).trans (eq a').symm)
  have closedD : IsClosed D := isClosed_eq (hg.comp continuous_fst) (hg.comp continuous_snd)
  have closedE : IsClosed E := by
    rw [image]
    exact (closedD.isCompact.image (hf.prodMap hf)).isClosed
  have closed : IsClosedMap h := by
    intro C hc
    apply q.isCoinducing.isClosed_preimage.mp
    have proj : h ⁻¹' (h '' C) = Prod.snd '' (E ∩ Prod.fst ⁻¹' C) := by
      ext b
      constructor
      · rintro ⟨c,hc',e⟩
        exact ⟨(c,b),⟨e,hc'⟩,rfl⟩
      · rintro ⟨⟨c,d⟩,⟨e,hc'⟩,rfl⟩
        exact ⟨c,hc',e⟩
    rw [proj]
    exact ((closedE.inter (hc.preimage continuous_fst)).isCompact.image continuous_snd).isClosed
  have fiber (z : Z) : IsClosed (h ⁻¹' {z}) := by
    obtain ⟨b,rfl⟩ := q.surjective z
    exact closedE.preimage (continuous_id.prodMk (continuous_const (y := b)))
  constructor
  intro z w ne
  obtain ⟨V,W,hV,hW,v,w',dis⟩ := normal_separation (fiber z) (fiber w)
    (Disjoint.preimage h (disjoint_singleton.mpr ne))
  refine ⟨_,_,(closed _ hV.isClosed_compl).isOpen_compl,
    (closed _ hW.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
  · rintro ⟨b,hb,e⟩
    exact hb (v e)
  · rintro ⟨b,hb,e⟩
    exact hb (w' e)
  · apply Set.disjoint_left.mpr
    intro y hy hy'
    obtain ⟨b,rfl⟩ := q.surjective y
    exact Set.disjoint_left.mp dis (by_contra fun hn => hy ⟨b,hn,rfl⟩)
      (by_contra fun hn => hy' ⟨b,hn,rfl⟩)

/-- cat.monads.compact.proof. Apply Beck to the ultrafilter adjunction
using closed bijections and the quotient topology on split quotients. -/
theorem monadic : Nonempty (MonadicRightAdjoint (forget CompHaus.{u})) := by
  let G := forget CompHaus.{u}
  have reflect : G.ReflectsIsomorphisms := by
    constructor
    intro A B k hk
    let e : A ≃ B := Equiv.ofBijective k ((isIso_iff_bijective (G.map k)).mp hk)
    have hc : Continuous e := k.hom.hom.continuous
    let l : B ⟶ A := CompHausLike.ofHom _ ⟨e.symm,hc.continuous_symm_of_equiv_compact_to_t2⟩
    exact ⟨⟨l, by ext x; exact e.symm_apply_apply x, by ext x; exact e.apply_symm_apply x⟩⟩
  have pair : ∀ {A B : CompHaus.{u}} (g f : A ⟶ B), G.IsSplitPair g f →
      HasCoequalizer g f ∧ Nonempty (PreservesColimit (parallelPair g f) G) := by
    intro A B g f d
    obtain ⟨Z,h,⟨r⟩⟩ := d.splittable
    let s : Z → B := r.rightSection
    let t : B → A := r.leftSection
    have hs (z : Z) : h (s z) = z := ConcreteCategory.congr_hom r.rightSection_π z
    have ft (b : B) : f (t b) = b := ConcreteCategory.congr_hom r.leftSection_bottom b
    have gt (b : B) : g (t b) = s (h b) := ConcreteCategory.congr_hom r.leftSection_top b
    have eq (x : A) : h (g x) = h (f x) := ConcreteCategory.congr_hom r.condition x
    let top : TopologicalSpace Z := TopologicalSpace.coinduced h inferInstance
    have quot : IsQuotientMap (⇑h) := ⟨⟨rfl⟩,fun z => ⟨s z,hs z⟩⟩
    have cp := Function.Surjective.compactSpace quot.continuous quot.surjective
    have sep := quotientHausdorff f g f.hom.hom.continuous g.hom.hom.continuous h quot s t
      (fun x => (eq x).symm) ft gt
    let M := CompHaus.of Z
    let q : B ⟶ M := CompHausLike.ofHom _ ⟨h,quot.continuous⟩
    have cond : g ≫ q = f ≫ q := by ext x; exact eq x
    let col : IsColimit (Cofork.ofπ q cond) := Cofork.IsColimit.mk' _ fun c => by
      let k := c.π
      let l : Z → c.pt := k ∘ s
      have fac (b : B) : l (h b) = k b := by
        have a : k (g (t b)) = k (f (t b)) := ConcreteCategory.congr_hom c.condition (t b)
        rwa [gt,ft] at a
      have hl : Continuous l := quot.continuous_iff.mpr
        (by rw [show l ∘ h = ⇑k from funext fac]; exact k.hom.hom.continuous)
      refine ⟨CompHausLike.ofHom _ ⟨l,hl⟩, by ext b; exact fac b, ?_⟩
      intro m hm
      ext z
      have a : m (h (s z)) = k (s z) := ConcreteCategory.congr_hom hm (s z)
      rwa [hs] at a
    refine ⟨⟨⟨_,col⟩⟩, ⟨preservesColimit_of_preserves_colimit_cocone col ?_⟩⟩
    exact (isColimitMapCoconeCoforkEquiv G cond).symm r.isCoequalizer

  have existsQ : CategoryTheory.Monad.HasCoequalizerOfIsSplitPair G :=
    ⟨fun f g d => (pair f g d).1⟩
  let preserves : CategoryTheory.Monad.PreservesColimitOfIsSplitPair G :=
    ⟨fun f g d => Classical.choice (pair f g d).2⟩
  exact ⟨CategoryTheory.Monad.monadicOfHasPreservesGSplitCoequalizersOfReflectsIsomorphisms ad⟩

/-- cat.monads.compact.proof. Monadicity with the specified free objects
and algebra structure, computed as the counit on ultrafilters. -/
theorem certificate :
    Nonempty (MonadicRightAdjoint (forget CompHaus.{u})) ∧
    (∀ X : Type u, (forget CompHaus).obj (beta X) = Ultrafilter X) ∧
    ∀ (K : CompHaus.{u}) (p : Ultrafilter K),
      ((CategoryTheory.Monad.comparison ad).obj K).a p = p.lim :=
  ⟨monadic, fun _ => rfl, evaluation⟩

