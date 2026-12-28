import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Insert
import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.FiniteOrbit
import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Lift

set_option autoImplicit false
noncomputable section

namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Neighborhoods
open Atlas Cyclic FiniteOrbit Topology Set TopologicalSpace

variable {B Q J G : Type} [TopologicalSpace B] [TopologicalSpace Q]

lemma project_open {n : ℕ} (hn : 2 ≤ n) : IsOpenMap (project n) := by
  intro s hs
  have hm := (Cyclic.proper n hn).isClosedMap.isQuotientMap (project n).continuous (Cyclic.onto n hn)
  apply hm.isOpen_preimage.mp
  have h : project n ⁻¹' (project n '' s) =
      ⋃ i : Fin n, (fun p : P => (eta n ^ i.val * p.1,(eta n ^ i.val)⁻¹ * p.2)) ⁻¹' s := by
    ext x
    constructor
    · rintro ⟨y,hy,e⟩
      obtain ⟨i,hi,rfl⟩ := (fibres n hn _ _).mpr e.symm
      exact mem_iUnion.mpr ⟨⟨i,hi⟩,hy⟩
    intro hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    exact ⟨_,hi,((fibres n hn _ _).mp ⟨i.val,i.isLt,rfl⟩).symm⟩
  rw [h]
  exact isOpen_iUnion fun _ => hs.preimage (by fun_prop)

lemma separate [T2Space B] [Finite J] (b : J → B) (h : Function.Injective b) :
    ∃ V : J → Opens B, (∀ j, b j ∈ V j) ∧
      ∀ i j, i ≠ j → Disjoint (V i : Set B) (V j : Set B) := by
  have h' (i j : J) : ∃ U V : Opens B, b i ∈ U ∧ b j ∈ V ∧
      (i ≠ j → Disjoint (U : Set B) (V : Set B)) := by
    by_cases e : i = j
    · exact ⟨⊤,⊤,trivial,trivial,fun hn => (hn e).elim⟩
    obtain ⟨u,v,hu,hv,hi,hj,hd⟩ := t2_separation (h.ne e)
    exact ⟨⟨u,hu⟩,⟨v,hv⟩,hi,hj,fun _ => hd⟩
  choose U V hU hV hd using h'
  refine ⟨fun i => ⟨⋂ j, (U i j : Set B) ∩ V j i, isOpen_iInter_of_finite fun j =>
    (U i j).isOpen.inter (V j i).isOpen⟩,fun i => mem_iInter.mpr fun j => ⟨hU i j,hV j i⟩,?_⟩
  intro i j ne
  exact (hd i j ne).mono ((iInter_subset _ j).trans inter_subset_left)
    ((iInter_subset _ i).trans inter_subset_right)

lemma shrink [T2Space B] [Finite G] (x : B) (a : G → B ≃ₜ B) :
    ∃ V : Opens B, x ∈ V ∧ ∀ g y, y ∈ V → a g y ∈ V → a g x = x := by
  have h (g : G) : ∃ V : Opens B, x ∈ V ∧ ∀ y, y ∈ V → a g y ∈ V → a g x = x := by
    by_cases e : a g x = x
    · exact ⟨⊤,trivial,fun _ _ _ => e⟩
    obtain ⟨u,v,hu,hv,hi,hj,hd⟩ := t2_separation e
    refine ⟨⟨a g ⁻¹' u ∩ v,(hu.preimage (a g).continuous).inter hv⟩,⟨hi,hj⟩,?_⟩
    intro y hy he
    exact (Set.disjoint_left.mp hd hy.1 he.2).elim
  choose V hV hv using h
  exact ⟨⟨⋂ g, (V g : Set B),isOpen_iInter_of_finite fun g => (V g).isOpen⟩,
    mem_iInter.mpr hV,fun g y hy he => hv g y (mem_iInter.mp hy g) (mem_iInter.mp he g)⟩

lemma factor {A : Type} [TopologicalSpace A] (f : A → B) (g : A → Q)
    (hf : Continuous f) (ho : IsOpenMap f) (hg : Continuous g) (hp : IsOpenMap g)
    (eq : ∀ x y, f x = f y ↔ g x = g y) :
    ∃ d : range f → Q, IsOpenEmbedding d ∧ ∀ x, d ⟨f x,mem_range_self _⟩ = g x := by
  let d : range f → Q := fun x => g x.property.choose
  have he (x : A) : d ⟨f x,mem_range_self _⟩ = g x :=
    (eq _ _).mp (show f (mem_range_self (f := f) x).choose = f x from
      (mem_range_self (f := f) x).choose_spec)
  refine ⟨d,IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_,he⟩
  · rw [continuous_def]
    intro s hs
    have e : d ⁻¹' s = Subtype.val ⁻¹' (f '' (g ⁻¹' s)) := by
      ext x
      obtain ⟨x,y,rfl⟩ := x
      rw [mem_preimage,he]
      exact ⟨fun h => ⟨y,h,rfl⟩,fun ⟨z,h,hz⟩ => (eq _ _).mp hz ▸ (show g z ∈ s from h)⟩
    rw [e]
    exact (ho _ (hs.preimage hg)).preimage continuous_subtypeVal
  · rintro ⟨x,y,rfl⟩ ⟨u,v,rfl⟩ e
    rw [he,he] at e
    exact Subtype.ext ((eq _ _).mpr e)
  intro s hs
  have e : d '' s = g '' ((fun x => (⟨f x,mem_range_self x⟩ : range f)) ⁻¹' s) := by
    ext y
    constructor
    · rintro ⟨⟨_,x,rfl⟩,hx,rfl⟩
      exact ⟨x,hx,(he x).symm⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨_,hx,he x⟩
  rw [e]
  exact hp _ (hs.preimage (hf.subtype_mk _))

variable (O : Orbit G B Q) (n : J → ℕ) (view : J → P → L)

/-- Data in a basis at each orbit representative, before choosing any
neighbourhood. Stabilizer images are exactly the diagonal cyclic action. -/
structure Frames : Prop where
  hn : ∀ j, 2 ≤ n j
  emb : ∀ j, IsOpenEmbedding (view j)
  axis : ∀ j p, (blow (view j p)).val = 0 ↔ p.1 = 0
  distinct : Function.Injective (fun j => O.ρ (view j 0))
  stabilizer : ∀ j p q, (∃ g, O.a g (view j 0) = view j 0 ∧ O.a g (view j p) = view j q) ↔
    related (n j) p q

variable [Finite G] [Finite J] [T2Space B] (H : Frames O n view)

omit [Finite J] [T2Space B] in
include H in
lemma local_model (j : J) (V : Opens B) (hv : O.ρ (view j 0) ∈ V) :
    ∃ (U : Opens B) (d : U → Cyclic.Surface (n j)), (U : Set B) ⊆ V ∧
      IsOpenEmbedding d ∧ (∃ x : U, x.val = O.ρ (view j 0) ∧ (d x).val = 0) ∧
      (∀ y : U, O.q y.val = O.o ↔ (d y).val.1 = 0) ∧
      (∀ y : U, ∃ p, y.val = O.ρ (view j p) ∧ d y = project (n j) p) ∧
      (∀ᶠ p in 𝓝 (0 : P), ∃ x : U, x.val = O.ρ (view j p) ∧ d x = project (n j) p) := by
  obtain ⟨W,hw,ha⟩ := shrink (view j 0) O.a
  let A := view j ⁻¹' (W : Set L) ∩ (O.ρ ∘ view j) ⁻¹' (V : Set B)
  have hopen : IsOpen A := (W.isOpen.preimage (H.emb j).continuous).inter
    (V.isOpen.preimage (O.top.continuous.comp (H.emb j).continuous))
  have h0 : (0 : P) ∈ A := ⟨hw,hv⟩
  let f : A → B := fun p => O.ρ (view j p.val)
  let g : A → Cyclic.Surface (n j) := fun p => project (n j) p.val
  have hf : Continuous f := O.top.continuous.comp ((H.emb j).continuous.comp continuous_subtypeVal)
  have ho : IsOpenMap f := O.openMap.comp ((H.emb j).isOpenMap.comp hopen.isOpenMap_subtypeVal)
  have hg : Continuous g := (project _).continuous.comp continuous_subtypeVal
  have hp : IsOpenMap g := (project_open (H.hn j)).comp hopen.isOpenMap_subtypeVal
  have eq (x y : A) : f x = f y ↔ g x = g y := by
    change O.ρ (view j x.val) = O.ρ (view j y.val) ↔
      project (n j) x.val = project (n j) y.val
    rw [O.orbit,← fibres _ (H.hn j),← H.stabilizer]
    constructor
    · rintro ⟨k,h⟩
      exact ⟨k,ha k _ x.property.1 (by rw [h]; exact y.property.1),h⟩
    exact fun ⟨k,_,h⟩ => ⟨k,h⟩
  obtain ⟨d,hd,he⟩ := factor f g hf ho hg hp eq
  refine ⟨⟨range f,ho.isOpen_range⟩,d,?_,hd,⟨⟨_,mem_range_self (⟨0,h0⟩ : A)⟩,rfl,?_⟩,?_,?_,?_⟩
  · rintro _ ⟨x,rfl⟩; exact x.property.2
  · rw [he]
    change invariants (n j) 0 = 0
    simp [invariants,zero_pow (show n j ≠ 0 by have := H.hn j; omega)]
  · rintro ⟨_,p,rfl⟩
    rw [he]
    exact (O.zero (view j p.val)).trans ((H.axis j p.val).trans
      (pow_eq_zero_iff (show n j ≠ 0 by have := H.hn j; omega)).symm)
  · rintro ⟨_,p,rfl⟩
    exact ⟨p.val,rfl,he p⟩
  filter_upwards [hopen.mem_nhds h0] with x hx
  exact ⟨⟨_,mem_range_self (⟨x,hx⟩ : A)⟩,rfl,he _⟩

include H in
theorem corners :
    ∃ D : Insert.Corners B Q J, D.n = n ∧ D.o = O.o ∧ D.q = O.q ∧
      (D.U none : Set B) = (range (fun j => O.ρ (view j 0)))ᶜ ∧
      (∀ j (y : D.U (some j)), ∃ p, y.val = O.ρ (view j p) ∧ D.d j y = invariants (n j) p) ∧
      ∀ j, ∀ᶠ p in 𝓝 (0 : P), ∃ x : D.U (some j),
        x.val = O.ρ (view j p) ∧ D.d j x = invariants (n j) p := by
  let center : J → B := fun j => O.ρ (view j 0)
  obtain ⟨V,hV,dis⟩ := separate center H.distinct
  choose U d sub emb origin axis allp near using
    fun j => local_model O n view H j (V j) (hV j)
  let R : Opens B := ⟨(range center)ᶜ,(finite_range center).isClosed.isOpen_compl⟩
  let C : Option J → Opens B := fun i => Option.elim i R U
  have hc : IsOpenCover C := by
    refine IsOpenCover.mk ?_
    ext x
    change x ∈ iSup C ↔ x ∈ (⊤ : Opens B)
    rw [Opens.mem_iSup]
    refine iff_of_true ?_ trivial
    by_cases h : x ∈ range center
    · obtain ⟨j,rfl⟩ := h
      obtain ⟨z,e,_⟩ := origin j
      exact ⟨some j,show center j ∈ U j by rw [show center j = z.val from e.symm]; exact z.property⟩
    exact ⟨none,h⟩
  have sep (i j : J) (ne : i ≠ j) : Disjoint (U i : Set B) (U j : Set B) :=
    (dis i j ne).mono (sub i) (sub j)
  have he (j : J) (x : U j) : x.val ∈ R ↔ (d j x).val ≠ 0 := by
    obtain ⟨z,hz,ho⟩ := origin j
    constructor
    · intro hr h
      have ex := (emb j).injective (show d j x = d j z from Subtype.ext (h.trans ho.symm))
      exact hr ⟨j,hz.symm.trans (congrArg Subtype.val ex.symm)⟩
    intro h
    rintro ⟨l,hl⟩
    by_cases e : l = j
    · subst l
      have hx : x = z := Subtype.ext (hl.symm.trans hz.symm)
      exact h (by rw [hx,ho])
    obtain ⟨u,eu,_⟩ := origin l
    exact Set.disjoint_left.mp (sep l j e)
      (show x.val ∈ U l by rw [← hl,show center l = u.val from eu.symm]; exact u.property)
      x.property
  have hn (j : J) : ∃ W : Opens Triple, ∀ z ∈ Y (n j),
      proj (n j) z ∈ range (fun x => (d j x).val) ↔ proj (n j) z ∈ W := by
    obtain ⟨s,hs,eq⟩ := isOpen_induced_iff.mp (emb j).isOpen_range
    refine ⟨⟨s,hs⟩,?_⟩
    intro z hz
    let a : Cyclic.Surface (n j) := ⟨_,Atlas.equation hz⟩
    change _ ↔ a ∈ Subtype.val ⁻¹' s
    rw [eq]
    exact ⟨fun ⟨x,hx⟩ => ⟨x,Subtype.ext hx⟩,
      fun ⟨x,hx⟩ => ⟨x,congrArg Subtype.val hx⟩⟩
  let D : Insert.Corners B Q J := {
    q := O.q
    o := O.o
    proper := O.proper
    onto := O.onto
    single := O.single
    n := n
    hn := H.hn
    U := C
    cover := hc
    sep := sep
    d := fun j x => (d j x).val
    chart := fun j => IsEmbedding.subtypeVal.comp (emb j).isEmbedding
    neighborhood := hn
    corner := fun j => (origin j).imp fun _ h => h.2
    equation := fun j x => (d j x).property
    regular := he
    axis := axis }
  refine ⟨D,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro j y
    obtain ⟨p,hp,e⟩ := allp j y
    exact ⟨p,hp,congrArg Subtype.val e⟩
  intro j
  filter_upwards [near j] with p hp
  obtain ⟨x,hx,e⟩ := hp
  exact ⟨x,hx,congrArg Subtype.val e⟩

end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Neighborhoods

