import Mathlib

namespace Arche.Lessons.Coverings.Classification
noncomputable section
open Set Topology Filter TopologicalSpace Path.Homotopic.Quotient
open scoped unitInterval
universe u
variable {X : Type u} [TopologicalSpace X] {x : X} {U V : Set X}

def Small (U : Set X) := ∀ {y : X} (γ : Path y y), range γ ⊆ U → γ.Homotopic (.refl y)
def Semi (X : Type*) [TopologicalSpace X] := ∀ y : X, ∃ U ∈ 𝓝 y, Small U
def Good (U : Set X) := IsOpen U ∧ IsPathConnected U ∧ Small U

lemma refineGood [LocallyPathConnectedSpace X] (h : Semi X) (hx : x ∈ U) (ho : IsOpen U) :
    ∃ V, Good V ∧ x ∈ V ∧ V ⊆ U := by
  obtain ⟨W,hw,hs⟩ := h x
  obtain ⟨A,ha,o,m⟩ := mem_nhds_iff.mp (inter_mem (ho.mem_nhds hx) hw)
  have sub := pathComponentIn_subset (F := A) (x := x)
  exact ⟨_, ⟨o.pathComponentIn x, isPathConnected_pathComponentIn m,
    fun γ r => hs γ (r.trans (sub.trans (ha.trans inter_subset_right)))⟩,
    mem_pathComponentIn_self m, sub.trans (ha.trans inter_subset_left)⟩

-- Repeat the universal path-space construction locally so this certificate needs only Mathlib.
structure Pt (x : X) where
  stop : X
  way : Path.Homotopic.Quotient x stop

def sheet (U : Set X) (a : Pt x) : Set (Pt x) :=
  {b | ∃ (y : X) (η : Path a.stop y), range η ⊆ U ∧ b = ⟨y,a.way.trans (.mk η)⟩}

variable {a b c : Pt x}
lemma center (ha : a.stop ∈ U) : a ∈ sheet U a :=
  ⟨_,.refl _,by simpa using ha,by simp⟩

lemma ends (hb : b ∈ sheet U a) : b.stop ∈ U := by
  obtain ⟨y,η,r,rfl⟩ := hb
  exact r ⟨1,η.target⟩

lemma back (hb : b ∈ sheet U a) : a ∈ sheet U b := by
  obtain ⟨y,η,r,rfl⟩ := hb
  exact ⟨_,η.symm, by simpa using r, by simp [trans_assoc]⟩

lemma extend (hb : b ∈ sheet U a) : sheet U b ⊆ sheet U a := by
  obtain ⟨y,η,r,rfl⟩ := hb
  rintro _ ⟨z,δ,s,rfl⟩
  exact ⟨_,η.trans δ, by rw [Path.trans_range]; exact union_subset r s,
    by simp [trans_assoc]⟩

lemma recenter (hb : b ∈ sheet U a) : sheet U b = sheet U a :=
  Subset.antisymm (extend hb) (extend (back hb))

lemma shrink (h : V ⊆ U) : sheet V a ⊆ sheet U a := by
  rintro _ ⟨y,η,r,rfl⟩
  exact ⟨_,η,r.trans h,rfl⟩

def charts (x : X) := {S : Set (Pt x) | ∃ U, Good U ∧ ∃ a, a.stop ∈ U ∧ S = sheet U a}
instance : TopologicalSpace (Pt x) := generateFrom (charts x)

variable [LocallyPathConnectedSpace X] (h : Semi X)
include h in
/-- Universal space. Recenter before intersecting. -/
theorem basis (x : X) : IsTopologicalBasis (charts x) := by
  refine ⟨?_,eq_univ_of_forall ?_,rfl⟩
  · rintro _ ⟨U,u,a,_,rfl⟩ _ ⟨V,v,b,_,rfl⟩ c ⟨ha,hb⟩
    obtain ⟨W,w,m,s⟩ := refineGood (U := U ∩ V) h ⟨ends ha,ends hb⟩ (u.1.inter v.1)
    rw [← recenter ha, ← recenter hb]
    exact ⟨_,⟨W,w,c,m,rfl⟩,center m,subset_inter (shrink (s.trans inter_subset_left))
      (shrink (s.trans inter_subset_right))⟩
  · intro a
    obtain ⟨W,w,m,_⟩ := refineGood h (mem_univ a.stop) isOpen_univ
    exact ⟨_,⟨W,w,a,m,rfl⟩,center m⟩

omit [LocallyPathConnectedSpace X] in
lemma onto (u : Good U) (m : a.stop ∈ U) : SurjOn Pt.stop (sheet U a) U := by
  intro y hy
  obtain ⟨η,r⟩ := u.2.1.joinedIn _ m _ hy
  exact ⟨_,⟨_,η,range_subset_iff.mpr r,rfl⟩,rfl⟩

omit [LocallyPathConnectedSpace X] in
lemma mono (u : Good U) (a : Pt x) : InjOn Pt.stop (sheet U a) := by
  rintro _ ⟨y,η,r,rfl⟩ _ ⟨z,δ,s,rfl⟩ (e : y = z)
  subst z
  have loop := u.2.2 (η.trans δ.symm) (by rw [Path.trans_range]; exact union_subset r (by simpa using s))
  have eq := congrArg (fun q => q.trans (mk δ)) (Path.Homotopic.Quotient.eq.mpr loop)
  simp [trans_assoc] at eq
  rw [eq]

include h in
lemma localSheet {S : Set (Pt x)} (o : IsOpen S) (m : a ∈ S) :
    ∃ U, Good U ∧ a.stop ∈ U ∧ sheet U a ⊆ S := by
  obtain ⟨_,⟨U,u,b,_,rfl⟩,ha,s⟩ := (basis h x).isOpen_iff.mp o a m
  exact ⟨U,u,ends ha,(extend ha).trans s⟩

include h in
lemma continuousStop (x : X) : Continuous (@Pt.stop X _ x) := by
  apply continuous_def.mpr
  intro U o
  apply (basis h x).isOpen_iff.mpr
  intro a m
  obtain ⟨W,w,n,s⟩ := refineGood h (show a.stop ∈ U from m) o
  exact ⟨_,⟨W,w,a,n,rfl⟩,center n,fun _ hb => s (ends hb)⟩

include h in
lemma openStop (x : X) : IsOpenMap (@Pt.stop X _ x) := by
  intro S o
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨a,m,rfl⟩
  obtain ⟨U,u,n,s⟩ := localSheet h o m
  exact mem_of_superset (u.1.mem_nhds n) ((onto u n).trans (image_mono s))

omit [LocallyPathConnectedSpace X] in
lemma partitionCover {E : Type*} [TopologicalSpace E] {p : E → X}
    (cp : Continuous p) (op : IsOpenMap p) (o : IsOpen U) (m : x ∈ U)
    (F : Set (Set E)) (ne : F.Nonempty)
    (chartsOpen : ∀ S ∈ F, IsOpen S) (inj : ∀ S ∈ F, InjOn p S)
    (sur : ∀ S ∈ F, SurjOn p S U)
    (same : ∀ S ∈ F, ∀ T ∈ F, ∀ a ∈ S, a ∈ T → S = T)
    (all : ∀ a, p a ∈ U → ∃ S ∈ F, a ∈ S) :
    IsEvenlyCovered p x (p ⁻¹' {x}) := by
  obtain ⟨S,hs⟩ := ne
  obtain ⟨a,_,_⟩ := sur S hs m
  let _ : Nonempty (X → E) := ⟨fun _ => a⟩
  let _ : Nonempty F := ⟨⟨S,hs⟩⟩
  let _ : TopologicalSpace F := ⊥
  let _ : DiscreteTopology F := ⟨rfl⟩
  have iffOpen (i : F) {W : Set X} (s : W ⊆ U) :
      IsOpen W ↔ IsOpen (p ⁻¹' W ∩ i.val) := by
    refine ⟨fun w => (w.preimage cp).inter (chartsOpen _ i.property),fun w => ?_⟩
    have e : p '' (p ⁻¹' W ∩ i.val) = W := by
      rw [image_preimage_inter]
      exact inter_eq_left.mpr (s.trans (sur _ i.property))
    exact e ▸ op _ w
  have pair : Pairwise (fun i j : F => Disjoint i.val j.val) :=
    fun i j hij => disjoint_left.mpr fun b bi bj =>
      hij (Subtype.ext (same _ i.property _ j.property b bi bj))
  have exhaust : p ⁻¹' U ⊆ ⋃ i : F, i.val := by
    intro b hb
    obtain ⟨T,t,n⟩ := all b hb
    exact mem_iUnion.mpr ⟨⟨T,t⟩,n⟩
  let t := IsOpen.trivializationDiscrete (f := p) (fun i : F => i.val) U o iffOpen
    (fun i => inj _ i.property) (fun i => sur _ i.property) pair exhaust
  exact (IsEvenlyCovered.of_trivialization (t := t) m).to_isEvenlyCovered_preimage

def origin (x : X) : Pt x := ⟨x,.refl x⟩

omit [LocallyPathConnectedSpace X] in
lemma packCast {y z : X} (q : Path.Homotopic.Quotient x y) (e : z = y) :
    (Pt.mk z (q.cast rfl e)) = ⟨y,q⟩ := by subst z; simp

include h in
lemma initial {y : X} (γ : Path x y) :
    ∃ α : Path (origin x) (Pt.mk y (.mk γ)), Pt.stop ∘ α = γ := by
  let L (t : I) := Pt.mk (γ t) ((mk (γ.subpath 0 t)).cast γ.source.symm rfl)
  have link (s t : I) : (L s).way.trans (mk (γ.subpath s t)) = (L t).way := by
    have aux {a b c d : X} (e : d = a) (q : Path.Homotopic.Quotient a b)
        (r : Path.Homotopic.Quotient b c) :
        (q.cast e rfl).trans r = (q.trans r).cast e rfl := by subst d; simp
    simp only [L,aux,Path.Homotopic.mk_subpath_trans_mk_subpath]
  have cont : Continuous L := by
    apply continuous_def.mpr
    intro S o
    apply isOpen_iff_mem_nhds.mpr
    intro s m
    obtain ⟨U,u,n,sub⟩ := localSheet h o (show L s ∈ S from m)
    have near : γ ⁻¹' U ∈ 𝓝 s := (u.1.preimage γ.continuous).mem_nhds n
    filter_upwards [tendsto_smallSets_iff.mp
      ((tendsto_const_nhds (x := s)).uIcc (tendsto_id (α := I) (x := 𝓝 s))) _ near] with t ht
    apply sub
    exact ⟨_,γ.subpath s t, by rw [Path.range_subpath]; exact image_subset_iff.mpr ht,
      by rw [link]⟩
  have start : L 0 = origin x := by
    have aux {z : X} (e : z = x) :
        Pt.mk z ((mk (Path.refl z)).cast e.symm rfl) = origin x := by subst z; simp [origin]
    simp only [L,Path.subpath_self]
    exact aux γ.source
  have finish : L 1 = Pt.mk y (.mk γ) := by
    simp only [L,Path.subpath_zero_one,mk_cast,Path.Homotopic.Quotient.cast_cast]
    exact packCast _ γ.target
  exact ⟨⟨⟨L,cont⟩,start,finish⟩,rfl⟩

include h in
lemma connected (x : X) : PathConnectedSpace (Pt x) := by
  have join (a : Pt x) : Joined (origin x) a := by
    obtain ⟨y,⟨γ⟩⟩ := a
    exact ⟨(initial h γ).choose⟩
  exact ⟨⟨origin x⟩,fun a b => (join a).symm.trans (join b)⟩

end
noncomputable section
open Set Topology Filter FundamentalGroup Path.Homotopic.Quotient
open scoped unitInterval
variable {X : Type u} [TopologicalSpace X] {x : X} (H : Subgroup (FundamentalGroup X x))

-- Prepending g realizes γ · reverse γ' = g. Mathlib multiplies in reverse traversal order.
def prepend (g : FundamentalGroup X x) (a : Pt x) : Pt x :=
  ⟨a.stop,g.toPath.trans a.way⟩

lemma prepend_mul (g k : FundamentalGroup X x) (a : Pt x) :
    prepend (k * g) a = prepend g (prepend k a) := by
  change Pt.mk _ ((g.toPath.trans k.toPath).trans a.way) = _
  rw [trans_assoc]
  rfl

def rel : Setoid (Pt x) where
  r a b := ∃ g ∈ H, a = prepend g b
  iseqv := by
    refine ⟨fun a => ⟨1,H.one_mem,?_⟩,?_,?_⟩
    · change a = Pt.mk _ ((Path.Homotopic.Quotient.refl x).trans a.way)
      simp
    · rintro a b ⟨g,m,rfl⟩
      refine ⟨g⁻¹,H.inv_mem m,?_⟩
      rw [← prepend_mul,mul_inv_cancel]
      change b = Pt.mk _ ((Path.Homotopic.Quotient.refl x).trans b.way)
      simp
    · rintro a b c ⟨g,m,rfl⟩ ⟨k,n,rfl⟩
      exact ⟨_,H.mul_mem n m,(prepend_mul g k c).symm⟩

abbrev q := Quotient.mk (rel H)
def proj : Quotient (rel H) → X := Quotient.lift Pt.stop (by rintro _ _ ⟨g,_,rfl⟩; rfl)

lemma difference {y : X} (a b : Path.Homotopic.Quotient x y) :
    q H ⟨y,a⟩ = q H ⟨y,b⟩ ↔ fromPath (a.trans b.symm) ∈ H := by
  constructor
  · intro e
    obtain ⟨g,m,r⟩ := Quotient.exact e
    have d : a = g.toPath.trans b := by simpa [prepend] using r
    rw [d,trans_assoc,trans_symm,trans_refl]
    exact m
  · intro m
    apply Quotient.sound
    refine ⟨_,m,?_⟩
    change Pt.mk _ a = Pt.mk _ ((a.trans b.symm).trans b)
    simp [trans_assoc]

variable {U : Set X} {a b : Pt x}
lemma sameImage (e : q H a = q H b) : q H '' sheet U a = q H '' sheet U b := by
  suffices ∀ c d, q H c = q H d → q H '' sheet U c ⊆ q H '' sheet U d from
    Subset.antisymm (this a b e) (this b a e.symm)
  intro c d eq
  obtain ⟨g,m,rfl⟩ := Quotient.exact eq
  rintro _ ⟨_,⟨y,η,r,rfl⟩,rfl⟩
  refine ⟨_,⟨_,η,r,rfl⟩,Eq.symm (Quotient.sound ⟨g,m,?_⟩)⟩
  simp [prepend,trans_assoc]

variable [LocallyPathConnectedSpace X] (h : Semi X)
include h in
lemma imageOpen (u : Good U) (a : Pt x) : IsOpen (q H '' sheet U a) := by
  change IsOpen (q H ⁻¹' (q H '' sheet U a))
  apply (basis h x).isOpen_iff.mpr
  rintro b ⟨c,m,e⟩
  have n : b.stop ∈ U := by
    have eq : c.stop = b.stop := congrArg (proj H) e
    exact eq ▸ ends m
  rw [← recenter m,sameImage H e]
  exact ⟨_,⟨U,u,b,n,rfl⟩,center n,subset_preimage_image _ _⟩

include h in
lemma quotientCover [PathConnectedSpace X] : IsCoveringMap (proj H) := by
  have cp : Continuous (proj H) := continuous_quot_lift _ (continuousStop h x)
  have op : IsOpenMap (proj H) := by
    intro S o
    have e : proj H '' S = Pt.stop '' (q H ⁻¹' S) := by
      ext y
      constructor
      · rintro ⟨⟨a⟩,m,rfl⟩
        exact ⟨a,m,rfl⟩
      · rintro ⟨a,m,rfl⟩
        exact ⟨_,m,rfl⟩
    rw [e]
    exact openStop h x _ (o.preimage continuous_quot_mk)
  intro y
  obtain ⟨U,u,m,_⟩ := refineGood h (mem_univ y) isOpen_univ
  let a : Pt x := ⟨y,.mk (PathConnectedSpace.somePath x y)⟩
  refine partitionCover cp op u.1 m
    {S | ∃ b : Pt x, b.stop ∈ U ∧ S = q H '' sheet U b} ⟨_,a,m,rfl⟩ ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨b,_,rfl⟩
    exact imageOpen H h u b
  · rintro _ ⟨b,_,rfl⟩ _ ⟨c,n,rfl⟩ _ ⟨d,k,rfl⟩ e
    exact congrArg (q H) (mono u b n k e)
  · rintro _ ⟨b,n,rfl⟩ z hz
    obtain ⟨c,k,rfl⟩ := onto u n hz
    exact ⟨_,⟨c,k,rfl⟩,rfl⟩
  · rintro _ ⟨b,_,rfl⟩ _ ⟨c,_,rfl⟩ _ ⟨d,k,rfl⟩ ⟨f,l,e⟩
    rw [← recenter k,← recenter l,sameImage H e]
  · rintro ⟨b⟩ n
    exact ⟨_,⟨b,n,rfl⟩,b,center n,rfl⟩

section Action
variable {E : Type*} [TopologicalSpace E] {p : E → X} (hp : IsCoveringMap p)
abbrev Fiber (p : E → X) (x : X) := ↥(p ⁻¹' {x})
abbrev induced (e : Fiber p x) : Subgroup (FundamentalGroup X x) :=
  (FundamentalGroup.mapOfEq (⟨p,hp.continuous⟩ : C(E,X)) (show p e.val = x from e.property)).range

-- The fibre-action result cited in the atom, with a possibly transported base point.
omit [LocallyPathConnectedSpace X] in
lemma fixed (e : Fiber p x) (g : FundamentalGroup X x) :
    g ∈ induced hp e ↔ hp.monodromyPerm x g e = e := by
  obtain ⟨e,he⟩ := e
  change p e = x at he
  subst x
  constructor
  · rintro ⟨a,rfl⟩
    rw [mapOfEq_apply]
    rw [cast_rfl_rfl]
    exact hp.monodromy_map a.toPath
  · obtain ⟨⟨γ⟩⟩ := g
    intro m
    let α : Path e e := ⟨hp.liftPath γ.toContinuousMap e γ.source,hp.liftPath_zero ..,congrArg Subtype.val m⟩
    refine ⟨fromPath (.mk α), ?_⟩
    rw [mapOfEq_apply]
    change fromPath (.mk (α.map hp.continuous)) = fromPath (.mk γ)
    have l : α.map hp.continuous = γ := by ext1; exact hp.liftPath_lifts γ.toContinuousMap e γ.source
    rw [l]

include h in
/-- top.coverings.classification.proof, Step 1. The distinguished lift closes exactly on H. -/
theorem realize [PathConnectedSpace X] :
    ∃ (E : Type u) (_ : TopologicalSpace E), PathConnectedSpace E ∧
      ∃ (p : E → X) (hp : IsCoveringMap p) (e : Fiber p x), induced hp e = H ∧
        Function.Surjective p := by
  have cov := quotientCover H h
  have pc := connected h x
  have sur : Function.Surjective (q H) := Quotient.mk_surjective
  let e : Fiber (proj H) x := ⟨q H (origin x),rfl⟩
  refine ⟨Quotient (rel H),inferInstance,sur.pathConnectedSpace continuous_quot_mk,
    proj H,cov,e,?_,fun y => ⟨q H ⟨y,.mk (PathConnectedSpace.somePath x y)⟩,rfl⟩⟩
  ext g
  rw [fixed,← Subtype.val_inj]
  obtain ⟨⟨γ⟩⟩ := g
  obtain ⟨α,l⟩ := initial h γ
  let β := α.map (show Continuous (q H) from continuous_quot_mk)
  have last := cov.monodromy_eq_apply_one (γ := γ) (e := e) (Γ := β.toContinuousMap) l β.source
  change (cov.monodromy (.mk γ) e).val = q H ⟨x,.refl x⟩ ↔ fromPath (.mk γ) ∈ H
  rw [last,show β.toContinuousMap 1 = q H ⟨x,.mk γ⟩ from β.target,difference]
  have r := trans_symm (Path.Homotopic.Quotient.refl x)
  rw [refl_trans] at r
  rw [r,trans_refl]

omit [LocallyPathConnectedSpace X] in
/-- top.coverings.classification.proof, Step 2. Prose gh is h * g, so ghg⁻¹ is g⁻¹ * h * g. -/
theorem changePoint (e : Fiber p x) (g k : FundamentalGroup X x) :
    k ∈ induced hp (hp.monodromyPerm x g e) ↔ g⁻¹ * k * g ∈ induced hp e := by
  rw [fixed,fixed,map_mul,map_mul,map_inv]
  simp [Equiv.symm_apply_eq]

omit [LocallyPathConnectedSpace X] in
include hp in
lemma transit [PathConnectedSpace E] (e d : Fiber p x) :
    ∃ g, hp.monodromyPerm x g e = d := by
  let α := PathConnectedSpace.somePath e.val d.val
  let γ : Path x x := (α.map hp.continuous).cast e.property.symm d.property.symm
  exact ⟨fromPath (.mk γ),Subtype.ext ((hp.monodromy_eq_apply_one (γ := γ) (e := e)
    (Γ := α.toContinuousMap) rfl α.source).trans α.target)⟩

include hp in
lemma localSpace : LocallyPathConnectedSpace E := by
  apply locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds.mpr
  intro a U o m
  obtain ⟨f,n,_⟩ := hp.isLocalHomeomorph a
  let V := f.target ∩ f.symm ⁻¹' U
  have v : V ∈ 𝓝 (f a) := inter_mem (f.open_target.mem_nhds (f.map_source n))
    ((f.continuousAt_symm (f.map_source n)).preimage_mem_nhds (o.mem_nhds (by simpa [f.left_inv n])))
  obtain ⟨W,⟨w,c⟩,s⟩ := (path_connected_basis _).mem_iff.mp v
  have j := c.image' (f.continuousOn_symm.mono (s.trans inter_subset_left))
  have sub := j.subset_pathComponentIn (F := U) ⟨_,mem_of_mem_nhds w,f.left_inv n⟩
    (image_subset_iff.mpr (s.trans inter_subset_right))
  filter_upwards [f.open_source.mem_nhds n,(f.continuousAt n).preimage_mem_nhds w] with b hb k
  exact sub ⟨_,k,f.left_inv hb⟩

variable {D : Type*} [TopologicalSpace D] {r : D → X} (hr : IsCoveringMap r)

omit [LocallyPathConnectedSpace X] in
lemma transport (e : Fiber p x) (d : Fiber r x) (F : C(E,D))
    (base : F e.val = d.val) (commutes : r ∘ F = p) : induced hp e ≤ induced hr d := by
  obtain ⟨a,ha⟩ := e
  obtain ⟨b,hb⟩ := d
  change F a = b at base
  subst b
  subst p
  rintro _ ⟨g,rfl⟩
  refine ⟨FundamentalGroup.map F a g,?_⟩
  obtain ⟨⟨γ⟩⟩ := g
  rw [mapOfEq_apply,mapOfEq_apply]
  rfl

lemma lift [PathConnectedSpace E] (e : Fiber p x) (d : Fiber r x)
    (le : induced hp e ≤ induced hr d) :
    ∃ F : C(E,D), F e.val = d.val ∧ r ∘ F = p := by
  have lp := localSpace hp
  obtain ⟨a,ha⟩ := e
  change p a = x at ha
  subst x
  apply ExistsUnique.exists
  apply hr.existsUnique_continuousMap_lifts_of_range_le
    (f := ⟨p,hp.continuous⟩) (show r d.val = p a from d.property)
  rintro _ ⟨g,rfl⟩
  apply le
  refine ⟨g,?_⟩
  rw [mapOfEq_apply,cast_rfl_rfl]
  rfl

/-- top.coverings.classification.proof, Step 3. Move the second point and lift both ways. -/
theorem classify [PathConnectedSpace E] [PathConnectedSpace D]
    (e : Fiber p x) (d : Fiber r x) :
    (∃ F : E ≃ₜ D, r ∘ F = p) ↔
      ∃ g : FundamentalGroup X x, ∀ k, k ∈ induced hp e ↔ g⁻¹ * k * g ∈ induced hr d := by
  constructor
  · rintro ⟨F,l⟩
    let b : Fiber r x := ⟨F e.val,(congrFun l e.val).trans e.property⟩
    have rev : p ∘ F.symm = r := by rw [← l]; ext; simp
    have eq := le_antisymm (transport hp hr e b ⟨F,F.continuous⟩ rfl l)
      (transport hr hp b e ⟨F.symm,F.symm.continuous⟩ (F.symm_apply_apply _) rev)
    obtain ⟨g,m⟩ := transit hr d b
    exact ⟨g,fun k => by rw [eq,← m,changePoint]⟩
  · rintro ⟨g,hg⟩
    let b := hr.monodromyPerm x g d
    have eq : induced hp e = induced hr b := by
      ext k
      exact (hg k).trans (changePoint hr d g k).symm
    obtain ⟨F,f,l⟩ := lift hp hr e b eq.le
    obtain ⟨G,j,t⟩ := lift hr hp b e eq.ge
    have left := hp.eq_of_comp_eq (G.continuous.comp F.continuous) continuous_id
      (by rw [← Function.comp_assoc,t,l,Function.comp_id]) e.val (by simp [f,j])
    have right := hr.eq_of_comp_eq (F.continuous.comp G.continuous) continuous_id
      (by rw [← Function.comp_assoc,l,t,Function.comp_id]) b.val (by simp [j,f])
    exact ⟨⟨⟨F,G,congrFun left,congrFun right⟩,F.continuous,G.continuous⟩,l⟩

end Action

include h in
/-- top.coverings.classification.proof, both parts. The conjugacy test is pointwise
membership in the conjugate subgroup, with multiplication in Mathlib order. -/
theorem classification [PathConnectedSpace X] (x : X) :
    (∀ K : Subgroup (FundamentalGroup X x),
      ∃ (E : Type u) (_ : TopologicalSpace E), PathConnectedSpace E ∧
        ∃ (p : E → X) (hp : IsCoveringMap p) (e : Fiber p x), induced hp e = K ∧
          Function.Surjective p) ∧
    (∀ {E D : Type*} [TopologicalSpace E] [TopologicalSpace D]
      [PathConnectedSpace E] [PathConnectedSpace D] {p : E → X} {r : D → X}
      (hp : IsCoveringMap p) (hr : IsCoveringMap r) (e : Fiber p x) (d : Fiber r x),
      (∃ F : E ≃ₜ D, r ∘ F = p) ↔
        ∃ g : FundamentalGroup X x, ∀ k, k ∈ induced hp e ↔ g⁻¹ * k * g ∈ induced hr d) :=
  ⟨fun K => realize K h, fun hp hr e d => classify hp hr e d⟩

end
end Arche.Lessons.Coverings.Classification
