import Mathlib

namespace Arche.Lessons.Coverings.Universal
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
/-- top.coverings.universal.proof, Step 1. Recenter before intersecting. -/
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
lemma partitionCover {E : Type u} [TopologicalSpace E] {p : E → X}
    (cp : Continuous p) (op : IsOpenMap p) (o : IsOpen U) (m : x ∈ U)
    (F : Set (Set E)) (ne : F.Nonempty)
    (chartsOpen : ∀ S ∈ F, IsOpen S) (inj : ∀ S ∈ F, InjOn p S)
    (sur : ∀ S ∈ F, SurjOn p S U)
    (same : ∀ S ∈ F, ∀ T ∈ F, ∀ a ∈ S, a ∈ T → S = T)
    (all : ∀ a, p a ∈ U → ∃ S ∈ F, a ∈ S) :
    ∃ (J : Type u) (_ : TopologicalSpace J), DiscreteTopology J ∧
      ∃ t : Bundle.Trivialization J p, t.baseSet = U := by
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
  exact ⟨F,inferInstance,inferInstance,t,rfl⟩

include h in
/-- top.coverings.universal.proof, Step 2. Use all distinct sheets over a good open. -/
theorem everyGood [PathConnectedSpace X] (x : X) (u : Good U) :
    ∃ (J : Type u) (_ : TopologicalSpace J), DiscreteTopology J ∧
      ∃ t : Bundle.Trivialization J (@Pt.stop X _ x), t.baseSet = U := by
  obtain ⟨y,m⟩ := u.2.1.nonempty
  let a : Pt x := ⟨y,.mk (PathConnectedSpace.somePath x y)⟩
  refine partitionCover (continuousStop h x) (openStop h x) u.1 m
    {S | ∃ b : Pt x, b.stop ∈ U ∧ S = sheet U b} ⟨_,a,m,rfl⟩ ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨b,n,rfl⟩
    exact (basis h x).isOpen ⟨U,u,b,n,rfl⟩
  · rintro _ ⟨b,_,rfl⟩
    exact mono u b
  · rintro _ ⟨b,n,rfl⟩
    exact onto u n
  · rintro _ ⟨b,_,rfl⟩ _ ⟨c,_,rfl⟩ d db dc
    exact (recenter db).symm.trans (recenter dc)
  · exact fun b n => ⟨_,⟨b,n,rfl⟩,center n⟩

include h in
/-- top.coverings.universal.proof, Step 2. Choose a good neighbourhood at each point. -/
theorem covering [PathConnectedSpace X] (x : X) : IsCoveringMap (@Pt.stop X _ x) := by
  intro y
  obtain ⟨U,u,m,_⟩ := refineGood h (mem_univ y) isOpen_univ
  obtain ⟨J,tJ,d,t,e⟩ := everyGood h x u
  exact (IsEvenlyCovered.of_trivialization (t := t) (x := y)
    (by rw [e]; exact m)).to_isEvenlyCovered_preimage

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

include h in
/-- top.coverings.universal.proof, Step 3. Lift the projected loop and its contraction. -/
theorem simple [PathConnectedSpace X] (x : X) : SimplyConnectedSpace (Pt x) := by
  have cov := covering h x
  have atBase (α : Path (origin x) (origin x)) : α.Homotopic (.refl _) := by
    let γ : Path x x := α.map cov.continuous
    obtain ⟨β,l⟩ := initial h γ
    have e := cov.eq_of_comp_eq α.continuous β.continuous l.symm 0
      (α.source.trans β.source.symm)
    have last : Pt.mk x (.mk γ) = origin x := β.target.symm.trans ((congrFun e 1).symm.trans α.target)
    have eq : mk γ = mk (Path.refl x) := by simpa [origin] using last
    exact (cov.homotopicRel_iff_comp (f₀ := α.toContinuousMap)
      (f₁ := (Path.refl (origin x)).toContinuousMap) (S := {0,1})
      ⟨0,.inl rfl,α.source⟩).mpr (Path.Homotopic.Quotient.eq.mp eq)
  have pc := connected h x
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨pc,fun a α => ?_⟩
  let δ := PathConnectedSpace.somePath (origin x) a
  have e := Path.Homotopic.Quotient.eq.mpr (atBase ((δ.trans α).trans δ.symm))
  have r := congrArg (fun q => (mk δ.symm).trans (q.trans (mk δ))) e
  apply Path.Homotopic.Quotient.eq.mp
  simp [trans_assoc] at r
  simpa [← trans_assoc] using r

omit [LocallyPathConnectedSpace X] in
/-- top.coverings.universal.proof, Step 4. Contract in the total space and project. -/
theorem converse [PathConnectedSpace X] {E : Type*} [TopologicalSpace E]
    [SimplyConnectedSpace E] {p : E → X} (hp : IsCoveringMap p) : Semi X := by
  intro x
  obtain ⟨e⟩ := (inferInstance : Nonempty E)
  let d := hp.monodromy (.mk (PathConnectedSpace.somePath (p e) x)) ⟨e,rfl⟩
  obtain ⟨f,m,eq⟩ := hp.isLocalHomeomorph d.val
  have n : x ∈ f.target := by rw [← show p d.val = x from d.property,congrFun eq d.val]; exact f.map_source m
  refine ⟨f.target,f.open_target.mem_nhds n,?_⟩
  intro y γ r
  let δ := γ.map' (f.continuousOn_symm.mono r)
  have hc := (SimplyConnectedSpace.paths_homotopic δ (.refl _)).map (⟨p,hp.continuous⟩ : C(E,X))
  have aux {z : X} (β : Path z z) (l : ∀ t, β t = γ t)
      (c : β.Homotopic (.refl z)) : γ.Homotopic (.refl y) := by
    have ezy := β.source.symm.trans ((l 0).trans γ.source)
    subst z
    rwa [show β = γ from by ext t; exact l t] at c
  apply aux (δ.map hp.continuous) _ hc
  intro t
  change p (f.symm (γ t)) = γ t
  rw [eq,f.right_inv (r (mem_range_self t))]

/-- top.coverings.universal.proof. The endpoint construction and the converse. -/
theorem universal [PathConnectedSpace X] :
    Semi X ↔ ∃ (E : Type u) (_ : TopologicalSpace E), SimplyConnectedSpace E ∧
      ∃ p : E → X, IsCoveringMap p ∧ Function.Surjective p := by
  constructor
  · intro hs
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    exact ⟨Pt x,inferInstance,simple hs x,@Pt.stop X _ x,covering hs x,
      fun y => ⟨⟨y,.mk (PathConnectedSpace.somePath x y)⟩,rfl⟩⟩
  · rintro ⟨E,t,s,p,hp,_⟩
    exact converse hp

end
end Arche.Lessons.Coverings.Universal
