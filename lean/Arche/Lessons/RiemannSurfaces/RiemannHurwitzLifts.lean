import Arche.Lessons.RiemannSurfaces.RiemannHurwitzTriangles

/-! The preimages of the triangles divide the space above into triangles: step 1 of
`geo.riemann-surfaces.riemann-hurwitz.proof`. -/

namespace Arche.Lessons.RiemannSurfaces.RiemannHurwitzLifts
noncomputable section
open Set Filter Topology
open RiemannHurwitzTriangles
universe u v
set_option linter.unusedSectionVars false

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
  [CompactSpace X] {f : X → Y}

/-- A lift of a triangle without corners has a limit at each corner: the image of the triangle
near the corner is connected and close to a finite fibre, so close to one point. -/
lemma limit (cf : Continuous f) (fin : ∀ y, (f ⁻¹' {y}).Finite) {γ : Tri → Y} (cγ : Continuous γ)
    {g : Open → X} (cg : Continuous g) (hg : ∀ x, f (g x) = γ x) (c : Tri) :
    ∃ a, Tendsto g (comap Subtype.val (𝓝 c)) (𝓝 a) := by
  have nb : (comap (Subtype.val : Open → Tri) (𝓝 c)).NeBot :=
    IsDenseInducing.comap_nhds_neBot ⟨.subtypeVal, open_dense.denseRange_subtypeVal⟩ c
  have pt : Tendsto (f ∘ g) (comap Subtype.val (𝓝 c)) (𝓝 (γ c)) := by
    rw [show f ∘ g = γ ∘ Subtype.val from funext hg]
    exact cγ.continuousAt.tendsto.comp tendsto_comap
  have lies_over (L : Filter Open) [L.NeBot] (hL : L ≤ comap Subtype.val (𝓝 c)) (b : X)
      (hb : ClusterPt b (map g L)) : f b = γ c := by
    have := hb.map cf.continuousAt (tendsto_map (x := map g L))
    rw [map_map] at this
    exact (eq_of_nhds_neBot (this.mono (pt.mono_left hL)).neBot)
  obtain ⟨a, ha⟩ := exists_clusterPt_of_compactSpace (map g (comap Subtype.val (𝓝 c)))
  refine ⟨a, ?_⟩
  intro U₀ hU₀
  obtain ⟨U₁, W, oU₁, oW, aU₁, PW, dis⟩ := SeparatedNhds.of_isCompact_isCompact
    (isCompact_singleton (x := a)) ((fin (γ c)).sdiff (t := {a})).isCompact (by simp)
  let U := U₁ ∩ interior U₀
  have oU : IsOpen U := oU₁.inter isOpen_interior
  have aU : a ∈ U := ⟨aU₁ rfl, mem_interior_iff_mem_nhds.mpr hU₀⟩
  have ev : ∀ᶠ e in comap Subtype.val (𝓝 c), g e ∈ U ∪ W := by
    by_contra hn
    have : (comap Subtype.val (𝓝 c) ⊓ 𝓟 {e | ¬ g e ∈ U ∪ W}).NeBot :=
      frequently_iff_neBot.mp (not_eventually.mp hn)
    obtain ⟨b, hb⟩ := exists_clusterPt_of_compactSpace
      (map g (comap Subtype.val (𝓝 c) ⊓ 𝓟 {e | ¬ g e ∈ U ∪ W}))
    have hb1 := lies_over _ inf_le_left b hb
    have hb2 : b ∈ (U ∪ W)ᶜ := by
      refine (oU.union oW).isClosed_compl.closure_subset
        (mem_closure_iff_clusterPt.mpr (hb.mono ?_))
      rw [le_principal_iff, mem_map]
      exact mem_inf_of_right (fun e he => he)
    by_cases e : b = a
    · exact hb2 (.inl (e ▸ aU))
    · exact hb2 (.inr (PW ⟨hb1, e⟩))
  obtain ⟨N, hN, sN⟩ := mem_comap.mp ev
  obtain ⟨M, hM, sM, cM⟩ := small_connected hN
  have cc : IsPreconnected ((Subtype.val : Open → Tri) ⁻¹' M) := by
    rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe, inter_comm]
    exact cM
  have pre := cc.image g cg.continuousOn
  have sub : g '' (Subtype.val ⁻¹' M) ⊆ U ∪ W := by
    rintro _ ⟨e, he, rfl⟩
    exact sN (sM he)
  have meets : (g '' (Subtype.val ⁻¹' M) ∩ U).Nonempty := by
    rw [inter_comm]
    exact clusterPt_iff_nonempty.mp ha (oU.mem_nhds aU) (image_mem_map (preimage_mem_comap hM))
  have := pre.subset_left_of_subset_union oU oW (dis.mono_left inter_subset_left) sub meets
  exact mem_map.mpr (mem_of_superset (preimage_mem_comap hM) fun e he =>
    (interior_subset (s := U₀) (this ⟨e, he, rfl⟩).2 : g e ∈ U₀))

variable (𝒯 : Triangulation Y)

/-- `f` is a covering with `d` sheets outside the vertices. -/
structure Branched (f : X → Y) (d : ℕ) : Prop where
  cont : Continuous f
  opn : IsOpenMap f
  fin : ∀ y, (f ⁻¹' {y}).Finite
  cov : IsCoveringMap (𝒯.vertsᶜ.restrictPreimage f)
  card : ∀ y ∉ 𝒯.verts, (f ⁻¹' {y}).ncard = d

variable {𝒯} {d : ℕ} (B : Branched 𝒯 f d)

lemma not_vert {t : 𝒯.T} {x : Tri} (h : (supp x).card ≠ 1) : 𝒯.φ t x ∉ 𝒯.verts := by
  rintro ⟨t', x', h', e⟩
  exact h ((𝒯.meet _ _ _ _ e).1 ▸ h')

lemma vert_iff {t : 𝒯.T} {x : Tri} : 𝒯.φ t x ∈ 𝒯.verts ↔ (supp x).card = 1 :=
  ⟨fun h => by by_contra hn; exact not_vert hn h, fun h => ⟨t, x, h, rfl⟩⟩

include B

/-- Two lifts of a map from a connected space that agree at one point are equal. -/
lemma unique {A : Type*} [TopologicalSpace A] [PreconnectedSpace A] {g h : A → X}
    (cg : Continuous g) (ch : Continuous h) (e : ∀ a, f (g a) = f (h a))
    (off : ∀ a, f (g a) ∉ 𝒯.verts) {a : A} (ha : g a = h a) : g = h := by
  let g' : A → ↥(f ⁻¹' 𝒯.vertsᶜ) := fun a => ⟨g a, off a⟩
  let h' : A → ↥(f ⁻¹' 𝒯.vertsᶜ) := fun a => ⟨h a, by rw [mem_preimage, ← e]; exact off a⟩
  have := B.cov.eq_of_comp_eq (g₁ := g') (g₂ := h') (cg.subtype_mk _) (ch.subtype_mk _)
    (funext fun a => Subtype.ext (e a)) a (Subtype.ext ha)
  exact funext fun a => congrArg Subtype.val (congrFun this a)

/-- A triangle lifts through each point over a point that is not a vertex. -/
lemma exists_lift (t : 𝒯.T) {z : Tri} (hz : z ∈ Open) {p : X} (hp : f p = 𝒯.φ t z) :
    ∃ ψ : Tri → X, Continuous ψ ∧ (∀ x, f (ψ x) = 𝒯.φ t x) ∧ ψ z = p := by
  let γ : C(Open, ↥𝒯.vertsᶜ) := ⟨fun x => ⟨𝒯.φ t x, not_vert x.2⟩,
    ((𝒯.cont t).comp continuous_subtypeVal).subtype_mk _⟩
  obtain ⟨G, ⟨G0, G1⟩, -⟩ := B.cov.existsUnique_continuousMap_lifts γ ⟨z, hz⟩
    ⟨p, by rw [mem_preimage, hp]; exact not_vert hz⟩ (Subtype.ext hp)
  let g : Open → X := fun x => (G x).1
  have cg : Continuous g := continuous_subtypeVal.comp G.continuous
  have hg (x) : f (g x) = 𝒯.φ t x := congrArg Subtype.val (congrFun G1 x)
  have di : IsDenseInducing (Subtype.val : Open → Tri) := ⟨.subtypeVal, open_dense.denseRange_subtypeVal⟩
  have cψ := di.continuous_extend (limit B.cont B.fin (𝒯.cont t) cg hg)
  have eψ (x : Open) : di.extend g x = g x := di.extend_eq cg x
  refine ⟨di.extend g, cψ, congrFun (open_dense.denseRange_subtypeVal.equalizer (B.cont.comp cψ) (𝒯.cont t)
    (funext fun x => ?_)), ?_⟩
  · simp only [Function.comp, eψ, hg]
  · rw [show di.extend g z = _ from eψ ⟨z, hz⟩]; exact congrArg Subtype.val G0

/-- Open faces of lifted triangles with a common point are equal. -/
lemma faces {t t' : 𝒯.T} {ψ ψ' : Tri → X} (cψ : Continuous ψ) (hψ : ∀ x, f (ψ x) = 𝒯.φ t x)
    (cψ' : Continuous ψ') (hψ' : ∀ x, f (ψ' x) = 𝒯.φ t' x) {z z' : Tri} (e : ψ z = ψ' z') :
    ψ '' face (supp z) ⊆ ψ' '' face (supp z') := by
  have e0 : 𝒯.φ t z = 𝒯.φ t' z' := by rw [← hψ, ← hψ', e]
  obtain ⟨c, h⟩ := 𝒯.meet _ _ _ _ e0
  by_cases h1 : (supp z).card = 1
  · rintro _ ⟨w, hw, rfl⟩
    rw [face_one h1 (show supp w = supp z from hw).symm] at e
    exact ⟨z', rfl, e.symm⟩
  · -- the change of coordinates on the common face
    have mem (w : face (supp z)) : ∃ w' ∈ face (supp z'), 𝒯.φ t' w' = 𝒯.φ t w :=
      (h ▸ mem_image_of_mem _ w.2 : 𝒯.φ t w ∈ 𝒯.φ t' '' face (supp z'))
    choose θ hθ eθ using mem
    have cθ : Continuous θ := by
      have em : IsEmbedding (𝒯.φ t') := ((𝒯.cont t').isClosedEmbedding (𝒯.inj t')).isEmbedding
      rw [em.isInducing.continuous_iff, show 𝒯.φ t' ∘ θ = fun w : face (supp z) => 𝒯.φ t w from funext eθ]
      exact (𝒯.cont t).comp continuous_subtypeVal
    have : PreconnectedSpace (face (supp z)) :=
      Subtype.preconnectedSpace (face_connected (supp z))
    have k := unique B (g := fun w : face (supp z) => ψ w) (h := fun w => ψ' (θ w))
      (cψ.comp continuous_subtypeVal) (cψ'.comp cθ) (fun w => by rw [hψ, hψ', eθ])
      (fun w => by rw [hψ]; exact not_vert (by rw [show supp w.1 = supp z from w.2]; exact h1))
      (a := ⟨z, rfl⟩) (by
        have : θ ⟨z, rfl⟩ = z' := 𝒯.inj t' ((eθ _).trans e0)
        simp only [this, e])
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨θ ⟨w, hw⟩, hθ _, (congrFun k ⟨w, hw⟩).symm⟩

/-- Step 1: the preimages of the triangles divide `X` into triangles, `d` over each triangle, and
the preimage of a triangle is the union of the triangles over it. -/
theorem lifts : ∃ (𝒯' : Triangulation X) (π : 𝒯'.T → 𝒯.T), (∀ t x, f (𝒯'.φ t x) = 𝒯.φ (π t) x) ∧
    (∀ t, Nat.card (π ⁻¹' {t}) = d) ∧ ∀ t, f ⁻¹' (range (𝒯.φ t)) = ⋃ t' ∈ π ⁻¹' {t}, range (𝒯'.φ t') := by
  have mid_off (t : 𝒯.T) : 𝒯.φ t mid ∉ 𝒯.verts := not_vert mid_open
  have idx (t : 𝒯.T) : Nonempty (Fin d ≃ ↥(f ⁻¹' {𝒯.φ t mid})) := by
    have := (B.fin (𝒯.φ t mid)).to_subtype
    exact ⟨(Finite.equivFinOfCardEq ((Nat.card_coe_set_eq _).trans (B.card _ (mid_off t)))).symm⟩
  let e (t : 𝒯.T) := (idx t).some
  choose ψ cψ hψ mψ using fun s : 𝒯.T × Fin d => exists_lift B s.1 mid_open (e s.1 s.2).2
  -- the triangles over `t` fill the preimage of `t`
  have fill (t : 𝒯.T) (x : X) (z : Tri) (h : f x = 𝒯.φ t z) :
      ∃ i, x ∈ range (ψ (t, i)) := by
    have gen (x : X) (z : Tri) (hz : z ∈ Open) (h : f x = 𝒯.φ t z) :
        ∃ i, x ∈ range (ψ (t, i)) := by
      obtain ⟨g, cg, hg, gz⟩ := exists_lift B t hz h
      refine ⟨(e t).symm ⟨g mid, hg mid⟩, z, ?_⟩
      have := unique B (A := Open) (g := fun w => ψ (t, (e t).symm ⟨g mid, hg mid⟩) w)
        (h := fun w => g w) ((cψ _).comp continuous_subtypeVal) (cg.comp continuous_subtypeVal)
        (fun w => by rw [hψ, hg]) (fun w => by rw [hψ]; exact not_vert w.2) (a := ⟨mid, mid_open⟩)
        (by simp only [mψ, Equiv.apply_symm_apply])
      exact (congrFun this ⟨z, hz⟩).trans gz
    have cl : IsClosed (⋃ i, range (ψ (t, i))) :=
      isClosed_iUnion_of_finite fun i => (isCompact_range (cψ _)).isClosed
    rw [← mem_iUnion, ← cl.closure_eq, mem_closure_iff_nhds]
    intro N hN
    have n := (𝒯.cont t).continuousAt.preimage_mem_nhds (x := z) (h ▸ B.opn.image_mem_nhds hN)
    obtain ⟨w, ⟨x', hx', e'⟩, hw⟩ := mem_closure_iff_nhds.mp (open_dense z) _ n
    exact ⟨x', hx', mem_iUnion.mpr (gen x' w hw e')⟩
  have := 𝒯.finite
  refine ⟨⟨𝒯.T × Fin d, inferInstance, ψ, cψ, fun s x y h => 𝒯.inj s.1 (by rw [← hψ, h, hψ]),
    fun x => ?_, fun s s' x x' h => ⟨?_, ?_⟩, fun s s' x x' h hx => ?_⟩, Prod.fst, hψ, fun t => ?_,
    fun t => ?_⟩
  · obtain ⟨t, z, h⟩ := 𝒯.cover (f x)
    obtain ⟨i, w, hw⟩ := fill t x z h.symm
    exact ⟨_, w, hw⟩
  · exact (𝒯.meet _ _ _ _ (by rw [← hψ, h, hψ] : 𝒯.φ s.1 x = 𝒯.φ s'.1 x')).1
  · exact (faces B (cψ _) (hψ _) (cψ _) (hψ _) h).antisymm
      (faces B (cψ _) (hψ _) (cψ _) (hψ _) h.symm)
  · have e0 : 𝒯.φ s.1 x = 𝒯.φ s'.1 x' := by rw [← hψ, h, hψ]
    obtain ⟨t, i⟩ := s
    obtain ⟨t', i'⟩ := s'
    obtain rfl : t = t' := 𝒯.distinct _ _ _ _ e0 hx
    obtain rfl := 𝒯.inj _ e0
    have := unique B (A := Open) (g := fun w => ψ (t, i) w) (h := fun w => ψ (t, i') w)
      ((cψ _).comp continuous_subtypeVal) ((cψ _).comp continuous_subtypeVal)
      (fun w => by rw [hψ, hψ]) (fun w => by rw [hψ]; exact not_vert w.2)
      (a := ⟨x, by simp [Open, hx]⟩) h
    have := congrFun this ⟨mid, mid_open⟩
    simp only [mψ] at this
    exact congrArg _ ((e t).injective (Subtype.ext this))
  · rw [show Nat.card ((Prod.fst : 𝒯.T × Fin d → 𝒯.T) ⁻¹' {t}) = Nat.card (Fin d) from
      Nat.card_congr ⟨fun s => s.1.2, fun i => ⟨(t, i), rfl⟩, fun ⟨⟨t', i⟩, h⟩ => by
        obtain rfl : t' = t := h; rfl, fun _ => rfl⟩, Nat.card_fin]
  · ext x
    simp only [mem_preimage, mem_iUnion, mem_singleton_iff, exists_prop]
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨i, hi⟩ := fill t x z hz.symm
      exact ⟨(t, i), rfl, hi⟩
    · rintro ⟨s, rfl, z, rfl⟩
      exact ⟨z, (hψ s z).symm⟩

end
end Arche.Lessons.RiemannSurfaces.RiemannHurwitzLifts
