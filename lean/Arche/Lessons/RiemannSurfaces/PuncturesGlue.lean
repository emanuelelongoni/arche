import Arche.Lessons.RiemannSurfaces.PuncturesDisc

/-! Adding the missing centre to embedded punctured discs, step 2 of
`geo.riemann-surfaces.punctures.proof`. -/

namespace Arche.Lessons.RiemannSurfaces.PuncturesGlue
noncomputable section
open Set Topology Arche.Lessons.RiemannSurfaces.PuncturesDisc

/-- The unit disc. -/
abbrev Disc := {z : ℂ // ‖z‖ < 1}

/-- The punctured disc in the disc. -/
def inc (u : DS) : Disc := ⟨u.1, u.2.2⟩

lemma inc_emb : IsOpenEmbedding inc := by
  have h : IsOpenEmbedding (Subtype.val ∘ inc) := isOpen_DS.isOpenEmbedding_subtypeVal
  refine .of_continuous_injective_isOpenMap (by unfold inc; fun_prop)
    (fun a b h => Subtype.ext (congrArg (fun z : Disc => z.1) h)) fun U hU => ?_
  have := (h.isOpenMap U hU).preimage (continuous_subtypeVal (p := fun z : ℂ => ‖z‖ < 1))
  rwa [image_comp, preimage_image_eq _ Subtype.val_injective] at this

variable {E J : Type*} (G : J → DS → E)

/-- The set `E` together with one new point for each disc. -/
def Glue (_ : J → DS → E) := E ⊕ J

variable {G}
def old (e : E) : Glue G := Sum.inl e
def new (j : J) : Glue G := Sum.inr j

variable (G) in
open Classical in
/-- The disc with its centre, as a part of the glued space. -/
def disc (j : J) (z : Disc) : Glue G :=
  if h : z.1 = 0 then new j else old (G j ⟨z.1, h, z.2⟩)

lemma disc_zero (j : J) (z : Disc) (h : z.1 = 0) : disc G j z = new j := by simp [disc, h]
lemma disc_inc (j : J) (u : DS) : disc G j (inc u) = old (G j u) := by
  simp [disc, inc, u.2.1]

lemma disc_cases (z : Disc) : z.1 = 0 ∨ ∃ u, inc u = z := by
  by_cases h : z.1 = 0
  · exact .inl h
  · exact .inr ⟨⟨z.1, h, z.2⟩, rfl⟩

lemma old_inj : Function.Injective (old : E → Glue G) := Sum.inl_injective
lemma new_inj : Function.Injective (new : J → Glue G) := Sum.inr_injective
lemma old_ne_new (e : E) (j : J) : (old e : Glue G) ≠ new j := Sum.inl_ne_inr

variable [TopologicalSpace E]

instance : TopologicalSpace (Glue G) :=
  .coinduced old ‹_› ⊔ ⨆ j, .coinduced (disc G j) inferInstance

lemma isOpen_glue {U : Set (Glue G)} :
    IsOpen U ↔ IsOpen (old ⁻¹' U) ∧ ∀ j, IsOpen (disc G j ⁻¹' U) := by
  refine isOpen_sup.trans (and_congr Iff.rfl isOpen_iSup_iff)

lemma continuous_glue {Y : Type*} [TopologicalSpace Y] {f : Glue G → Y}
    (h : Continuous (f ∘ old)) (h' : ∀ j, Continuous (f ∘ disc G j)) : Continuous f :=
  continuous_def.mpr fun _ hU => isOpen_glue.mpr ⟨hU.preimage h, fun j => hU.preimage (h' j)⟩

variable (hG : ∀ j, IsOpenEmbedding (G j))

include hG in
lemma old_emb : IsOpenEmbedding (old : E → Glue G) := by
  refine .of_continuous_injective_isOpenMap
    (continuous_def.mpr fun _ hU => (isOpen_glue.mp hU).1) old_inj fun U hU => ?_
  refine isOpen_glue.mpr ⟨by rwa [preimage_image_eq _ old_inj], fun j => ?_⟩
  convert inc_emb.isOpenMap _ (hU.preimage (hG j).continuous)
  ext z
  rcases disc_cases z with h | ⟨u, rfl⟩
  · simp only [mem_preimage, disc_zero j z h, mem_image, old_ne_new, and_false, exists_false,
      false_iff, not_exists, not_and]
    rintro u - rfl
    exact u.2.1 h
  · simp [disc_inc, old_inj.eq_iff, inc_emb.injective.eq_iff]

include hG in
lemma disc_inj (j : J) : Function.Injective (disc G j) := by
  intro z w h
  rcases disc_cases z with hz | ⟨u, rfl⟩ <;> rcases disc_cases w with hw | ⟨v, rfl⟩
  · exact Subtype.ext (hz.trans hw.symm)
  · rw [disc_zero j z hz, disc_inc] at h; exact absurd h.symm (old_ne_new _ _)
  · rw [disc_zero j w hw, disc_inc] at h; exact absurd h (old_ne_new _ _)
  · rw [disc_inc, disc_inc] at h; rw [(hG j).injective (old_inj h)]

omit [TopologicalSpace E] in
lemma disc_disjoint {j k : J} (h : j ≠ k) (hd : Disjoint (range (G j)) (range (G k))) : Disjoint (range (disc G j)) (range (disc G k)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, rfl⟩ ⟨w, e⟩
  rcases disc_cases z with hz | ⟨u, rfl⟩ <;> rcases disc_cases w with hw | ⟨v, rfl⟩
  · rw [disc_zero j z hz, disc_zero k w hw] at e; exact h (new_inj e).symm
  · rw [disc_zero j z hz, disc_inc] at e; exact old_ne_new _ _ e
  · rw [disc_zero k w hw, disc_inc] at e; exact old_ne_new _ _ e.symm
  · rw [disc_inc, disc_inc] at e
    exact Set.disjoint_left.mp hd ⟨u, rfl⟩ ⟨v, old_inj e⟩

include hG in
lemma disc_emb (j : J) : IsOpenEmbedding (disc G j) := by
  refine .of_continuous_injective_isOpenMap
    (continuous_def.mpr fun _ hU => (isOpen_glue.mp hU).2 j) (disc_inj hG j) fun W hW => ?_
  refine isOpen_glue.mpr ⟨?_, fun k => ?_⟩
  · convert (hG j).isOpenMap _ (hW.preimage inc_emb.continuous)
    ext e
    simp only [mem_preimage, mem_image]
    constructor
    · rintro ⟨z, hz, h⟩
      rcases disc_cases z with h0 | ⟨u, rfl⟩
      · rw [disc_zero j z h0] at h; exact absurd h.symm (old_ne_new _ _)
      · exact ⟨u, hz, old_inj (by rw [← h, disc_inc])⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨inc u, hu, disc_inc j u⟩
  · by_cases h : j = k
    · subst h; rwa [preimage_image_eq _ (disc_inj hG j)]
    · convert inc_emb.isOpenMap _ (((hG j).isOpenMap _ (hW.preimage inc_emb.continuous)).preimage
        (hG k).continuous)
      ext z
      rcases disc_cases z with h0 | ⟨v, rfl⟩
      · simp only [mem_preimage, disc_zero k z h0, mem_image]
        constructor
        · rintro ⟨w, -, hw⟩
          rcases disc_cases w with h1 | ⟨u, rfl⟩
          · rw [disc_zero j w h1] at hw; exact absurd (new_inj hw) h
          · rw [disc_inc] at hw; exact absurd hw (old_ne_new _ _)
        · rintro ⟨u, -, rfl⟩; exact absurd h0 u.2.1
      · simp only [mem_preimage, disc_inc, mem_image, inc_emb.injective.eq_iff, exists_eq_right]
        constructor
        · rintro ⟨w, hw, e⟩
          rcases disc_cases w with h1 | ⟨u, rfl⟩
          · rw [disc_zero j w h1] at e; exact absurd e.symm (old_ne_new _ _)
          · exact ⟨u, hw, old_inj (by rw [← disc_inc, e])⟩
        · rintro ⟨u, hu, e⟩
          exact ⟨inc u, hu, by rw [disc_inc, e]⟩

include hG in
/-- The glued space is a Hausdorff space: two new points have disjoint discs, and an old point
does not lie over the same point as a new one. -/
lemma t2 [T2Space E] {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f : Glue G → Y}
    (hf : Continuous f) (sep : ∀ e j, f (old e) ≠ f (new j))
    (hd : ∀ j k, j ≠ k → f (new j) = f (new k) → Disjoint (range (G j)) (range (G k))) : T2Space (Glue G) := by
  refine ⟨fun x y ne => ?_⟩
  have apart {x y : Glue G} (h : f x ≠ f y) : ∃ u v, IsOpen u ∧ IsOpen v ∧ x ∈ u ∧ y ∈ v ∧
      Disjoint u v := by
    obtain ⟨U, V, hU, hV, a, b, d⟩ := t2_separation h
    exact ⟨_, _, hU.preimage hf, hV.preimage hf, a, b, d.preimage f⟩
  rcases x with e | j <;> rcases y with e' | k
  · have : e ≠ e' := fun h => ne (by rw [h])
    obtain ⟨U, V, hU, hV, a, b, d⟩ := t2_separation this
    exact ⟨_, _, (old_emb hG).isOpenMap U hU, (old_emb hG).isOpenMap V hV, ⟨e, a, rfl⟩,
      ⟨e', b, rfl⟩, (disjoint_image_iff old_inj).mpr d⟩
  · exact apart (sep e k)
  · exact apart (sep e' j).symm
  · have : j ≠ k := fun h => ne (by rw [h])
    by_cases e : f (new j) = f (new k)
    swap; · exact apart e
    exact ⟨_, _, (disc_emb hG j).isOpen_range, (disc_emb hG k).isOpen_range,
      ⟨⟨0, by simp⟩, disc_zero _ _ rfl⟩, ⟨⟨0, by simp⟩, disc_zero _ _ rfl⟩, disc_disjoint this (hd j k this e)⟩

include hG in
/-- The glued space is compact if the part of `E` outside smaller discs lies in a compact set. -/
lemma compact [Finite J] {K : Set E} (hK : IsCompact K) (B : J → Set ℂ)
    (hB : ∀ j, IsCompact (B j)) (B1 : ∀ j, ∀ z ∈ B j, ‖z‖ < 1) (B0 : ∀ j, 0 ∈ B j)
    (h : ∀ e, e ∈ K ∨ ∃ j u, G j u = e ∧ u.1 ∈ B j) : CompactSpace (Glue G) := by
  have cd j : IsCompact {z : Disc | z.1 ∈ B j} := by
    rw [IsEmbedding.subtypeVal.isCompact_iff]
    convert hB j
    ext z
    simpa using B1 j z
  refine ⟨?_⟩
  convert (hK.image (old_emb hG).continuous).union
    (isCompact_iUnion fun j => (cd j).image (disc_emb hG j).continuous)
  symm
  rw [eq_univ_iff_forall]
  rintro (e | j)
  · rcases h e with h | ⟨j, u, rfl, hu⟩
    · exact .inl ⟨e, h, rfl⟩
    · exact .inr (mem_iUnion.mpr ⟨j, inc u, hu, disc_inc j u⟩)
  · exact .inr (mem_iUnion.mpr ⟨j, ⟨0, by simp⟩, B0 j, disc_zero _ _ rfl⟩)

end
end Arche.Lessons.RiemannSurfaces.PuncturesGlue
