import Arche.Lessons.RiemannSurfaces.RiemannHurwitzEdges
import Arche.Lessons.RiemannSurfaces.RiemannHurwitzTorsors

/-! Closed faces of a space divided into triangles, and a vertex chosen for each point. -/

namespace Arche.Lessons.RiemannSurfaces.RiemannHurwitzFaces
noncomputable section
open Set Filter Topology
open RiemannHurwitzTriangles RiemannHurwitzEdges

instance : ContractibleSpace Tri := convex_tri.contractibleSpace ⟨_, mid.2⟩
instance : LocallyPathConnectedSpace Tri := convex_tri.locallyPathConnectedSpace

/-- The closed face with the corners in `F`. -/
def cl (F : Finset (Fin 3)) : Set Tri := {x | supp x ⊆ F}

lemma cl_convex (F : Finset (Fin 3)) : Convex ℝ (Subtype.val '' cl F : Set (Fin 3 → ℝ)) := by
  have : (Subtype.val '' cl F : Set (Fin 3 → ℝ)) = tri ∩ {x | ∀ i ∉ F, x i = 0} := by
    ext x
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, fun i hi => by by_contra h; exact hi (hx (mem_supp.mpr h))⟩
    · rintro ⟨h, h'⟩
      exact ⟨⟨x, h⟩, fun i hi => by by_contra hn; exact mem_supp.mp hi (h' i hn), rfl⟩
  rw [this]
  refine convex_tri.inter ?_
  intro x hx y hy a b _ _ _ i hi
  simp [hx i hi, hy i hi]

lemma cl_connected (F : Finset (Fin 3)) : IsPreconnected (cl F) := by
  rw [← IsInducing.subtypeVal.isPreconnected_image]
  exact (cl_convex F).isPreconnected

lemma cl_closed (F : Finset (Fin 3)) : IsClosed (cl F) := by
  have : cl F = ⋂ i ∈ Fᶜ, {x : Tri | x.1 i = 0} := by
    ext x
    simp only [cl, mem_ofPred_eq, mem_iInter, Finset.mem_compl]
    exact ⟨fun h i hi => by by_contra hn; exact hi (h (mem_supp.mpr hn)),
      fun h i hi => by by_contra hn; exact mem_supp.mp hi (h i hn)⟩
  rw [this]
  exact isClosed_biInter fun i _ => isClosed_eq
    ((continuous_apply i).comp continuous_subtypeVal) continuous_const

/-- A closed face is the closure of the open face. -/
lemma cl_eq (z : Tri) : cl (supp z) = closure (face (supp z)) := by
  refine subset_antisymm (fun c hc => ?_) (closure_minimal (fun x hx => subset_of_eq hx) (cl_closed _))
  rw [mem_closure_iff_nhds]
  intro N hN
  have t : Tendsto (fun s : ℝ => (1 - s) • c.1 + s • z.1) (𝓝[Ioc 0 1] 0) (𝓝 c.1) := by
    have : Continuous fun s : ℝ => (1 - s) • c.1 + s • z.1 := by fun_prop
    have := this.tendsto 0
    simp only [sub_zero, one_smul, zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨V, hV, sV⟩ := (mem_nhds_induced _ c _).mp hN
  have : (𝓝[Ioc (0 : ℝ) 1] 0).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc zero_ne_one]; simp
  obtain ⟨s, h1, h2⟩ := ((t.eventually hV).and self_mem_nhdsWithin).exists
  refine ⟨⟨_, convex_tri c.2 z.2 (by linarith [h2.2]) h2.1.le (by ring)⟩, sV h1, ?_⟩
  refine Finset.ext fun i => ?_
  rw [mem_supp, mem_supp]
  change (1 - s) * c.1 i + s * z.1 i ≠ 0 ↔ _
  have a : 0 ≤ (1 - s) * c.1 i := mul_nonneg (by linarith [h2.2]) (c.2.1 i)
  constructor
  · intro h hz
    have : c.1 i = 0 := by by_contra hn; exact mem_supp.mp (hc (mem_supp.mpr hn)) hz
    exact h (by rw [this, hz]; ring)
  · intro h
    have := mul_pos h2.1 (lt_of_le_of_ne (z.2.1 i) (Ne.symm h))
    linarith

/-- The corners of the triangle. -/
def corner (i : Fin 3) : Tri :=
  ⟨fun j => if j = i then 1 else 0, fun j => by dsimp only; split <;> norm_num, by simp⟩

lemma supp_corner (i : Fin 3) : supp (corner i) = {i} := by
  ext j; rw [mem_supp, Finset.mem_singleton]; simp [corner]

lemma eq_corner {z : Tri} {i : Fin 3} (h : supp z = {i}) : z = corner i :=
  face_one (by rw [h, Finset.card_singleton]) (h.trans (supp_corner i).symm)

lemma corner_mem {i : Fin 3} {F : Finset (Fin 3)} : corner i ∈ cl F ↔ i ∈ F := by
  change supp (corner i) ⊆ F ↔ _
  rw [supp_corner, Finset.singleton_subset_iff]

variable {X : Type*} [TopologicalSpace X] [T2Space X] (𝒯 : Triangulation X)

lemma emb (t : 𝒯.T) : IsClosedEmbedding (𝒯.φ t) := (𝒯.cont t).isClosedEmbedding (𝒯.inj t)

variable {𝒯}

/-- Closed faces with a common relative interior point are equal. -/
lemma cl_image {t t' : 𝒯.T} {z z' : Tri} (e : 𝒯.φ t z = 𝒯.φ t' z') :
    𝒯.φ t '' cl (supp z) = 𝒯.φ t' '' cl (supp z') := by
  rw [cl_eq, cl_eq, ← (emb 𝒯 t).isClosedMap.closure_image_eq_of_continuous (𝒯.cont t),
    ← (emb 𝒯 t').isClosedMap.closure_image_eq_of_continuous (𝒯.cont t'), (𝒯.meet _ _ _ _ e).2]

/-- Points of a common face have coordinates in both triangles. -/
lemma change {t t' : 𝒯.T} {z z' w : Tri} (e : 𝒯.φ t z = 𝒯.φ t' z') (h : supp w ⊆ supp z) :
    ∃ w', supp w' ⊆ supp z' ∧ 𝒯.φ t' w' = 𝒯.φ t w :=
  (cl_image e ▸ mem_image_of_mem _ h : 𝒯.φ t w ∈ 𝒯.φ t' '' cl (supp z'))

/-- Corners correspond to corners. -/
lemma change_corner {t t' : 𝒯.T} {z z' : Tri} (e : 𝒯.φ t z = 𝒯.φ t' z') {i : Fin 3}
    (h : i ∈ supp z) : ∃ i' ∈ supp z', 𝒯.φ t' (corner i') = 𝒯.φ t (corner i) := by
  obtain ⟨w, hw, e'⟩ := change e (w := corner i) (corner_mem.mpr h)
  have := (𝒯.meet _ _ _ _ e').1
  rw [supp_corner, Finset.card_singleton, Finset.card_eq_one] at this
  obtain ⟨i', hi'⟩ := this
  obtain rfl := eq_corner hi'
  exact ⟨i', corner_mem.mp hw, e'⟩

/-! ### A vertex for each point -/

lemma exists_vertex (x : X) : ∃ v, ∀ t z, 𝒯.φ t z = x → ∃ i ∈ supp z, 𝒯.φ t (corner i) = v := by
  obtain ⟨t, z, rfl⟩ := 𝒯.cover x
  obtain ⟨i, hi⟩ := supp_nonempty z
  exact ⟨𝒯.φ t (corner i), fun t' z' e => change_corner e.symm hi⟩

variable (𝒯)

/-- A chosen vertex of the smallest closed face that contains `x`. -/
def vert (x : X) : X := (exists_vertex (𝒯 := 𝒯) x).choose

/-- The corner of `t` that belongs to the chosen vertex. -/
def idx (t : 𝒯.T) (z : Tri) : Fin 3 := ((exists_vertex (𝒯.φ t z)).choose_spec t z rfl).choose

lemma idx_mem (t : 𝒯.T) (z : Tri) : idx 𝒯 t z ∈ supp z :=
  ((exists_vertex (𝒯.φ t z)).choose_spec t z rfl).choose_spec.1

lemma idx_vert (t : 𝒯.T) (z : Tri) : 𝒯.φ t (corner (idx 𝒯 t z)) = vert 𝒯 (𝒯.φ t z) :=
  ((exists_vertex (𝒯.φ t z)).choose_spec t z rfl).choose_spec.2

lemma idx_corner (t : 𝒯.T) (i : Fin 3) : idx 𝒯 t (corner i) = i := by
  have := idx_mem 𝒯 t (corner i)
  rwa [supp_corner, Finset.mem_singleton] at this

/-! ### The star of a point -/

/-- The points `w` such that each triangle through `w` contains `x` in the closed face of `w`. -/
def Star (x : X) : Set X :=
  {w | ∀ t z', 𝒯.φ t z' = w → ∃ z, 𝒯.φ t z = x ∧ supp z ⊆ supp z'}

lemma star_nhds (x : X) : Star 𝒯 x ∈ 𝓝 x := by
  have := 𝒯.finite
  have : ∀ s : 𝒯.T × Finset (Fin 3), ∀ᶠ w in 𝓝 x, x ∉ 𝒯.φ s.1 '' cl s.2 → w ∉ 𝒯.φ s.1 '' cl s.2 := by
    intro s
    by_cases h : x ∈ 𝒯.φ s.1 '' cl s.2
    · exact .of_forall fun w h' => absurd h h'
    · filter_upwards [((emb 𝒯 s.1).isClosedMap _ (cl_closed s.2)).isOpen_compl.mem_nhds h] with w hw _
      exact hw
  filter_upwards [eventually_all.mpr this] with w hw t z' e
  by_contra hn
  refine hw (t, supp z') (fun ⟨z, h1, h2⟩ => hn ⟨z, h2, h1⟩) ⟨z', Finset.Subset.refl _, e⟩

/-- A property that holds near each preimage of `x` in the triangles holds near `x`. -/
lemma near_of {x : X} {P : 𝒯.T → Tri → Prop} (h : ∀ t z, 𝒯.φ t z = x → ∀ᶠ w in 𝓝 z, P t w) :
    ∀ᶠ y in 𝓝 x, ∀ t w, 𝒯.φ t w = y → P t w := by
  have := 𝒯.finite
  rw [eventually_all]
  intro t
  by_cases hx : ∃ z, 𝒯.φ t z = x
  · obtain ⟨z, rfl⟩ := hx
    have := h t z rfl
    rw [(emb 𝒯 t).isInducing.nhds_eq_comap, eventually_comap] at this
    exact this
  · filter_upwards [(emb 𝒯 t).isClosed_range.isOpen_compl.mem_nhds hx] with y hy w e
    exact absurd ⟨w, e⟩ hy

lemma card_two {F : Finset (Fin 3)} (h : F.card = 2) : ∃ l, F = {l}ᶜ := by
  have : Fᶜ.card = 1 := by rw [Finset.card_compl, h, Fintype.card_fin]
  obtain ⟨l, hl⟩ := Finset.card_eq_one.mp this
  exact ⟨l, by rw [← hl, compl_compl]⟩

end
end Arche.Lessons.RiemannSurfaces.RiemannHurwitzFaces
