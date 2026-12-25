import Arche.Lessons.First.W4Topology.Entourages
import Mathlib.Topology.Algebra.Group.Basic

set_option autoImplicit false

/-!
The uniformity of a topological group, by the sets `E_U = {(x,y) : x⁻¹y ∈ U}`. Mathlib's
uniformities of a topological group are not used.
-/

namespace Arche.Lessons.First.W4Topology.GroupUniformity

open Set Topology Neighbourhoods Uniformities Entourages

universe u v

variable {G : Type u} [Group G]

/-- `E_U = {(x,y) : x⁻¹ y ∈ U}`. -/
def pairs (U : Set G) : Set (G × G) := {p | p.1⁻¹ * p.2 ∈ U}

theorem pairs_inter (U V : Set G) : pairs U ∩ pairs V = pairs (U ∩ V) := rfl

/-- `E_U⁻¹ = E_{U⁻¹}`, because `y⁻¹x = (x⁻¹y)⁻¹`. -/
theorem inv_pairs (U : Set G) : inv (pairs U) = pairs {g | g⁻¹ ∈ U} := by
  ext ⟨x, y⟩
  change y⁻¹ * x ∈ U ↔ (x⁻¹ * y)⁻¹ ∈ U
  rw [mul_inv_rev, inv_inv]

/-- `E_V ∘ E_V ⊆ E_U` if `vw ∈ U` for all `v, w ∈ V`. -/
theorem comp_pairs {U V : Set G} (h : ∀ v ∈ V, ∀ w ∈ V, v * w ∈ U) :
    comp (pairs V) (pairs V) ⊆ pairs U := by
  rintro ⟨x, z⟩ ⟨y, h1, h2⟩
  have h3 : (x⁻¹ * y) * (y⁻¹ * z) ∈ U := h _ h1 _ h2
  change x⁻¹ * z ∈ U
  rwa [show (x⁻¹ * y) * (y⁻¹ * z) = x⁻¹ * z by group] at h3

/-- `E_U[x] = xU`. -/
theorem at_pairs (U : Set G) (x : G) : at' (pairs U) x = (fun y => x * y) '' U := by
  ext y
  constructor
  · exact fun h => ⟨x⁻¹ * y, h, by group⟩
  · rintro ⟨g, hg, rfl⟩
    change x⁻¹ * (x * g) ∈ U
    rwa [inv_mul_cancel_left]

/-- Step 3: `(f x, f y) ∈ E_V` exactly if `(x, y) ∈ E_{f⁻¹(V)}`. -/
theorem pairs_preimage {H : Type v} [Group H] (f : G →* H) (V : Set H) :
    {p : G × G | (f p.1, f p.2) ∈ pairs V} = pairs (f ⁻¹' V) := by
  ext ⟨x, y⟩
  change (f x)⁻¹ * f y ∈ V ↔ f (x⁻¹ * y) ∈ V
  rw [map_mul, map_inv]

variable [τ : TopologicalSpace G]

/-- Step 1: the sets `E_U` form a filter base. -/
theorem isFilterBase : IsFilterBase {E : Set (G × G) | ∃ U ∈ 𝓝 (1 : G), E = pairs U} where
  nonempty := ⟨_, univ, Filter.univ_mem, rfl⟩
  sets := by
    rintro _ ⟨U, hU, rfl⟩
    refine ⟨(1, 1), ?_⟩
    change (1 : G)⁻¹ * 1 ∈ U
    rw [inv_mul_cancel]
    exact mem_of_mem_nhds hU
  inter := by
    rintro _ ⟨U, hU, rfl⟩ _ ⟨V, hV, rfl⟩
    exact ⟨_, ⟨U ∩ V, Filter.inter_mem hU hV, rfl⟩, (pairs_inter U V).ge⟩

/-- Step 1: the sets that contain some `E_U` are a uniformity. -/
def uniformity (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Uniformity G := by
  refine ofBase {E | ∃ U ∈ 𝓝 (1 : G), E = pairs U} isFilterBase ?_ ?_ ?_
  · rintro _ ⟨U, hU, rfl⟩ x
    change x⁻¹ * x ∈ U
    rw [inv_mul_cancel]
    exact mem_of_mem_nhds hU
  · rintro _ ⟨U, hU, rfl⟩
    refine ⟨_, ⟨{g | g⁻¹ ∈ U}, ?_, rfl⟩, (inv_pairs U).ge⟩
    have h : Filter.Tendsto (fun g : G => g⁻¹) (𝓝 1) (𝓝 (1⁻¹ : G)) := continuous_inv.tendsto 1
    rw [inv_one] at h
    exact h hU
  · rintro _ ⟨U, hU, rfl⟩
    have h : Filter.Tendsto (fun p : G × G => p.1 * p.2) (𝓝 (1, 1)) (𝓝 (1 * 1 : G)) :=
      continuous_mul.tendsto (1, 1)
    rw [mul_one] at h
    obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.1 (h hU)
    exact ⟨_, ⟨V ∩ W, Filter.inter_mem hV hW, rfl⟩,
      comp_pairs fun v hv w hw => hVW (mk_mem_prod hv.1 hw.2)⟩

variable [IsTopologicalGroup G]

theorem mem_uniformity (E : Set (G × G)) :
    E ∈ (uniformity G).ent ↔ ∃ U ∈ 𝓝 (1 : G), pairs U ⊆ E := by
  constructor
  · rintro ⟨_, ⟨U, hU, rfl⟩, h⟩
    exact ⟨U, hU, h⟩
  · rintro ⟨U, hU, h⟩
    exact ⟨_, ⟨U, hU, rfl⟩, h⟩

/-- Step 2: the sets `xU` are exactly the neighbourhoods of `x` in `G`. -/
theorem nhds_iff_translate (x : G) (N : Set G) :
    N ∈ 𝓝 x ↔ ∃ U ∈ 𝓝 (1 : G), N = (fun y => x * y) '' U := by
  have hx : (Homeomorph.mulLeft x) 1 = x := mul_one x
  constructor
  · intro hN
    refine ⟨(Homeomorph.mulLeft x) ⁻¹' N, ?_, ?_⟩
    · exact (Homeomorph.mulLeft x).continuous.continuousAt.preimage_mem_nhds (by rwa [hx])
    · exact (image_preimage_eq N (Homeomorph.mulLeft x).surjective).symm
  · rintro ⟨U, hU, rfl⟩
    have := (Homeomorph.mulLeft x).isOpenMap.image_mem_nhds hU
    rwa [hx] at this

/-- Step 2: the topology of the uniformity is that of `G`, because each point has the same
neighbourhoods in both. -/
theorem topology_eq : (uniformity G).top = τ := by
  have key : ∀ (x : G) (N : Set G),
      IsNbhd (uniformity G).top x N ↔ N ∈ 𝓝 x := by
    intro x N
    rw [isNbhd_iff]
    constructor
    · rintro ⟨E, hE, rfl⟩
      obtain ⟨U, hU, hUE⟩ := (mem_uniformity E).1 hE
      refine Filter.mem_of_superset ((nhds_iff_translate x _).2 ⟨U, hU, rfl⟩) ?_
      rw [← at_pairs]
      exact fun y hy => hUE hy
    · intro hN
      obtain ⟨U, hU, rfl⟩ := (nhds_iff_translate x N).1 hN
      exact ⟨pairs U, (mem_uniformity _).2 ⟨U, hU, Subset.rfl⟩, at_pairs U x⟩
  apply TopologicalSpace.ext
  funext V
  apply propext
  constructor
  · exact fun hV => isOpen_iff_mem_nhds.2 fun x hx => (key x V).1 ⟨V, hV, hx, Subset.rfl⟩
  · intro hV x hx
    obtain ⟨U, hU, hxU, hUV⟩ := (key x V).2 (IsOpen.mem_nhds hV hx)
    obtain ⟨E, hE, h⟩ := hU x hxU
    exact ⟨E, hE, h.trans hUV⟩

/-- Certifies `top.filters.group-uniformity.proof`. (a) The sets that contain some `E_U`, with `U`
a neighbourhood of `1`, are the entourages of a uniformity, and its topology is the topology of the
group. (b) Every continuous homomorphism is uniformly continuous for these uniformities. -/
theorem group_uniformity :
    (∀ (G : Type u) [Group G] [τ : TopologicalSpace G] [IsTopologicalGroup G],
      (∀ E, E ∈ (uniformity G).ent ↔ ∃ U ∈ 𝓝 (1 : G), {p : G × G | p.1⁻¹ * p.2 ∈ U} ⊆ E) ∧
      (uniformity G).top = τ) ∧
    ∀ (G : Type u) (H : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (f : G →* H), Continuous f →
      UCont (uniformity G) (uniformity H) f := by
  refine ⟨fun G _ _ _ => ⟨mem_uniformity, topology_eq⟩, ?_⟩
  intro G H _ _ _ _ _ _ f hf E hE
  obtain ⟨V, hV, hVE⟩ := (mem_uniformity E).1 hE
  refine (mem_uniformity _).2 ⟨f ⁻¹' V, ?_, ?_⟩
  · exact hf.continuousAt.preimage_mem_nhds (by rwa [map_one])
  · rw [← pairs_preimage]
    exact fun p hp => hVE hp

end Arche.Lessons.First.W4Topology.GroupUniformity
