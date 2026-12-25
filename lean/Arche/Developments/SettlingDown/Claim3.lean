import Arche.Lessons.First.W4Topology.GroupUniformity

set_option autoImplicit false

namespace Arche.Developments.SettlingDown.Claim3

/-!
Certificate for the claim `m3` of `dev.top.filters.extend.settling-down`: the section "The same
measure everywhere" with its pause. The uniformity is `GroupUniformity.uniformity G`; its entourages
are written out in the first part. `𝓝 x` is the family of the neighbourhoods of `x` in the group.
-/

open Topology Arche.Lessons.First.W4Topology
open Uniformities GroupUniformity

/-- A homomorphism that is continuous at the identity is uniformly continuous. -/
theorem ucont_of_continuousAt {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (f : G →* H) (hf : ContinuousAt f 1) :
    UCont (uniformity G) (uniformity H) f := by
  intro E hE
  obtain ⟨V, hV, hVE⟩ := (mem_uniformity E).1 hE
  refine (mem_uniformity _).2 ⟨f ⁻¹' V, hf.preimage_mem_nhds (by rwa [map_one]), ?_⟩
  rw [← pairs_preimage]
  exact fun p hp => hVE hp

/-- The claim `m3`. -/
theorem certificate :
    (∀ (G : Type*) [Group G] [τ : TopologicalSpace G] [IsTopologicalGroup G],
      -- the entourages, and the topology of the uniformity
      (∀ E, E ∈ (uniformity G).ent ↔ ∃ U ∈ 𝓝 (1 : G), {p : G × G | p.1⁻¹ * p.2 ∈ U} ⊆ E) ∧
      (uniformity G).top = τ ∧
      -- the points that are `U`-close to `x` are `xU`; these are the neighbourhoods of `x`
      (∀ (U : Set G) (x : G), {y | x⁻¹ * y ∈ U} = (fun u => x * u) '' U) ∧
      (∀ (x : G) (N : Set G), N ∈ 𝓝 x ↔ ∃ U ∈ 𝓝 (1 : G), N = (fun u => x * u) '' U) ∧
      -- the pause: to itself, there and back, half
      (∀ U ∈ 𝓝 (1 : G), ∀ x : G, x⁻¹ * x ∈ U) ∧
      (∀ U ∈ 𝓝 (1 : G), {g : G | g⁻¹ ∈ U} ∈ 𝓝 (1 : G) ∧
        ∀ x y : G, y⁻¹ * x ∈ U ↔ x⁻¹ * y ∈ {g : G | g⁻¹ ∈ U}) ∧
      (∀ U ∈ 𝓝 (1 : G), ∃ V ∈ 𝓝 (1 : G), (∀ v ∈ V, ∀ w ∈ V, v * w ∈ U) ∧
        ∀ x y z : G, x⁻¹ * y ∈ V → y⁻¹ * z ∈ V → x⁻¹ * z ∈ U)) ∧
    -- homomorphisms; continuity at the identity is enough
    (∀ (G H : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (f : G →* H),
      (∀ x y, (f x)⁻¹ * f y = f (x⁻¹ * y)) ∧
      (Continuous f → UCont (uniformity G) (uniformity H) f) ∧
      (ContinuousAt f 1 → UCont (uniformity G) (uniformity H) f)) ∧
    -- the footnote: uniformly continuous maps are continuous, for any two uniformities
    (∀ (X Y : Type*) (𝒰 : Uniformity X) (𝒱 : Uniformity Y) (f : X → Y), UCont 𝒰 𝒱 f →
      Continuous[𝒰.top, 𝒱.top] f) := by
  refine ⟨fun G _ _ _ => ⟨mem_uniformity, topology_eq, fun U x => at_pairs U x, nhds_iff_translate,
    fun U hU x => ?_, fun U hU => ⟨?_, fun x y => ?_⟩, fun U hU => ?_⟩,
    fun G H _ _ _ _ _ _ f => ⟨fun x y => by rw [map_mul, map_inv],
      fun h => ucont_of_continuousAt f h.continuousAt, ucont_of_continuousAt f⟩,
    fun X Y 𝒰 𝒱 f h => h.continuous⟩
  · rw [inv_mul_cancel]
    exact mem_of_mem_nhds hU
  · have h : Filter.Tendsto (fun g : G => g⁻¹) (𝓝 1) (𝓝 (1⁻¹ : G)) := continuous_inv.tendsto 1
    rw [inv_one] at h
    exact h hU
  · change _ ↔ (x⁻¹ * y)⁻¹ ∈ U
    rw [mul_inv_rev, inv_inv]
  · have h : Filter.Tendsto (fun p : G × G => p.1 * p.2) (𝓝 (1, 1)) (𝓝 (1 * 1 : G)) :=
      continuous_mul.tendsto (1, 1)
    rw [mul_one] at h
    obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.1 (h hU)
    have hm : ∀ v ∈ V ∩ W, ∀ w ∈ V ∩ W, v * w ∈ U := fun v hv w hw =>
      hVW (Set.mk_mem_prod hv.1 hw.2)
    refine ⟨V ∩ W, Filter.inter_mem hV hW, hm, fun x y z h1 h2 => ?_⟩
    have := hm _ h1 _ h2
    rwa [show x⁻¹ * y * (y⁻¹ * z) = x⁻¹ * z by group] at this

end Arche.Developments.SettlingDown.Claim3
