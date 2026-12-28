import Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.Cover

/-! Good covers pass from the open connected components to the manifold. -/

noncomputable section
namespace Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.Components
open Set TopologicalSpace
open scoped ContDiff Manifold ENNReal
open Cover

variable {M E : Type} [TopologicalSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ChartedSpace E M]

/-- Viewing an open subset of a component as an open subset of the
manifold leaves its smooth structure unchanged. -/
lemma flatten (C W : Opens M) (V : Opens C) (sub : (W : Set M) ⊆ C)
    (eq : (V : Set C) = (Subtype.val : C → M) ⁻¹' (W : Set M)) :
    Nonempty (W ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ V) := by
  let f : W → V := fun x => ⟨⟨x, sub x.property⟩, by
    change (⟨x, sub x.property⟩ : C) ∈ (V : Set C)
    rw [eq]
    exact x.property⟩
  let g : V → W := fun x => ⟨x.val.val, show x.val ∈ (Subtype.val : C → M) ⁻¹' (W : Set M)
    by rw [← eq]; exact x.property⟩
  refine ⟨{ toFun := f, invFun := g, left_inv := fun _ => rfl, right_inv := fun _ => rfl
            contMDiff_toFun := ?_, contMDiff_invFun := ?_ }⟩
  · apply (ContMDiff.subtypeVal_comp_iff V f).mp
    apply (ContMDiff.subtypeVal_comp_iff C _).mp
    exact contMDiff_subtypeVal (U := W)
  · apply (ContMDiff.subtypeVal_comp_iff W g).mp
    exact (contMDiff_subtypeVal (U := C)).comp (contMDiff_subtypeVal (U := V))

def Over (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ChartedSpace E M]
    (k : ConnectedComponents M) (U : Set (Set M)) (K : Finset (Set M)) : Prop :=
  (∀ v ∈ K, IsOpen v ∧ (∃ u ∈ U, v ⊆ u) ∧ ∀ x ∈ v, (x : ConnectedComponents M) = k) ∧
  (∀ x : M, (x : ConnectedComponents M) = k → ∃ v ∈ K, x ∈ v) ∧
  ∀ S : Set (Set M), S ⊆ (K : Set (Set M)) → S.Nonempty → (⋂₀ S).Nonempty →
    ∃ W : Opens M, (W : Set M) = ⋂₀ S ∧ Nonempty (W ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ E)

variable {U : Set (Set M)}

/-- The restriction to C of the prescribed cover only uses inverse images
under the inclusion. Taking images of a refinement preserves intersections
of nonempty subfamilies. -/
lemma extend (C : Opens M) (k : ConnectedComponents M)
    (mem : ∀ x : M, x ∈ C ↔ (x : ConnectedComponents M) = k)
    (h : Good E ((fun u => (Subtype.val : C → M) ⁻¹' u) '' U)) :
    ∃ K, Over E k U K := by
  classical
  obtain ⟨K, hK, cover, good⟩ := h
  let inc := (Subtype.val : C → M)
  let L := K.image (fun v => inc '' v)
  have part (v : Set M) (hv : v ∈ L) :
      IsOpen v ∧ (∃ u ∈ U, v ⊆ u) ∧ v ⊆ C ∧ inc ⁻¹' v ∈ K := by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨o, _, ⟨u, hu, rfl⟩, sub⟩ := hK w hw
    exact ⟨C.isOpen.isOpenMap_subtypeVal w o, ⟨u, hu, image_subset_iff.mpr sub⟩,
      Subtype.coe_image_subset _ _, by rwa [preimage_image_eq _ Subtype.val_injective]⟩
  refine ⟨L, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨o, ref, sub, _⟩ := part v hv
    exact ⟨o, ref, fun x hx => (mem x).mp (sub hx)⟩
  · intro x hx
    obtain ⟨v, hv, e⟩ := cover ⟨x, (mem x).mpr hx⟩
    exact ⟨inc '' v, Finset.mem_image_of_mem _ hv, _, e, rfl⟩
  · intro S hs hn he
    have op := (L.finite_toSet.subset hs).isOpen_sInter (fun v hv => (part v (hs hv)).1)
    let W : Opens M := ⟨⋂₀ S, op⟩
    obtain ⟨v, hv⟩ := hn
    have sub : (W : Set M) ⊆ C := (sInter_subset_of_mem hv).trans (part v (hs hv)).2.2.1
    let T := (fun w => inc ⁻¹' w) '' S
    have ts : T ⊆ (K : Set (Set C)) := by
      rintro _ ⟨w, hw, rfl⟩
      exact (part w (hs hw)).2.2.2
    have eq : ⋂₀ T = inc ⁻¹' (W : Set M) := by
      ext x
      simp [T, W]
    have te : (⋂₀ T).Nonempty := by
      obtain ⟨x, hx⟩ := he
      rw [eq]
      exact ⟨⟨x, sub hx⟩, hx⟩
    obtain ⟨B, eb, ⟨d⟩⟩ := good T ts (Set.Nonempty.image _ ⟨v, hv⟩) te
    obtain ⟨e⟩ := flatten (E := E) C W B sub (eb.trans eq)
    exact ⟨W, rfl, ⟨e.trans d⟩⟩

lemma assemble [LocallyConnectedSpace M] [CompactSpace M]
    (h : ∀ k : ConnectedComponents M, ∃ K, Over E k U K) : Good (M := M) E U := by
  classical
  let := Fintype.ofFinite (ConnectedComponents M)
  choose K part cover good using h
  refine ⟨Finset.univ.biUnion K, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hv
    exact ⟨(part k v hk).1, (part k v hk).2.1⟩
  · intro x
    obtain ⟨v, hv, hx⟩ := cover (x : ConnectedComponents M) x rfl
    exact ⟨v, Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hv⟩, hx⟩
  · intro S hs hn he
    obtain ⟨x, hx⟩ := he
    refine good (x : ConnectedComponents M) S ?_ hn ⟨x, hx⟩
    intro v hv
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp (hs hv)
    rw [(part k v hk).2.2 x (mem_sInter.mp hx v hv)]
    exact hk

variable [CompactSpace M]

theorem reduce (ho : ∀ u ∈ U, IsOpen u) (hu : ⋃₀ U = univ)
    (connected : ∀ (C : Opens M) [ConnectedSpace C] [CompactSpace C] (V : Set (Set C)),
      (∀ v ∈ V, IsOpen v) → ⋃₀ V = univ → Good E V) :
    Good (M := M) E U := by
  have := ChartedSpace.locallyConnectedSpace E M
  apply assemble
  intro k
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe k
  let C : Opens M := ⟨connectedComponent x, isOpen_connectedComponent⟩
  have : ConnectedSpace C := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have : CompactSpace C := isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  refine extend C _ (fun y => ConnectedComponents.coe_eq_coe'.symm) (connected C _ ?_ ?_)
  · rintro _ ⟨u, h, rfl⟩
    exact (ho _ h).preimage continuous_subtypeVal
  · ext y
    simp [sUnion_image, ← preimage_sUnion, hu]

end Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.Components
