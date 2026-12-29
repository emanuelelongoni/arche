import Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.Cover
namespace Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.Geodesic
noncomputable section
open Set TopologicalSpace
open scoped ContDiff Manifold ENNReal
open Cover
variable {M E : Type} [EMetricSpace M] [CompactSpace M] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [ChartedSpace E M]

/-- The cover step in the Riemannian argument, relative to
geo.riemannian.convex-balls (a), (b) and (c). -/
theorem step (C : Set M → Prop)
    (inter : ∀ s t, C s → C t → C (s ∩ t))
    (small : ∀ x : M, ∃ R : ℝ≥0∞, 0 < R ∧
      (∀ r, 0 < r → r ≤ R → C (Metric.eball x r)) ∧
      ∀ W : Opens M, (W : Set M).Nonempty → C W → (W : Set M) ⊆ Metric.eball x R →
        Nonempty (W ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ E))
    (shrink : ∀ {x : M} {R : ℝ≥0∞} {u : Set M}, 0 < R → C (Metric.eball x R) →
      IsOpen u → x ∈ u → ∃ r, 0 < r ∧ r ≤ R ∧ Metric.eball x r ⊆ u)
    (U : Set (Set M)) (ho : ∀ u ∈ U, IsOpen u) (hu : ⋃₀ U = univ) : Good E U := by
  classical
  choose R hr balls disc using small
  have point (x : M) : ∃ r, 0 < r ∧ r ≤ R x ∧ ∃ u ∈ U, Metric.eball x r ⊆ u := by
    obtain ⟨u,h,hx⟩ := mem_sUnion.mp (show x ∈ ⋃₀ U by rw [hu]; trivial)
    obtain ⟨ε,he,le,hs⟩ := shrink (hr x) (balls x _ (hr x) le_rfl) (ho u h) hx
    exact ⟨ε,he,le,u,h,hs⟩
  choose r hp hR ref using point
  let v (x : M) := Metric.eball x (r x)
  obtain ⟨K,_,hk⟩ := isCompact_univ.elim_nhds_subcover v (fun x _ => Metric.eball_mem_nhds x (hp x))
  refine ⟨K.image v,?_,?_,?_⟩
  · intro s hs
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hs
    exact ⟨Metric.isOpen_eball,ref x⟩
  · intro x
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hk (mem_univ x))
    exact ⟨v y,Finset.mem_image_of_mem _ hy,hxy⟩
  · intro S hs hn he
    have fin := (K.image v).finite_toSet.subset hs
    have one (s) (h : s ∈ S) : IsOpen s ∧ C s := by
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp (hs h)
      exact ⟨Metric.isOpen_eball, balls x _ (hp x) (hR x)⟩
    have op := fin.isOpen_sInter (fun s h => (one s h).1)
    have all : C (⋂₀ S) := by
      suffices ∀ T : Set (Set M), T.Finite → T ⊆ S → T.Nonempty → C (⋂₀ T) from
        this S fin Subset.rfl hn
      intro T ht
      induction T, ht using Set.Finite.induction_on with
      | empty => simp
      | @insert s T _ _ ih =>
        intro sub _
        have h := (one s (sub (mem_insert _ _))).2
        rcases T.eq_empty_or_nonempty with rfl|ne
        · simpa
        rw [sInter_insert]
        exact inter _ _ h (ih ((subset_insert _ _).trans sub) ne)
    obtain ⟨s,h⟩ := hn
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp (hs h)
    exact ⟨⟨_,op⟩,rfl,disc x ⟨_,op⟩ he all
      ((sInter_subset_of_mem h).trans (Metric.eball_subset_eball (hR x)))⟩
end
end Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.Geodesic
