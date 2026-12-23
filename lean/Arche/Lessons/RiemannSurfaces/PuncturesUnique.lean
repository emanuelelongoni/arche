import Arche.Lessons.RiemannSurfaces.PuncturesChart
import Arche.Lessons.RiemannSurfaces.PuncturesDisc

/-! Uniqueness of the completed surface, step 3 of `geo.riemann-surfaces.punctures.proof`. -/

namespace Arche.Lessons.RiemannSurfaces.PuncturesUnique
noncomputable section
set_option linter.unusedSectionVars false
open Set Topology Filter Metric Arche.Lessons.RiemannSurfaces.Shared
  Arche.Lessons.RiemannSurfaces.PuncturesChart
open scoped Manifold ContDiff

variable {Y E X X' : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [TopologicalSpace E] [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace X']
  [ChartedSpace ℂ X'] {S : Set Y}

/-- The surface `X` contains `E` through `ι` as the complement of a finite set, and the
holomorphic map `f` agrees with `p` on `E`. -/
structure Filled (p : E → ↥Sᶜ) (ι : E → X) (f : X → Y) : Prop where
  emb : IsOpenEmbedding ι
  cofinite : (range ι)ᶜ.Finite
  holo : Holo f
  agrees : ∀ e, f (ι e) = p e

lemma Filled.fibre {p : E → ↥Sᶜ} {ι : E → X} {f : X → Y} (h : Filled p ι f)
    (fin : ∀ y, Finite (p ⁻¹' {y})) (y : Y) : (f ⁻¹' {y}).Finite := by
  by_cases hy : y ∈ S
  · refine h.cofinite.subset ?_
    rintro x hx ⟨e, rfl⟩
    exact (p e).2 ((h.agrees e).symm.trans hx ▸ hy)
  · refine (h.cofinite.union ((show (p ⁻¹' {⟨y, hy⟩}).Finite from fin ⟨y, hy⟩).image ι)).subset ?_
    intro x hx
    by_cases r : x ∈ range ι
    · obtain ⟨e, rfl⟩ := r
      exact .inr ⟨e, Subtype.ext ((h.agrees e).symm.trans hx), rfl⟩
    · exact .inl r

variable [IsManifold 𝓘(ℂ) ω X]

lemma preconnected_punctured : IsPreconnected (ball (0 : ℂ) 1 \ {0}) := by
  have := isPreconnected_range (f := (Subtype.val : PuncturesDisc.DS → ℂ)) continuous_subtypeVal
  convert this
  ext z; simp [and_comm]

/-- Small neighbourhoods of a point stay connected without the point. -/
lemma punctured_nhd (x : X) {N : Set X} (hN : N ∈ 𝓝 x) :
    ∃ M ∈ 𝓝 x, M ⊆ N ∧ IsPreconnected (M \ {x}) := by
  obtain ⟨c, -, mx, c0, tc, sc⟩ := unit_chart x hN
  refine ⟨c.source, c.open_source.mem_nhds mx, sc, ?_⟩
  have := preconnected_punctured.image c.symm (c.continuousOn_symm.mono (by rw [tc]; exact sdiff_subset))
  convert this
  ext y
  constructor
  · rintro ⟨hy, ne⟩
    refine ⟨c y, ⟨tc ▸ c.map_source hy, fun e => ne (c.injOn hy mx (by rw [c0]; exact e))⟩,
      c.left_inv hy⟩
  · rintro ⟨z, ⟨hz, ne⟩, rfl⟩
    rw [← tc] at hz
    refine ⟨c.map_target hz, fun e => ne ?_⟩
    rw [mem_singleton_iff, ← c.right_inv hz, e, c0]

lemma dense [T2Space X] {ι : E → X} (h : (range ι)ᶜ.Finite) : DenseRange ι := by
  intro x
  rw [mem_closure_iff_nhds]
  intro N hN
  have := punctured x
  have fc := (h.sdiff (t := {x})).isClosed.isOpen_compl.mem_nhds (x := x) (by simp)
  obtain ⟨y, h1, h2⟩ := this.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds
    (inter_mem hN fc)) self_mem_nhdsWithin)
  refine ⟨y, h1.1, ?_⟩
  by_contra hn
  exact h1.2 ⟨hn, h2⟩

/-- The inclusion of `E` in the second surface has a limit at each point of the first. The
image of a small punctured disc is connected and close to a finite set, so close to one point. -/
theorem limit [T2Space X] [T2Space X'] [CompactSpace X'] [T2Space Y] {p : E → ↥Sᶜ}
    (fin : ∀ y, Finite (p ⁻¹' {y})) {ι : E → X} {f : X → Y} (h : Filled p ι f)
    {ι' : E → X'} {f' : X' → Y} (h' : Filled p ι' f') (x : X) :
    ∃ a, Tendsto ι' (comap ι (𝓝 x)) (𝓝 a) := by
  by_cases hx : x ∈ range ι
  · obtain ⟨e, rfl⟩ := hx
    refine ⟨ι' e, ?_⟩
    rw [← h.emb.nhds_eq_comap]
    exact h'.emb.continuous.continuousAt
  have nb : (comap ι (𝓝 x)).NeBot := IsDenseInducing.comap_nhds_neBot ⟨h.emb.isInducing, dense h.cofinite⟩ x
  have pt : Tendsto (f' ∘ ι') (comap ι (𝓝 x)) (𝓝 (f x)) := by
    have : f' ∘ ι' = f ∘ ι := by ext e; simp [h.agrees, h'.agrees]
    rw [this]
    exact h.holo.continuous.continuousAt.tendsto.comp tendsto_comap
  -- cluster points lie over `f x`
  have lies_over (L : Filter E) [L.NeBot] (hL : L ≤ comap ι (𝓝 x)) (b : X')
      (hb : ClusterPt b (map ι' L)) : f' b = f x := by
    have := hb.map h'.holo.continuous.continuousAt (tendsto_map (x := map ι' L))
    rw [map_map] at this
    exact (eq_of_nhds_neBot (this.mono (pt.mono_left hL)).neBot)
  obtain ⟨a, ha⟩ := exists_clusterPt_of_compactSpace (map ι' (comap ι (𝓝 x)))
  have Pf := h'.fibre fin (f x)
  refine ⟨a, ?_⟩
  intro U₀ hU₀
  obtain ⟨U₁, W, oU₁, oW, aU₁, PW, dis⟩ := SeparatedNhds.of_isCompact_isCompact
    (isCompact_singleton (x := a)) (Pf.sdiff (t := {a})).isCompact (by simp)
  let U := U₁ ∩ interior U₀
  have oU : IsOpen U := oU₁.inter isOpen_interior
  have aU : a ∈ U := ⟨aU₁ rfl, mem_interior_iff_mem_nhds.mpr hU₀⟩
  have ev : ∀ᶠ e in comap ι (𝓝 x), ι' e ∈ U ∪ W := by
    by_contra hn
    have : (comap ι (𝓝 x) ⊓ 𝓟 {e | ¬ ι' e ∈ U ∪ W}).NeBot := frequently_iff_neBot.mp (not_eventually.mp hn)
    obtain ⟨b, hb⟩ := exists_clusterPt_of_compactSpace
      (map ι' (comap ι (𝓝 x) ⊓ 𝓟 {e | ¬ ι' e ∈ U ∪ W}))
    have hb1 := lies_over _ inf_le_left b hb
    have hb2 : b ∈ (U ∪ W)ᶜ := by
      have cl : IsClosed (U ∪ W)ᶜ := (oU.union oW).isClosed_compl
      refine cl.closure_subset (mem_closure_iff_clusterPt.mpr (hb.mono ?_))
      rw [le_principal_iff, mem_map]
      exact mem_inf_of_right (fun e he => he)
    by_cases e : b = a
    · exact hb2 (.inl (e ▸ aU))
    · exact hb2 (.inr (PW ⟨hb1, e⟩))
  obtain ⟨N, hN, sN⟩ := mem_comap.mp ev
  obtain ⟨M, hM, sM, cM⟩ := punctured_nhd x (inter_mem hN
    ((h.cofinite.sdiff (t := {x})).isClosed.isOpen_compl.mem_nhds (by simp)))
  have cc : IsPreconnected (ι ⁻¹' M) := by
    have e : ι ⁻¹' M = ι ⁻¹' (M \ {x}) := by
      ext e
      exact ⟨fun he => ⟨he, fun h0 => hx ⟨e, h0⟩⟩, fun he => he.1⟩
    rw [e]
    refine cM.preimage_of_isOpenMap h.emb.injective h.emb.isOpenMap fun y hy => ?_
    by_contra hn
    exact (sM hy.1).2 ⟨hn, hy.2⟩
  have pre := cc.image ι' h'.emb.continuous.continuousOn
  have sub : ι' '' (ι ⁻¹' M) ⊆ U ∪ W := by
    rintro _ ⟨e, he, rfl⟩
    exact sN (sM he).1
  have meets : (ι' '' (ι ⁻¹' M) ∩ U).Nonempty := by
    rw [inter_comm]
    exact clusterPt_iff_nonempty.mp ha (oU.mem_nhds aU) (image_mem_map (preimage_mem_comap hM))
  have := pre.subset_left_of_subset_union oU oW (dis.mono_left inter_subset_left) sub meets
  exact mem_map.mpr (mem_of_superset (preimage_mem_comap hM) fun e he =>
    (interior_subset (s := U₀) (this ⟨e, he, rfl⟩).2 : ι' e ∈ U₀))

variable [IsManifold 𝓘(ℂ) ω X'] [IsManifold 𝓘(ℂ) ω Y]

/-- The identity of `E` extends to a holomorphic map. -/
theorem extend [T2Space X] [T2Space X'] [CompactSpace X'] [T2Space Y] {p : E → ↥Sᶜ}
    (fin : ∀ y, Finite (p ⁻¹' {y})) {ι : E → X} {f : X → Y} (h : Filled p ι f)
    {ι' : E → X'} {f' : X' → Y} (h' : Filled p ι' f') :
    ∃ φ : X → X', Holo φ ∧ (∀ e, φ (ι e) = ι' e) ∧ f' ∘ φ = f := by
  have di : IsDenseInducing ι := ⟨h.emb.isInducing, dense h.cofinite⟩
  let φ := di.extend ι'
  have cφ : Continuous φ := di.continuous_extend (limit fin h h')
  have eφ e : φ (ι e) = ι' e := di.extend_eq h'.emb.continuous e
  have comm : f' ∘ φ = f := (dense h.cofinite).equalizer (h'.holo.continuous.comp cφ)
    h.holo.continuous (by ext e; simp [eφ, h.agrees, h'.agrees])
  refine ⟨φ, holo_of_comp cφ h'.holo (by rw [comm]; exact h.holo) fun q => ?_, eφ, comm⟩
  have := ((h.fibre fin (f q)).sdiff (t := {q})).isClosed.isOpen_compl.mem_nhds (x := q) (by simp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds this, self_mem_nhdsWithin] with y h1 h2 e
  have comm' z : f' (φ z) = f z := congrFun comm z
  rw [comm', comm'] at e
  exact h1 ⟨e, h2⟩

/-- Part (b): exactly one isomorphism is the identity on `E`. -/
theorem unique [T2Space X] [T2Space X'] [CompactSpace X] [CompactSpace X'] [T2Space Y]
    {p : E → ↥Sᶜ} (fin : ∀ y, Finite (p ⁻¹' {y})) {ι : E → X} {f : X → Y} (h : Filled p ι f)
    {ι' : E → X'} {f' : X' → Y} (h' : Filled p ι' f') :
    (∃! φ : X ≃ₜ X', Holo φ ∧ Holo φ.symm ∧ ∀ e, φ (ι e) = ι' e) ∧
    ∀ φ : X ≃ₜ X', (∀ e, φ (ι e) = ι' e) → f' ∘ φ = f := by
  obtain ⟨φ, hφ, eφ, -⟩ := extend fin h h'
  obtain ⟨ψ, hψ, eψ, -⟩ := extend fin h' h
  have a : ψ ∘ φ = id := (dense h.cofinite).equalizer (hψ.continuous.comp hφ.continuous)
    continuous_id (by ext e; simp [eφ, eψ])
  have b : φ ∘ ψ = id := (dense h'.cofinite).equalizer (hφ.continuous.comp hψ.continuous)
    continuous_id (by ext e; simp [eφ, eψ])
  refine ⟨⟨⟨⟨φ, ψ, congrFun a, congrFun b⟩, hφ.continuous, hψ.continuous⟩, ⟨hφ, hψ, eφ⟩, ?_⟩, ?_⟩
  · rintro χ ⟨-, -, eχ⟩
    refine Homeomorph.ext (congrFun ((dense h.cofinite).equalizer χ.continuous hφ.continuous ?_))
    ext e; simp [eφ, eχ]
  · intro χ eχ
    exact (dense h.cofinite).equalizer (h'.holo.continuous.comp χ.continuous)
      h.holo.continuous (by ext e; simp [eχ, h.agrees, h'.agrees])

end
end Arche.Lessons.RiemannSurfaces.PuncturesUnique
