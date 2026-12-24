import Arche.Lessons.PlaneFlows.Defs

/-! Certificate of `ana.plane-flows.limit-sets.proof`. -/

open Set Filter Topology Metric
namespace Arche.Lessons.PlaneFlows.LimitSets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
set_option linter.unusedSectionVars false
variable {f : E → E} {U K : Set E} {x : ℝ → E}

/-- A point is in the limit set if and only if `x` comes close to it at arbitrarily large times. -/
lemma mem_omega {y : E} : y ∈ omega x ↔ ∀ ε > 0, ∀ T : ℝ, ∃ t, T ≤ t ∧ dist (x t) y < ε := by
  constructor
  · rintro ⟨τ, hτ, hy⟩ ε hε T
    obtain ⟨k, a, b⟩ := ((hτ.eventually_ge_atTop T).and
      (Metric.tendsto_nhds.1 hy ε hε)).exists
    exact ⟨τ k, a, b⟩
  · intro h
    choose τ a b using fun k : ℕ => h (1 / ((k:ℝ) + 1)) (by positivity) k
    refine ⟨τ, tendsto_atTop_mono a tendsto_natCast_atTop_atTop, ?_⟩
    exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun k => (b k).le) tendsto_one_div_add_atTop_nhds_zero_nat)

/-- Step 1: the limit set is the intersection of the closures of the tails. -/
lemma omega_eq : omega x = ⋂ T ∈ Ici (0:ℝ), closure (x '' Ici T) := by
  ext y
  simp only [mem_omega, mem_iInter, Metric.mem_closure_iff, exists_mem_image]
  constructor
  · intro h T _ ε hε
    obtain ⟨t, a, b⟩ := h ε hε T
    exact ⟨t, a, by rwa [dist_comm]⟩
  · intro h ε hε T
    obtain ⟨t, a, b⟩ := h (max T 0) (mem_Ici.2 (le_max_right _ _)) ε hε
    exact ⟨t, (le_max_left _ _).trans a, by rwa [dist_comm]⟩

/-- Times that tend to infinity have a subsequence along which `x` converges, and the limit is in
the limit set. -/
lemma cluster (hK : IsCompact K) (hx : ∀ t, 0 ≤ t → x t ∈ K) {τ : ℕ → ℝ}
    (hτ : Tendsto τ atTop atTop) (h0 : ∀ k, 0 ≤ τ k) :
    ∃ y ∈ omega x, ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (fun k => x (τ (s k))) atTop (𝓝 y) := by
  obtain ⟨y, -, s, hs, l⟩ := hK.tendsto_subseq fun k => hx _ (h0 k)
  exact ⟨y, ⟨_, hτ.comp hs.tendsto_atTop, l⟩, s, hs, l⟩

lemma nonempty (hK : IsCompact K) (hx : ∀ t, 0 ≤ t → x t ∈ K) : (omega x).Nonempty := by
  obtain ⟨y, hy, -⟩ := cluster hK hx tendsto_natCast_atTop_atTop fun k => k.cast_nonneg
  exact ⟨y, hy⟩

lemma subset (hK : IsClosed K) (hx : ∀ t, 0 ≤ t → x t ∈ K) : omega x ⊆ K := by
  rw [omega_eq]
  refine (biInter_subset_of_mem (mem_Ici.2 le_rfl)).trans (closure_minimal ?_ hK)
  rintro _ ⟨t, ht, rfl⟩
  exact hx t ht

lemma closed : IsClosed (omega x) := by
  rw [omega_eq]
  exact isClosed_biInter fun _ _ => isClosed_closure

lemma attract (hK : IsCompact K) (hx : ∀ t, 0 ≤ t → x t ∈ K) :
    Tendsto (fun t => infDist (x t) (omega x)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hc
  have far : ∀ k : ℕ, ∃ t, (k:ℝ) ≤ t ∧ ε ≤ infDist (x t) (omega x) := by
    intro k
    obtain ⟨t, a, b⟩ := (not_eventually.1 hc).forall_exists_of_atTop k
    exact ⟨t, a, by simpa [Real.dist_eq, abs_of_nonneg infDist_nonneg] using b⟩
  choose τ a b using far
  obtain ⟨y, hy, s, -, l⟩ := cluster hK hx
    (tendsto_atTop_mono a tendsto_natCast_atTop_atTop) fun k => k.cast_nonneg.trans (a k)
  have := ge_of_tendsto ((continuous_infDist_pt (omega x)).continuousAt.tendsto.comp l)
    (Eventually.of_forall fun k => b (s k))
  rw [infDist_zero_of_mem hy] at this
  linarith

/-- Step 2: the limit set is connected. -/
lemma connected (hK : IsCompact K) (hx : ∀ t, 0 ≤ t → x t ∈ K) (cx : ContinuousOn x (Ici 0)) :
    IsPreconnected (omega x) := by
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro u v hu hv huv hd
  by_contra! hc
  obtain ⟨b, hb, hbu⟩ := not_subset.1 hc.1
  obtain ⟨a, ha, hav⟩ := not_subset.1 hc.2
  have cω := hK.of_isClosed_subset closed (subset hK.isClosed hx)
  have cA : IsCompact (omega x ∩ u) := cω.inter_right hu
  have cB : IsCompact (omega x ∩ v) := cω.inter_right hv
  have dis : Disjoint (omega x ∩ u) (omega x ∩ v) := by
    rw [Set.disjoint_iff_inter_eq_empty, ← hd]
    ext; simp; tauto
  obtain ⟨d, hd0, hdis⟩ := dis.exists_thickenings cA cB.isClosed
  -- for large times `x` is near one of the two parts
  obtain ⟨T, hT⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 (attract hK hx) d hd0)
  have near : ∀ t ∈ Ici (max T 0),
      x t ∈ thickening d (omega x ∩ u) ∪ thickening d (omega x ∩ v) := by
    intro t ht
    have := hT t ((le_max_left _ _).trans ht)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg,
      infDist_lt_iff (nonempty hK hx)] at this
    obtain ⟨y, hy, l⟩ := this
    rcases huv hy with h | h
    · exact .inl (mem_thickening_iff.2 ⟨y, ⟨hy, h⟩, l⟩)
    · exact .inr (mem_thickening_iff.2 ⟨y, ⟨hy, h⟩, l⟩)
  have pc : IsPreconnected (x '' Ici (max T 0)) :=
    isPreconnected_Ici.image x (cx.mono (Ici_subset_Ici.2 (le_max_right _ _)))
  -- both cases occur
  have ua : a ∈ u := (huv ha).resolve_right hav
  have vb : b ∈ v := (huv hb).resolve_left hbu
  obtain ⟨s, hs, ls⟩ := mem_omega.1 ha d hd0 (max T 0)
  obtain ⟨t, ht, lt⟩ := mem_omega.1 hb d hd0 (max T 0)
  obtain ⟨p, -, h1, h2⟩ := pc _ _ isOpen_thickening isOpen_thickening
    (by rintro _ ⟨t, ht, rfl⟩; exact near t ht)
    ⟨_, mem_image_of_mem x hs, mem_thickening_iff.2 ⟨a, mem_inter ha ua, ls⟩⟩
    ⟨_, mem_image_of_mem x ht, mem_thickening_iff.2 ⟨b, mem_inter hb vb, lt⟩⟩
  exact Set.disjoint_left.1 hdis h1 h2

/-- `ana.plane-flows.limit-sets.proof`: parts (a) and (b). -/
theorem limitSets [FiniteDimensional ℝ E] (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hx : IsSol f U x (Ici 0)) (hxK : ∀ t, 0 ≤ t → x t ∈ K) :
    ((omega x).Nonempty ∧ IsCompact (omega x) ∧ IsConnected (omega x) ∧ omega x ⊆ K ∧
      Tendsto (fun t => infDist (x t) (omega x)) atTop (𝓝 0)) ∧
    Invariant f U (omega x) := by
  have ne := nonempty hK hxK
  have sub := subset hK.isClosed hxK
  refine ⟨⟨ne, hK.of_isClosed_subset closed sub, ⟨ne, connected hK hxK hx.continuousOn⟩, sub,
    attract hK hxK⟩, sub.trans hKU, ?_⟩
  -- Step 3
  obtain ⟨M⟩ := exists_model hU hf hK hKU
  rintro y ⟨τ, hτ, l⟩
  have inω (s : ℝ) : M.φ s y ∈ omega x := by
    refine ⟨fun k => τ k + s, tendsto_atTop_add_const_right _ _ hτ, ?_⟩
    refine ((M.cont_point s).continuousAt.tendsto.comp l).congr' ?_
    filter_upwards [hτ.eventually_ge_atTop 0, hτ.eventually_ge_atTop (-s)] with k h0 h1
    simpa using (M.follows hx isPreconnected_Ici (fun t ht => M.sub (hxK t ht)) (mem_Ici.2 h0)
      (t := τ k + s) (by simp; linarith)).symm
  exact ⟨fun t => M.φ t y, M.isSol fun t _ => M.sub (sub (inω t)), M.zero y, inω⟩

end Arche.Lessons.PlaneFlows.LimitSets
