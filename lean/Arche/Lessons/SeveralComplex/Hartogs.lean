import Mathlib

open Set Filter Topology
open scoped ContDiff
namespace Arche.Lessons.SeveralComplex.Hartogs

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {Ω K L : Set E}

/-- ana.several-complex.hartogs.proof, the cutoff at the beginning of step 1. -/
theorem cutoff (hΩ : IsOpen Ω) (hK : IsCompact K) (hsub : K ⊆ Ω) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ range χ ⊆ Icc 0 1 ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ Ω ∧ ∀ x ∈ K, ∀ᶠ y in 𝓝 x, χ y = 1 := by
  obtain ⟨V,hV,hKV,hVO,hc⟩ := exists_open_between_and_isCompact_closure hK hΩ hsub
  obtain ⟨U,hU,hKU,hUV⟩ := hK.exists_isOpen_closure_subset (hV.mem_nhdsSet.mpr hKV)
  obtain ⟨χ,hd,hr,hs,he⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) hV isClosed_closure hUV
  have ht : tsupport χ = closure V := by rw [tsupport, hs]
  refine ⟨χ,hd,hr,show IsCompact (tsupport χ) by rwa [ht],by rwa [ht],?_⟩
  intro x hx
  filter_upwards [hU.mem_nhds (hKU hx)] with y hy
  exact (he y).mp (subset_closure hy)

omit [FiniteDimensional ℂ E] in
/-- ana.several-complex.hartogs.proof, step 2. A complementary component
must meet the open set containing the nonempty support. -/
theorem overlap (hΩ : IsOpen Ω) (hc : IsCompact L) (hl : L.Nonempty)
    (hs : L ⊆ Ω) {x : E} (hx : x ∈ Lᶜ) :
    (connectedComponentIn Lᶜ x ∩ Ω).Nonempty := by
  let W := connectedComponentIn Lᶜ x
  have ho : IsOpen W := hc.isClosed.isOpen_compl.connectedComponentIn
  by_contra hn
  have hclosed : IsClosed W := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    by_cases h : y ∈ L
    · exact mem_of_superset (hΩ.mem_nhds (hs h)) fun z hz hw => hn ⟨z,hw,hz⟩
    · have h' : y ∈ Lᶜ := h
      apply mem_of_superset (hc.isClosed.isOpen_compl.connectedComponentIn.mem_nhds
        (mem_connectedComponentIn h'))
      intro z hz hw
      have eq : connectedComponentIn Lᶜ y = W :=
        (connectedComponentIn_eq hz).trans (connectedComponentIn_eq hw).symm
      exact hy (by rw [← eq]; exact mem_connectedComponentIn h')
  have he := IsClopen.eq_univ (show IsClopen W from ⟨hclosed,ho⟩)
    ⟨x,mem_connectedComponentIn hx⟩
  obtain ⟨y,hy⟩ := hl
  exact hn ⟨y,show y ∈ W by simp [he],hs hy⟩

omit [FiniteDimensional ℂ E] in
/-- ana.several-complex.hartogs.proof, uniqueness in step 2. -/
theorem uniqueness (ho : IsOpen Ω) (hc : IsConnected Ω) (hk : IsCompact K)
    (hn : IsConnected (Ω \ K)) {f F G : E → ℂ}
    (hF : AnalyticOnNhd ℂ F Ω) (hG : AnalyticOnNhd ℂ G Ω)
    (hf : EqOn F f (Ω \ K)) (hg : EqOn G f (Ω \ K)) : EqOn F G Ω := by
  obtain ⟨x,hx⟩ := hn.nonempty
  apply hF.eqOn_of_preconnected_of_eventuallyEq hG hc.isPreconnected hx.1
  filter_upwards [(ho.sdiff hk.isClosed).mem_nhds hx] with y hy
  exact (hf hy).trans (hg hy).symm

end Arche.Lessons.SeveralComplex.Hartogs
