import Arche.Lessons.First.W4Topology.Uniformities
import Mathlib.Topology.Compactness.Compact

set_option autoImplicit false

/-! A continuous map from a compact uniform space is uniformly continuous. Mathlib's uniform spaces
and its theorem of Heine and Cantor are not used. -/

namespace Arche.Lessons.First.W4Topology.CompactUniform

open Topology Neighbourhoods Uniformities

variable {X Y : Type*}

/-- Step 1: for each `x` there are entourages `A` and `B` with `f(A[x]) ⊆ D[f x]`, `B ∘ B ⊆ A`. -/
theorem choose_degrees (𝒰 : Uniformity X) (𝒱 : Uniformity Y) {f : X → Y}
    (hf : Continuous[𝒰.top, 𝒱.top] f) {D : Set (Y × Y)} (hD : D ∈ 𝒱.ent) (x : X) :
    ∃ A ∈ 𝒰.ent, ∃ B ∈ 𝒰.ent, f '' at' A x ⊆ at' D (f x) ∧ comp B B ⊆ A := by
  obtain ⟨A, hA, hAD⟩ := (isNbhd_iff 𝒰 x _).1 (nbhd_of_continuous hf (isNbhd_at 𝒱 hD (f x)))
  obtain ⟨B, hB, hBA⟩ := 𝒰.half A hA
  exact ⟨A, hA, B, hB, Set.image_subset_iff.2 hAD.le, hBA⟩

/-- Step 2: if `B x` is an entourage for each `x`, finitely many sets `B x [x]` cover a compact
space. -/
theorem finite_centres (𝒰 : Uniformity X) (hX : @CompactSpace X 𝒰.top) (B : X → Set (X × X))
    (hB : ∀ x, B x ∈ 𝒰.ent) : ∃ s : Finset X, ∀ x, ∃ c ∈ s, x ∈ at' (B c) c := by
  choose U hU hxU hUB using fun x => isNbhd_at 𝒰 (hB x) x
  let := 𝒰.top
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU
    fun x _ => Set.mem_iUnion.2 ⟨x, hxU x⟩
  refine ⟨s, fun x => ?_⟩
  obtain ⟨c, hc, hx⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ x))
  exact ⟨c, hc, hUB c hx⟩

/-- Certifies `top.filters.compact-uniform.proof`: a continuous map from a compact uniform space to
a uniform space is uniformly continuous. -/
theorem compact_uniform (𝒰 : Uniformity X) (𝒱 : Uniformity Y) (hX : @CompactSpace X 𝒰.top)
    (f : X → Y) (hf : Continuous[𝒰.top, 𝒱.top] f) : UCont 𝒰 𝒱 f := by
  intro E hE
  -- Step 1
  obtain ⟨D, hD, hsymm, hDE⟩ := 𝒱.symm_half hE
  choose A _ B hB hfA hBA using choose_degrees 𝒰 𝒱 hf hD
  -- Step 2
  obtain ⟨s, hs⟩ := finite_centres 𝒰 hX B hB
  -- Step 3
  have hent : (⋂ c ∈ s, B c) ∈ 𝒰.ent := (Filter.biInter_finset_mem s).2 fun c _ => hB c
  refine Filter.mem_of_superset hent ?_
  rintro ⟨x, x'⟩ hx
  obtain ⟨c, hc, hxc⟩ := hs x
  have hxx' : (x, x') ∈ B c := Set.mem_iInter₂.1 hx c hc
  have h1 : x' ∈ at' (A c) c := hBA c ⟨x, hxc, hxx'⟩
  have h2 : x ∈ at' (A c) c := hBA c ⟨x, hxc, 𝒰.refl _ (hB c) x⟩
  have h3 : (f c, f x') ∈ D := hfA c ⟨x', h1, rfl⟩
  have h4 : (f c, f x) ∈ D := hfA c ⟨x, h2, rfl⟩
  exact hDE _ _ _ (hsymm _ _ h4) h3

end Arche.Lessons.First.W4Topology.CompactUniform
