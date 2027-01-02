import Arche.Lessons.Next.N4Sheets.SharedA
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Separation.Hausdorff

set_option autoImplicit false

/-! `top.sheets.finite-fibres`: when a local homeomorphism is a covering. -/

noncomputable section
namespace Arche.Lessons.Next.N4Sheets.FiniteFibres
open Set Topology SharedA

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [T2Space E] {p : E → X}

/-- Step 1. The points of a finite fibre have disjoint open neighbourhoods on which `p` is injective.
As `p` is continuous and open, it maps them homeomorphically onto open sets. -/
theorem step1 (hp : IsLocalHomeomorph p) {x : X} (fin : (p ⁻¹' {x}).Finite) :
    ∃ V : p ⁻¹' {x} → Set E, (∀ i, IsOpen (V i)) ∧ (∀ i, i.1 ∈ V i) ∧ (∀ i, InjOn p (V i)) ∧
      Pairwise (Function.onFun Disjoint V) := by
  obtain ⟨A, hA, dis⟩ := fin.t2_separation
  choose e he hpe using hp
  refine ⟨fun i => A i ∩ (e i).source, fun i => (hA i).2.inter (e i).open_source,
    fun i => ⟨(hA i).1, he i⟩, fun i => ?_, fun i j hij => ?_⟩
  · have := (e i).injOn.mono (inter_subset_right (s := A i))
    rwa [← hpe] at this
  · exact (dis i.2 j.2 (fun h => hij (Subtype.ext h))).mono inter_subset_left inter_subset_left

omit [T2Space E] in
/-- The end of Steps 2 and 3: a small set `U` whose inverse image lies in the union of the `V i`. -/
theorem cut (hp : IsLocalHomeomorph p) {ι : Type*} {V : ι → Set E} (oV : ∀ i, IsOpen (V i))
    (inj : ∀ i, InjOn p (V i)) (dis : Pairwise (Function.onFun Disjoint V)) {U : Set X}
    (hU : IsOpen U) (sub : ∀ i, U ⊆ p '' V i) (all : p ⁻¹' U ⊆ ⋃ i, V i) {x : X} (hx : x ∈ U) :
    IsEvenlyCovered p x (p ⁻¹' {x}) := by
  refine evenly hp.continuous hp.isOpenMap hU (fun i => p ⁻¹' U ∩ V i)
    (fun i => (hU.preimage hp.continuous).inter (oV i)) (fun i => (inj i).mono inter_subset_right)
    (fun i => ?_) (fun i j h => (dis h).mono inter_subset_right inter_subset_right) ?_ hx
  · rw [image_preimage_inter, inter_eq_left.2 (sub i)]
  · rw [← inter_iUnion]; exact subset_inter subset_rfl all

/-- Step 2: part (a). -/
theorem partA (hp : IsLocalHomeomorph p) {n : ℕ} (hn : 1 ≤ n)
    (count : ∀ x, (p ⁻¹' {x}).ncard = n) : IsCoveringMap p := by
  have fin (x : X) : (p ⁻¹' {x}).Finite := finite_of_ncard_pos (by rw [count]; omega)
  intro x
  have := (fin x).to_subtype
  obtain ⟨V, oV, mem, inj, dis⟩ := step1 hp (fin x)
  refine cut hp oV inj dis (U := ⋂ i, p '' V i)
    (isOpen_iInter_of_finite fun i => hp.isOpenMap _ (oV i)) (fun i => iInter_subset _ i) ?_
    (mem_iInter.2 fun i => ⟨i.1, mem i, i.2⟩)
  intro z hz
  -- each `V i` contains a point over `x' = p z`; these are `n` different points
  choose c hcV hc using mem_iInter.1 hz
  have injc : Function.Injective c := fun i j h => by
    by_contra hij
    exact disjoint_left.1 (dis hij) (hcV i) (h ▸ hcV j)
  -- so they are the whole fibre
  have whole : range c = p ⁻¹' {p z} := by
    refine eq_of_subset_of_ncard_le (range_subset_iff.2 hc) ?_ (fin _)
    rw [count, ← image_univ, ncard_image_of_injective _ injc, ncard_univ, Nat.card_coe_set_eq, count]
  obtain ⟨i, hi⟩ : z ∈ range c := whole ▸ rfl
  exact mem_iUnion.2 ⟨i, hi ▸ hcV i⟩

omit [T2Space E] in
/-- Step 3, first half: the fibres are finite. -/
theorem finite [CompactSpace E] [T2Space X] (hp : IsLocalHomeomorph p) (x : X) :
    (p ⁻¹' {x}).Finite := by
  have comp : IsCompact (p ⁻¹' {x}) := (isClosed_singleton.preimage hp.continuous).isCompact
  -- each point has a neighbourhood that contains no other point of the fibre
  choose e he hpe using hp
  obtain ⟨t, -, ht⟩ := comp.elim_nhds_subcover (fun z => (e z).source)
    fun z _ => (e z).open_source.mem_nhds (he z)
  have one (z : E) : (p ⁻¹' {x} ∩ (e z).source).Subsingleton := fun a ha b hb =>
    (e z).injOn ha.2 hb.2 (by rw [← hpe]; exact ha.1.trans hb.1.symm)
  refine (t.finite_toSet.biUnion fun z _ => (one z).finite).subset fun a ha => ?_
  obtain ⟨z, hz, haz⟩ := mem_iUnion₂.1 (ht ha)
  exact mem_iUnion₂.2 ⟨z, hz, ha, haz⟩

/-- Step 3: part (b). -/
theorem partB [CompactSpace E] [T2Space X] (hp : IsLocalHomeomorph p) : IsCoveringMap p := by
  intro x
  have fin := finite hp x
  have := fin.to_subtype
  obtain ⟨V, oV, mem, inj, dis⟩ := step1 hp fin
  let C : Set E := (⋃ i, V i)ᶜ
  have closed : IsClosed (p '' C) :=
    ((isOpen_iUnion oV).isClosed_compl.isCompact.image hp.continuous).isClosed
  refine cut hp oV inj dis (U := (⋂ i, p '' V i) ∩ (p '' C)ᶜ)
    ((isOpen_iInter_of_finite fun i => hp.isOpenMap _ (oV i)).inter closed.isOpen_compl)
    (fun i => inter_subset_left.trans (iInter_subset _ i)) (fun z hz => ?_)
    ⟨mem_iInter.2 fun i => ⟨i.1, mem i, i.2⟩, ?_⟩
  · by_contra h
    exact hz.2 ⟨z, h, rfl⟩
  · rintro ⟨z, hz, h⟩
    exact hz (mem_iUnion.2 ⟨⟨z, h⟩, mem _⟩)

omit [T2Space E] in
/-- `top.sheets.finite-fibres.proof`. `IsLocalHomeomorph p` says that every point of `E` lies in the
source of a homeomorphism between open subsets of `E` and `X` that is a restriction of `p`. -/
theorem finiteFibres [T2Space E] (_hc : Continuous p) (hp : IsLocalHomeomorph p) :
    (∀ n : ℕ, 1 ≤ n → (∀ x, (p ⁻¹' {x}).ncard = n) → IsCoveringMap p) ∧
    (CompactSpace E → T2Space X → IsCoveringMap p ∧ ∀ x, (p ⁻¹' {x}).Finite) :=
  ⟨fun _ hn h => partA hp hn h, fun _ _ => ⟨partB hp, finite hp⟩⟩

end Arche.Lessons.Next.N4Sheets.FiniteFibres
