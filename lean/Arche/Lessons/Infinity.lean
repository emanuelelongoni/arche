import Mathlib.Topology.Homeomorph.Lemmas

/-! M072, B §5.5.1. Use the book's compact neighbourhood convention, with
density required even when we add just one point. -/

namespace Arche.Infinity
open Set Topology Filter

universe u v
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]

def Local (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ K : Set X, IsCompact K ∧ K ∈ 𝓝 x

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- In a one-point extension the sets missing the new point lie entirely in the copy. -/
theorem missed {i : X → Y} {p : Y} (r : (range i)ᶜ = {p})
    {U : Set Y} (hp : p ∈ U) : i '' (i ⁻¹' U)ᶜ = Uᶜ := by
  rw [← preimage_compl, image_preimage_eq_inter_range, inter_eq_left]
  rw [← compl_compl (range i), r]
  exact compl_subset_compl.mpr (singleton_subset_iff.mpr hp)

/-- WithPolet in any proposed target, before defining the topology of our model. -/
theorem forced [CompactSpace Y] [T2Space Y] {i : X → Y} {p : Y}
    (hi : IsEmbedding i) (r : (range i)ᶜ = {p}) {U : Set Y} (hp : p ∈ U) :
    IsOpen U ↔ IsCompact (i ⁻¹' U)ᶜ := by
  rw [hi.isCompact_iff, missed r hp]
  exact ⟨fun h => h.isClosed_compl.isCompact, fun h => isClosed_compl_iff.mp h.isClosed⟩

theorem recover [CompactSpace Y] [T2Space Y] {i : X → Y} {p : Y}
    (hi : IsEmbedding i) (r : (range i)ᶜ = {p}) (hd : DenseRange i) :
    T2Space X ∧ Local X ∧ ¬CompactSpace X := by
  have outside : p ∉ range i := show p ∈ (range i)ᶜ from r.symm ▸ mem_singleton p
  refine ⟨hi.t2Space, ?_, ?_⟩
  · intro x
    have ne : i x ≠ p := fun h => outside ⟨x, h⟩
    obtain ⟨U, V, hu, hv, hx, hp, dis⟩ := t2_separation ne
    exact ⟨(i ⁻¹' V)ᶜ, (forced hi r hp).mp hv,
      mem_of_superset ((hu.preimage hi.continuous).mem_nhds hx)
        (fun _ hz => Set.disjoint_left.mp dis hz)⟩
  · intro hx
    have closed := (isCompact_range hi.continuous).isClosed
    have op := closed.isOpen_compl
    rw [r] at op
    obtain ⟨_, h, hr⟩ := dense_iff_inter_open.mp hd _ op (singleton_nonempty p)
    exact outside ((mem_singleton_iff.mp h) ▸ hr)

inductive WithPole (X : Type u) where
  | old : X → WithPole X
  | pole : WithPole X

open Arche.Infinity.WithPole

omit [TopologicalSpace X] in
theorem old_injective : Function.Injective (@old X) := fun _ _ h => WithPole.old.inj h

omit [TopologicalSpace X] in
theorem remainder : (range (@old X))ᶜ = {pole} := by
  ext y
  cases y <;> simp [mem_range]

/-- Every trace must be open. At the pole the omitted set must also be compact. -/
instance extension : TopologicalSpace (WithPole X) where
  IsOpen U := IsOpen (old ⁻¹' U) ∧ (pole ∈ U → IsCompact (old ⁻¹' U)ᶜ)
  isOpen_univ := by simp
  isOpen_inter U V h k := by
    refine ⟨h.1.inter k.1, fun hp => ?_⟩
    rw [preimage_inter, compl_inter]
    exact (h.2 hp.1).union (k.2 hp.2)
  isOpen_sUnion S h := by
    have traces : IsOpen (old ⁻¹' ⋃₀ S) := by
      rw [preimage_sUnion]
      exact isOpen_biUnion fun U hu => (h U hu).1
    refine ⟨traces, ?_⟩
    rintro ⟨U, hu, hp⟩
    exact ((h U hu).2 hp).of_isClosed_subset traces.isClosed_compl
      (compl_subset_compl.mpr (preimage_mono (subset_sUnion_of_mem hu)))

theorem rule (U : Set (WithPole X)) :
    IsOpen U ↔ IsOpen (old ⁻¹' U) ∧ (pole ∈ U → IsCompact (old ⁻¹' U)ᶜ) := Iff.rfl

theorem copy : IsOpenEmbedding (@old X) := by
  refine .of_continuous_injective_isOpenMap
    (continuous_def.mpr fun U h => ((rule U).mp h).1) old_injective ?_
  intro U hu
  rw [rule, preimage_image_eq _ old_injective]
  exact ⟨hu, by simp⟩

theorem around [T2Space X] {U : Set (WithPole X)} (h : pole ∈ U) :
    IsOpen U ↔ IsCompact (old ⁻¹' U)ᶜ := by
  rw [rule]
  exact ⟨fun a => a.2 h, fun k => ⟨isClosed_compl_iff.mp k.isClosed, fun _ => k⟩⟩

theorem outside [T2Space X] {K : Set X} (hk : IsCompact K) : IsOpen (old '' K)ᶜ := by
  rw [around (by simp), preimage_compl, compl_compl, preimage_image_eq _ old_injective]
  exact hk

/-- Take one member first, then a finite subcover of what it misses. -/
theorem cover : CompactSpace (WithPole X) := by
  classical
  refine ⟨isCompact_iff_finite_subcover.mpr ?_⟩
  intro I U ho hall
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hall (mem_univ pole))
  have hk := ((rule _).mp (ho j)).2 hj
  obtain ⟨t, ht⟩ := hk.elim_finite_subcover (fun i => old ⁻¹' U i)
    (fun i => ((rule _).mp (ho i)).1) (by
      intro x _
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hall (mem_univ (old x)))
      exact mem_iUnion.mpr ⟨i, hi⟩)
  refine ⟨insert j t, ?_⟩
  intro y _
  by_cases h : y ∈ U j
  · exact mem_iUnion₂.mpr ⟨j, Finset.mem_insert_self _ _, h⟩
  cases y with
  | pole => exact (h hj).elim
  | old x =>
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (ht (show x ∈ (old ⁻¹' U j)ᶜ from h))
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem hi, hx⟩

theorem separate [T2Space X] (locality : Local X) : T2Space (WithPole X) := by
  have pair (x : X) : ∃ U V : Set (WithPole X), IsOpen U ∧ IsOpen V ∧
      old x ∈ U ∧ pole ∈ V ∧ Disjoint U V := by
    obtain ⟨K, hk, h⟩ := locality x
    obtain ⟨O, sub, ho, hx⟩ := mem_nhds_iff.mp h
    exact ⟨old '' O, (old '' K)ᶜ, copy.isOpenMap O ho, outside hk, mem_image_of_mem old hx,
      by simp, disjoint_compl_right_iff_subset.mpr (image_mono sub)⟩
  constructor
  intro a b ne
  cases a <;> cases b
  · rename_i x y
    obtain ⟨U, V, hu, hv, hx, hy, dis⟩ := t2_separation (fun h : x = y => ne (congrArg old h))
    exact ⟨old '' U, old '' V, copy.isOpenMap _ hu, copy.isOpenMap _ hv,
      mem_image_of_mem old hx, mem_image_of_mem old hy, disjoint_image_of_injective old_injective dis⟩
  · exact pair _
  · rename_i y
    obtain ⟨U, V, hu, hv, hy, hp, dis⟩ := pair y
    exact ⟨V, U, hv, hu, hp, hy, dis.symm⟩
  · exact (ne rfl).elim

theorem isolated : IsOpen ({pole} : Set (WithPole X)) ↔ CompactSpace X := by
  rw [rule, show old ⁻¹' ({pole} : Set (WithPole X)) = ∅ by ext; simp]
  simp [isCompact_univ_iff]

theorem density : DenseRange (@old X) ↔ ¬CompactSpace X := by
  change Dense (range (@old X)) ↔ _
  rw [dense_iff_inter_open, ← isolated]
  constructor
  · intro hd iso
    obtain ⟨_, h, x, rfl⟩ := hd _ iso (singleton_nonempty pole)
    cases h
  · intro h U hu hn
    by_contra miss
    have sub : U ⊆ {pole} := by
      rw [← remainder]
      exact fun y hy hr => miss ⟨y, hy, hr⟩
    obtain ⟨y, hy⟩ := hn
    have : y = pole := sub hy
    subst y
    have eq : U = {pole} := Subset.antisymm sub (singleton_subset_iff.mpr hy)
    exact h (eq ▸ hu)

def AddsOne (i : X → Y) (p : Y) : Prop :=
  IsEmbedding i ∧ (range i)ᶜ = {p} ∧ CompactSpace Y ∧ T2Space Y ∧ DenseRange i

theorem criterion : (∃ (Y : Type u) (_ : TopologicalSpace Y) (i : X → Y) (p : Y),
    AddsOne i p) ↔ T2Space X ∧ Local X ∧ ¬CompactSpace X := by
  constructor
  · rintro ⟨Y, t, i, p, hi, r, hc, ht, hd⟩
    exact recover hi r hd
  · rintro ⟨ht, hl, hn⟩
    exact ⟨WithPole X, extension, old, pole, copy.isEmbedding, remainder, cover, separate hl,
      density.mpr hn⟩

theorem singletonFailure : T2Space Unit ∧ Local Unit ∧ CompactSpace Unit ∧
    ¬ (∃ (Y : Type v) (_ : TopologicalSpace Y) (i : Unit → Y) (p : Y), AddsOne i p) := by
  have hc : CompactSpace Unit := by
    refine ⟨isCompact_iff_finite_subcover.mpr ?_⟩
    intro I U _ h
    obtain ⟨j, hj⟩ := mem_iUnion.mp (h (mem_univ ()))
    exact ⟨{j}, fun x _ => mem_iUnion₂.mpr ⟨j, Finset.mem_singleton_self j, hj⟩⟩
  refine ⟨⟨fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩,
    fun _ => ⟨univ, isCompact_univ, univ_mem⟩, hc, ?_⟩
  rintro ⟨Y, _, i, p, hi, r, hY, ht, hd⟩
  exact (recover hi r hd).2.2 hc

/-- A point that is not an old point has exactly one possible label. -/
theorem uniqueOver [CompactSpace Y] [T2Space Y] {i : X → Y} {p : Y}
    (hi : IsEmbedding i) (r : (range i)ᶜ = {p}) :
    ∃! e : WithPole X ≃ₜ Y, ∀ x, e (old x) = i x := by
  let f : WithPole X → Y
    | old x => i x
    | pole => p
  have outside : p ∉ range i := show p ∈ (range i)ᶜ from r.symm ▸ mem_singleton p
  have inj : Function.Injective f := by
    intro a b eq
    cases a <;> cases b
    · exact congrArg old (hi.injective eq)
    · exact (outside ⟨_, eq⟩).elim
    · exact (outside ⟨_, eq.symm⟩).elim
    · rfl
  have surj : Function.Surjective f := by
    intro y
    by_cases h : y ∈ range i
    · obtain ⟨x, rfl⟩ := h
      exact ⟨old x, rfl⟩
    · have h' : y ∈ (range i)ᶜ := h
      rw [r] at h'
      exact ⟨pole, Eq.symm (mem_singleton_iff.mp h')⟩
  let e := Equiv.ofBijective f ⟨inj, surj⟩
  have cont : Continuous e := by
    apply continuous_def.mpr
    intro U hu
    exact (rule _).mpr ⟨hu.preimage hi.continuous, fun hp => (forced hi r hp).mp hu⟩
  let _ : CompactSpace (WithPole X) := cover
  refine ⟨cont.homeoOfEquivCompactToT2, fun _ => rfl, ?_⟩
  intro g hg
  apply Homeomorph.ext
  intro a
  cases a with
  | old x => exact hg x
  | pole =>
    change g pole = p
    rw [← mem_singleton_iff, ← r]
    rintro ⟨x, hx⟩
    cases g.injective ((hg x).trans hx)

end Arche.Infinity

