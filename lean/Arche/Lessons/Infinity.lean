import Arche.Lessons.Windows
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

/-- Determine the opens about p in any proposed target before constructing the model. -/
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

theorem ordinary {x : X} {U : Set (WithPole X)} :
    U ∈ 𝓝 (old x) ↔ old ⁻¹' U ∈ 𝓝 x := by
  constructor
  · intro h
    obtain ⟨O, sub, ho, hx⟩ := mem_nhds_iff.mp h
    exact mem_nhds_iff.mpr ⟨old ⁻¹' O, preimage_mono sub, (rule _).mp ho |>.1, hx⟩
  · intro h
    obtain ⟨O, sub, ho, hx⟩ := mem_nhds_iff.mp h
    exact mem_nhds_iff.mpr ⟨old '' O, image_subset_iff.mpr sub,
      copy.isOpenMap _ ho, mem_image_of_mem old hx⟩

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

theorem neighbourhood [T2Space X] {U : Set (WithPole X)} :
    U ∈ 𝓝 pole ↔ ∃ K : Set X, IsCompact K ∧ (old '' K)ᶜ ⊆ U := by
  constructor
  · intro h
    obtain ⟨O, sub, ho, hp⟩ := mem_nhds_iff.mp h
    refine ⟨(old ⁻¹' O)ᶜ, (around hp).mp ho, ?_⟩
    rwa [missed remainder hp, compl_compl]
  · rintro ⟨K, hk, h⟩
    exact mem_of_superset ((outside hk).mem_nhds (by simp)) h

theorem build :
    (T2Space Unit ∧ Local Unit ∧ CompactSpace Unit ∧
      ¬ (∃ (Y : Type v) (_ : TopologicalSpace Y) (i : Unit → Y) (p : Y), AddsOne i p)) ∧
    ((∃ (Y : Type u) (_ : TopologicalSpace Y) (i : X → Y) (p : Y), AddsOne i p) ↔
      T2Space X ∧ Local X ∧ ¬ CompactSpace X) ∧
    (∀ (Y : Type v) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (i : X → Y) (p : Y),
      IsEmbedding i → (range i)ᶜ = {p} → ∃! e : WithPole X ≃ₜ Y, ∀ x, e (old x) = i x) :=
  ⟨singletonFailure, criterion, fun _ _ _ _ _ _ hi r => uniqueOver hi r⟩

/-- Traces protect each old limit in both directions. -/
theorem oldLimits (a : ℕ → X) (x : X) :
    Tendsto (old ∘ a) atTop (𝓝 (old x)) ↔ Tendsto a atTop (𝓝 x) := by
  rw [tendsto_atTop_nhds, tendsto_atTop_nhds]
  constructor
  · intro h U hx hu
    obtain ⟨N, hn⟩ := h (old '' U) (mem_image_of_mem old hx) (copy.isOpenMap _ hu)
    exact ⟨N, fun n hN => old_injective.mem_set_image.mp (hn n hN)⟩
  · intro h U hx hu
    exact h (old ⁻¹' U) hx ((rule _).mp hu).1

theorem escape [T2Space X] (a : ℕ → X) :
    Tendsto (old ∘ a) atTop (𝓝 pole) ↔
      ∀ K : Set X, IsCompact K → ∃ N, ∀ n ≥ N, a n ∉ K := by
  rw [tendsto_atTop_nhds]
  constructor
  · intro h K hk
    obtain ⟨N, hn⟩ := h (old '' K)ᶜ (by simp) (outside hk)
    exact ⟨N, fun n hN hK => hn n hN (mem_image_of_mem old hK)⟩
  · intro h U hp hu
    obtain ⟨N, hn⟩ := h _ ((around hp).mp hu)
    exact ⟨N, fun n hN => not_not.mp (hn n hN)⟩

theorem collision [T2Space X] (h : Local X) (a : ℕ → X) (x : X)
    (hx : Tendsto a atTop (𝓝 x)) : ¬Tendsto (old ∘ a) atTop (𝓝 pole) := by
  intro hp
  obtain ⟨K, hk, hn⟩ := h x
  obtain ⟨O, sub, ho, mem⟩ := mem_nhds_iff.mp hn
  obtain ⟨i, hi⟩ := tendsto_atTop_nhds.mp hx O mem ho
  obtain ⟨j, hj⟩ := (escape a).mp hp K hk
  exact hj (max i j) (le_max_right _ _) (sub (hi _ (le_max_left _ _)))

theorem travel [T2Space X] (h : Local X) (a : ℕ → X) :
    (∀ x : X, Tendsto (old ∘ a) atTop (𝓝 (old x)) ↔ Tendsto a atTop (𝓝 x)) ∧
    (Tendsto (old ∘ a) atTop (𝓝 pole) ↔
      ∀ K : Set X, IsCompact K → ∃ N, ∀ n ≥ N, a n ∉ K) ∧
    (∀ x : X, Tendsto a atTop (𝓝 x) → ¬Tendsto (old ∘ a) atTop (𝓝 pole)) :=
  ⟨oldLimits a, escape a, collision h a⟩

section Discrete
variable [DiscreteTopology X]

theorem finiteTest (K : Set X) : IsCompact K ↔ K.Finite := by
  constructor
  · intro hk
    obtain ⟨t, h⟩ := hk.elim_finite_subcover (fun x : X => {x})
      (fun _ => isOpen_discrete _) (fun x _ => mem_iUnion.mpr ⟨x, rfl⟩)
    exact t.finite_toSet.subset (by simpa only [← t.set_biUnion_coe, biUnion_of_singleton] using h)
  · exact Set.Finite.isCompact

theorem singletons : Local X ∧ T2Space X := by
  refine ⟨fun x => ⟨{x}, isCompact_singleton, (isOpen_discrete _).mem_nhds rfl⟩, ⟨?_⟩⟩
  intro x y ne
  exact ⟨{x}, {y}, isOpen_discrete _, isOpen_discrete _, rfl, rfl, by simpa⟩

theorem discreteOpens (U : Set (WithPole X)) :
    IsOpen U ↔ (pole ∈ U → (old ⁻¹' U)ᶜ.Finite) := by
  rw [rule, finiteTest, and_iff_right (isOpen_discrete _)]

theorem discreteSpace :
    CompactSpace (WithPole X) ∧ T2Space (WithPole X) ∧
    (DenseRange (@old X) ↔ Infinite X) ∧
    (∀ U : Set (WithPole X), IsOpen U ↔ (pole ∈ U → (old ⁻¹' U)ᶜ.Finite)) := by
  let _ : T2Space X := singletons.2
  refine ⟨cover, separate singletons.1, ?_, discreteOpens⟩
  rw [density, ← isCompact_univ_iff, finiteTest, finite_univ_iff, not_finite_iff_infinite]

theorem allOpen [Finite X] (U : Set (WithPole X)) : IsOpen U :=
  (discreteOpens U).mpr fun _ => Set.toFinite _

theorem stays (a : ℕ → X) (x : X) :
    Tendsto (old ∘ a) atTop (𝓝 (old x)) ↔ ∃ N, ∀ n ≥ N, a n = x := by
  rw [oldLimits, tendsto_atTop_nhds]
  constructor
  · exact fun h => h {x} rfl (isOpen_discrete _)
  · rintro ⟨N, hn⟩ U hx _
    exact ⟨N, fun n hN => (hn n hN).symm ▸ hx⟩

theorem dark (a : ℕ → X) :
    Tendsto (old ∘ a) atTop (𝓝 pole) ↔
      ∀ F : Set X, F.Finite → ∃ N, ∀ n ≥ N, a n ∉ F := by
  let _ : T2Space X := singletons.2
  simp only [escape, finiteTest]

theorem discrete (a : ℕ → X) :
    CompactSpace (WithPole X) ∧ T2Space (WithPole X) ∧
    (DenseRange (@old X) ↔ Infinite X) ∧
    (∀ U : Set (WithPole X), IsOpen U ↔ (pole ∈ U → (old ⁻¹' U)ᶜ.Finite)) ∧
    (∀ x, Tendsto (old ∘ a) atTop (𝓝 (old x)) ↔ ∃ N, ∀ n ≥ N, a n = x) ∧
    (Tendsto (old ∘ a) atTop (𝓝 pole) ↔
      ∀ F : Set X, F.Finite → ∃ N, ∀ n ≥ N, a n ∉ F) :=
  ⟨discreteSpace.1, discreteSpace.2.1, discreteSpace.2.2.1, discreteSpace.2.2.2, stays a, dark a⟩
end Discrete

theorem beyond {F : Set ℕ} (h : F.Finite) : ∃ N, ∀ n ≥ N, n ∉ F := by
  obtain ⟨b, hb⟩ := h.bddAbove
  exact ⟨b+1, fun _ hn hi => Nat.not_lt_of_le (hb hi) hn⟩

theorem moving :
    Tendsto (old : ℕ → WithPole ℕ) atTop (𝓝 pole) ∧
    (∀ x : ℕ, ¬ Tendsto old atTop (𝓝 (old x))) := by
  have hp := (dark (fun n => n)).mpr fun _ h => beyond h
  exact ⟨hp, fun x h =>
    collision singletons.1 id x ((oldLimits id x).mp h) hp⟩

def flash (n : ℕ) : ℕ := if n % 2 = 0 then 0 else n

theorem returns : ∀ y : WithPole ℕ, ¬ Tendsto (old ∘ flash) atTop (𝓝 y) := by
  rintro (x | _) h
  · obtain ⟨N, hn⟩ := (stays flash x).mp h
    have eq := (hn (2*N) (by omega)).trans (hn (2*N+1) (by omega)).symm
    unfold flash at eq
    split_ifs at eq <;> omega
  · obtain ⟨N, hn⟩ := (dark flash).mp h {0} (finite_singleton 0)
    exact hn (2*N) (by omega) (by simp [flash])

theorem restless :
    (¬ ∃ x : ℕ, Tendsto flash atTop (𝓝 x)) ∧ ¬ Tendsto (old ∘ flash) atTop (𝓝 pole) := by
  refine ⟨?_, returns pole⟩
  rintro ⟨x, h⟩
  exact returns (old x) ((oldLimits flash x).mpr h)

theorem programmes :
    Tendsto (old : ℕ → WithPole ℕ) atTop (𝓝 pole) ∧
    (∀ x : ℕ, ¬ Tendsto old atTop (𝓝 (old x))) ∧
    (∀ y : WithPole ℕ, ¬ Tendsto (old ∘ flash) atTop (𝓝 y)) :=
  ⟨moving.1, moving.2, returns⟩

/-- Compare M070's actual panel after removing the hub. -/
theorem tailRule (U : Set (WithPole ℕ)) :
    IsOpen U ↔ (pole ∈ U → ∃ N, ∀ n ≥ N, old n ∈ U) := by
  rw [discreteOpens]
  constructor
  · intro h hp
    obtain ⟨N, hn⟩ := beyond (h hp)
    exact ⟨N, fun n hN => not_not.mp (hn n hN)⟩
  · intro h hp
    obtain ⟨N, hn⟩ := h hp
    exact (Set.finite_Iio N).subset (fun n hm => lt_of_not_ge (fun hN => hm (hn n hN)))

open Arche.Windows.Lamp

def label : WithPole ℕ → Windows.Lamp
  | old n => dot n
  | pole => limit

theorem switchboard : IsOpenEmbedding label ∧ range label = Windows.panel := by
  have inj : Function.Injective label := by
    rintro (m | _) (n | _) <;> simp [label]
  have rangeEq : range label = Windows.panel := by
    ext x
    cases x with
    | hub =>
      refine iff_of_false ?_ (fun h => h rfl)
      rintro ⟨(m | _), h⟩ <;> cases h
    | limit => exact ⟨fun _ h => (by cases h), fun _ => ⟨pole, rfl⟩⟩
    | dot n => exact ⟨fun _ h => (by cases h), fun _ => ⟨old n, rfl⟩⟩
  refine ⟨.of_continuous_injective_isOpenMap ?_ inj ?_, rangeEq⟩
  · exact continuous_def.mpr fun U h => (tailRule _).mpr h.2
  · intro U hu
    constructor
    · intro h
      have hh := image_subset_range label U h
      rw [rangeEq] at hh
      exact (hh rfl).elim
    · intro h
      have hp : pole ∈ U := inj.mem_set_image.mp h
      obtain ⟨N, hn⟩ := (tailRule U).mp hu hp
      exact ⟨N, fun n hN => mem_image_of_mem label (hn n hN)⟩

theorem lamps [DiscreteTopology X] :
    (∀ K : Set X, IsCompact K ↔ K.Finite) ∧
    CompactSpace (WithPole X) ∧ T2Space (WithPole X) ∧
    (DenseRange (@old X) ↔ Infinite X) ∧
    (∀ U : Set (WithPole X), IsOpen U ↔ (pole ∈ U → (old ⁻¹' U)ᶜ.Finite)) ∧
    (Finite X → ∀ U : Set (WithPole X), IsOpen U) ∧
    (∀ (a : ℕ → X) (x : X), Tendsto (old ∘ a) atTop (𝓝 (old x)) ↔ ∃ N, ∀ n ≥ N, a n = x) ∧
    (∀ a : ℕ → X, Tendsto (old ∘ a) atTop (𝓝 pole) ↔
      ∀ F : Set X, F.Finite → ∃ N, ∀ n ≥ N, a n ∉ F) ∧
    Tendsto (old : ℕ → WithPole ℕ) atTop (𝓝 pole) ∧
    (∀ x : ℕ, ¬ Tendsto old atTop (𝓝 (old x))) ∧
    (∀ y : WithPole ℕ, ¬ Tendsto (old ∘ flash) atTop (𝓝 y)) ∧
    (¬ ∃ x : ℕ, Tendsto flash atTop (𝓝 x)) ∧
    IsOpenEmbedding label ∧ range label = Windows.panel :=
  ⟨finiteTest, discreteSpace.1, discreteSpace.2.1, discreteSpace.2.2.1, discreteOpens,
    fun _ => allOpen, stays, dark, programmes.1, programmes.2.1, programmes.2.2,
    restless.1, switchboard⟩

end Arche.Infinity
