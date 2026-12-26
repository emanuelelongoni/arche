import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! One new point at infinity (`top.finite.new-point`).

`Plus X` is `X` with one new point `inf`. Its open sets are the two kinds of the prose: the images of
the open sets of `X`, and the complements of the images of the compact sets of `X`. Mathlib's
`OnePoint` is not used. -/

namespace Arche.Lessons.Next.N4Finite.NewPoint

open Set Topology Filter

universe u v

/-- The set `X* = X ∪ {∞}`. -/
inductive Plus (X : Type u) : Type u
  | old : X → Plus X
  | inf : Plus X

namespace Plus

variable {X : Type u} {Y : Type v}

theorem old_injective : Function.Injective (old : X → Plus X) := fun _ _ h => Plus.old.inj h

/-- The map that agrees with `j` on `X` and sends `∞` to `p`. -/
def extend (j : X → Y) (p : Y) : Plus X → Y
  | old x => j x
  | inf => p

end Plus

open Plus

variable {X : Type u} [TopologicalSpace X]

/-- The two kinds of open sets: an open subset of `X`, or `X* \ K` with a compact `K ⊆ X`. -/
def PlusOpen (S : Set (Plus X)) : Prop :=
  (∃ U : Set X, IsOpen U ∧ S = old '' U) ∨ ∃ K : Set X, IsCompact K ∧ S = (old '' K)ᶜ

theorem plusOpen_image {U : Set X} (hU : IsOpen U) : PlusOpen (old '' U) := .inl ⟨U, hU, rfl⟩

theorem plusOpen_compl {K : Set X} (hK : IsCompact K) : PlusOpen (old '' K)ᶜ := .inr ⟨K, hK, rfl⟩

/-- An open set of the second kind contains `∞`, one of the first kind does not. -/
theorem PlusOpen.of_inf {S : Set (Plus X)} (h : PlusOpen S) (hi : inf ∈ S) :
    ∃ K : Set X, IsCompact K ∧ S = (old '' K)ᶜ := by
  rcases h with ⟨U, -, rfl⟩ | h
  · simp at hi
  · exact h

variable [T2Space X]

/-- The trace on `X` of an open set of either kind is open in `X`, since compact sets are closed. -/
theorem PlusOpen.trace {S : Set (Plus X)} (h : PlusOpen S) : IsOpen (old ⁻¹' S) := by
  rcases h with ⟨U, hU, rfl⟩ | ⟨K, hK, rfl⟩
  · rwa [preimage_image_eq _ old_injective]
  · rw [preimage_compl, preimage_image_eq _ old_injective]
    exact hK.isClosed.isOpen_compl

omit [T2Space X] in
/-- A set without `∞` whose trace is open is of the first kind. -/
theorem plusOpen_of_trace {S : Set (Plus X)} (hi : inf ∉ S) (h : IsOpen (old ⁻¹' S)) :
    PlusOpen S := by
  refine .inl ⟨_, h, ?_⟩
  ext (x | _) <;> simp [hi]

/-- Step 1, intersections: `U ∩ (X* \ K) = U \ K` and `(X* \ K) ∩ (X* \ K') = X* \ (K ∪ K')`. -/
theorem PlusOpen.inter {S T : Set (Plus X)} (hS : PlusOpen S) (hT : PlusOpen T) :
    PlusOpen (S ∩ T) := by
  by_cases hi : inf ∈ S ∩ T
  · obtain ⟨K, hK, rfl⟩ := hS.of_inf hi.1
    obtain ⟨K', hK', rfl⟩ := hT.of_inf hi.2
    rw [← compl_union, ← image_union]
    exact plusOpen_compl (hK.union hK')
  · exact plusOpen_of_trace hi (hS.trace.inter hT.trace)

/-- Step 1, unions. If some `X* \ K` occurs, the union is `X* \ C`, where `C` is the set of the points
of `K` that lie in none of the sets of the union, a closed subset of `K`. -/
theorem PlusOpen.sUnion {F : Set (Set (Plus X))} (hF : ∀ S ∈ F, PlusOpen S) :
    PlusOpen (⋃₀ F) := by
  by_cases hi : inf ∈ ⋃₀ F
  · obtain ⟨S, hS, hiS⟩ := hi
    obtain ⟨K, hK, rfl⟩ := (hF S hS).of_inf hiS
    have hC : IsCompact (K ∩ ⋂ T ∈ F, (old ⁻¹' T)ᶜ) :=
      hK.inter_right (isClosed_biInter fun T hT => (hF T hT).trace.isClosed_compl)
    refine .inr ⟨_, hC, ?_⟩
    ext (x | _)
    · simp only [mem_sUnion, mem_compl_iff, old_injective.mem_set_image, mem_inter_iff, mem_iInter,
        mem_preimage, not_and, not_forall, not_not]
      constructor
      · rintro ⟨T, hT, hx⟩ -
        exact ⟨T, hT, hx⟩
      · intro h
        by_cases hx : x ∈ K
        · obtain ⟨T, hT, hxT⟩ := h hx
          exact ⟨T, hT, hxT⟩
        · exact ⟨_, hS, by simpa [old_injective.mem_set_image] using hx⟩
    · exact ⟨fun _ => by simp, fun _ => ⟨_, hS, hiS⟩⟩
  · refine plusOpen_of_trace hi ?_
    rw [preimage_sUnion]
    exact isOpen_biUnion fun T hT => (hF T hT).trace

/-- Step 1. The two kinds of sets are a topology on `X*`. -/
instance : TopologicalSpace (Plus X) where
  IsOpen := PlusOpen
  isOpen_univ := .inr ⟨∅, isCompact_empty, by simp⟩
  isOpen_inter _ _ := PlusOpen.inter
  isOpen_sUnion _ := PlusOpen.sUnion

theorem isOpen_iff {S : Set (Plus X)} : IsOpen S ↔ PlusOpen S := Iff.rfl

/-- Step 1. `X` is an open subspace of `X*` with its old topology. -/
theorem isOpenEmbedding_old : IsOpenEmbedding (old : X → Plus X) := by
  have ho : IsOpen (range (old : X → Plus X)) := by
    rw [← image_univ]; exact plusOpen_image isOpen_univ
  refine ⟨⟨⟨TopologicalSpace.ext_iff.2 fun U => ?_⟩, old_injective⟩, ho⟩
  rw [isOpen_induced_iff]
  constructor
  · exact fun hU => ⟨old '' U, plusOpen_image hU, preimage_image_eq _ old_injective⟩
  · rintro ⟨S, hS, rfl⟩
    exact PlusOpen.trace hS

/-- Step 1. `X*` is compact: the member of a covering that contains `∞` is `X* \ K`, and finitely
many members cover `K`. -/
instance : CompactSpace (Plus X) := by
  refine ⟨isCompact_of_finite_subcover fun {ι} V hV hc => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hc (mem_univ inf))
  obtain ⟨K, hK, hVi⟩ := PlusOpen.of_inf (hV i) hi
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun k => old ⁻¹' V k) (fun k => PlusOpen.trace (hV k))
    fun x _ => by simpa using hc (mem_univ (old x))
  classical
  refine ⟨insert i t, fun z _ => ?_⟩
  by_cases hz : z ∈ V i
  · exact mem_biUnion (Finset.mem_insert_self i t) hz
  · rw [hVi, notMem_compl_iff] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_biUnion (Finset.mem_insert_of_mem hk) hxk

/-- Every old point has a compact neighbourhood: a compact set that contains an open set around it. -/
def HasCompactNeighbourhoods (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ K : Set X, IsCompact K ∧ ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ K

/-- Step 2, the first half, for the pair `x`, `∞`. -/
theorem separate {x : X} {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hx : x ∈ U)
    (hUK : U ⊆ K) : ∃ A B : Set (Plus X), IsOpen A ∧ IsOpen B ∧ old x ∈ A ∧ inf ∈ B ∧ Disjoint A B :=
  ⟨old '' U, (old '' K)ᶜ, plusOpen_image hU, plusOpen_compl hK, mem_image_of_mem _ hx, by simp,
    disjoint_compl_right_iff_subset.2 (image_mono hUK)⟩

/-- Step 2. Part (b). -/
theorem t2_iff : T2Space (Plus X) ↔ HasCompactNeighbourhoods X := by
  constructor
  · intro h x
    obtain ⟨A, B, hA, hB, hx, hi, hd⟩ := t2_separation (show old x ≠ inf from nofun)
    obtain ⟨K, hK, rfl⟩ := PlusOpen.of_inf hB hi
    refine ⟨K, hK, old ⁻¹' A, PlusOpen.trace hA, hx, fun y hy => ?_⟩
    have := disjoint_compl_right_iff_subset.1 hd hy
    rwa [old_injective.mem_set_image] at this
  · refine fun h => ⟨?_⟩
    rintro (x | _) (y | _) hne
    · obtain ⟨U, V, hU, hV, hx, hy, hd⟩ := t2_separation (fun e : x = y => hne (e ▸ rfl))
      exact ⟨old '' U, old '' V, plusOpen_image hU, plusOpen_image hV, mem_image_of_mem _ hx,
        mem_image_of_mem _ hy, (disjoint_image_iff old_injective).2 hd⟩
    · obtain ⟨K, hK, U, hU, hx, hUK⟩ := h x
      exact separate hK hU hx hUK
    · obtain ⟨K, hK, U, hU, hx, hUK⟩ := h y
      obtain ⟨A, B, hA, hB, hxA, hiB, hd⟩ := separate hK hU hx hUK
      exact ⟨B, A, hB, hA, hiB, hxA, hd.symm⟩
    · exact absurd rfl hne

/-- Step 3. `{∞} = X* \ X` is open exactly if `X` is compact. -/
theorem isOpen_inf_iff : IsOpen ({inf} : Set (Plus X)) ↔ IsCompact (univ : Set X) := by
  have e : ({inf} : Set (Plus X)) = (old '' univ)ᶜ := by ext (x | _) <;> simp
  constructor
  · intro h
    obtain ⟨K, hK, hKe⟩ := PlusOpen.of_inf h rfl
    rw [e, compl_inj_iff, old_injective.image_injective.eq_iff] at hKe
    rwa [hKe]
  · intro h
    rw [e]
    exact plusOpen_compl h

/-- Step 3. Part (c). -/
theorem dense_iff : Dense (range (old : X → Plus X)) ↔ ¬ IsCompact (univ : Set X) := by
  rw [← isOpen_inf_iff, dense_iff_inter_open]
  constructor
  · intro h ho
    obtain ⟨z, hz, x, rfl⟩ := h _ ho ⟨inf, rfl⟩
    cases hz
  · intro h S hS ⟨z, hz⟩
    by_contra hne
    -- an open set without points of `X` is `{∞}`
    have hold : ∀ x, old x ∉ S := fun x hx => hne ⟨_, hx, x, rfl⟩
    have hS' : S = {inf} := by
      ext (x | _)
      · simpa using hold x
      · cases z with
        | old x => exact absurd hz (hold x)
        | inf => simpa using hz
    exact h (hS' ▸ hS)

section Unique

variable {Y : Type v} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]

omit [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] in
/-- Step 4. The map of part (d) is a bijection. -/
theorem extend_bijective {j : X → Y} {p : Y} (hj : Function.Injective j) (hr : range j = {p}ᶜ) :
    Function.Bijective (extend j p) := by
  have hne : ∀ x, j x ≠ p := fun x => by
    have : j x ∈ ({p}ᶜ : Set Y) := hr ▸ mem_range_self x
    exact this
  constructor
  · rintro (x | _) (y | _) h
    · exact congrArg _ (hj h)
    · exact absurd h (hne x)
    · exact absurd h.symm (hne y)
    · rfl
  · intro y
    by_cases hy : y = p
    · exact ⟨inf, hy.symm⟩
    · obtain ⟨x, rfl⟩ : y ∈ range j := hr ▸ hy
      exact ⟨old x, rfl⟩

omit [T2Space Y] in
/-- Step 4. The map of part (d) is continuous. -/
theorem extend_continuous {j : X → Y} {p : Y} (hj : IsEmbedding j) (hr : range j = {p}ᶜ) :
    Continuous (extend j p) := by
  refine ⟨fun V hV => ?_⟩
  by_cases hp : p ∈ V
  · -- `Y \ V` is compact and lies in the image of `j`
    have hc : IsCompact (j ⁻¹' Vᶜ) := by
      rw [hj.isCompact_iff, image_preimage_eq_of_subset]
      · exact hV.isClosed_compl.isCompact
      · rw [hr]
        rintro y hy rfl
        exact hy hp
    refine .inr ⟨_, hc, ?_⟩
    ext (x | _)
    · simp [old_injective.mem_set_image, extend]
    · simpa [extend] using hp
  · exact plusOpen_of_trace hp (hV.preimage hj.continuous)

/-- Step 4. Part (d): a continuous bijection from a compact space to a Hausdorff space is a
homeomorphism. -/
theorem extend_isHomeomorph {j : X → Y} {p : Y} (hj : IsEmbedding j) (hr : range j = {p}ᶜ) :
    IsHomeomorph (extend j p) :=
  isHomeomorph_iff_continuous_bijective.2
    ⟨extend_continuous hj hr, extend_bijective hj.injective hr⟩

end Unique

/-- Step 5. The open sets around `∞` are the sets `X* \ K`. -/
theorem mem_nhds_inf {S : Set (Plus X)} :
    S ∈ 𝓝 inf ↔ ∃ K : Set X, IsCompact K ∧ (old '' K)ᶜ ⊆ S := by
  rw [mem_nhds_iff]
  constructor
  · rintro ⟨T, hTS, hT, hi⟩
    obtain ⟨K, hK, rfl⟩ := PlusOpen.of_inf hT hi
    exact ⟨K, hK, hTS⟩
  · rintro ⟨K, hK, h⟩
    exact ⟨_, h, plusOpen_compl hK, by simp⟩

/-- Step 5. The first half of part (e). -/
theorem tendsto_inf_iff (s : ℕ → X) :
    Tendsto (fun n => old (s n)) atTop (𝓝 inf) ↔
      ∀ K : Set X, IsCompact K → {n | s n ∈ K}.Finite := by
  constructor
  · intro h K hK
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h (mem_nhds_inf.2 ⟨K, hK, Subset.rfl⟩))
    refine (finite_lt_nat N).subset fun n hn => ?_
    by_contra hlt
    exact hN n (not_lt.1 hlt) (mem_image_of_mem _ hn)
  · intro h S hS
    obtain ⟨K, hK, hKS⟩ := mem_nhds_inf.1 hS
    obtain ⟨N, hN⟩ := (h K hK).bddAbove
    refine eventually_atTop.2 ⟨N + 1, fun n hn => hKS ?_⟩
    rintro ⟨x, hx, e⟩
    have hle : n ≤ N := hN (show s n ∈ K from old_injective e ▸ hx)
    omega

/-- Step 5. The second half of part (e). -/
theorem extend_real_continuous_iff {f : X → ℝ} (hf : Continuous f) (L : ℝ) :
    Continuous (extend f L) ↔
      ∀ ε > 0, ∃ K : Set X, IsCompact K ∧ ∀ x ∉ K, |f x - L| < ε := by
  constructor
  · intro h ε hε
    have hm := h.continuousAt (x := inf) (Metric.ball_mem_nhds L hε)
    obtain ⟨K, hK, hKS⟩ := mem_nhds_inf.1 hm
    refine ⟨K, hK, fun x hx => ?_⟩
    have := hKS (show old x ∈ (old '' K)ᶜ by simpa [old_injective.mem_set_image] using hx)
    simpa [extend, Real.dist_eq] using this
  · intro h
    rw [continuous_iff_continuousAt]
    rintro (x | _)
    · -- `X` is an open subspace
      exact isOpenEmbedding_old.continuousAt_iff.1 (show ContinuousAt f x from hf.continuousAt)
    · refine Metric.tendsto_nhds.2 fun ε hε => ?_
      obtain ⟨K, hK, hKf⟩ := h ε hε
      refine mem_nhds_inf.2 ⟨K, hK, ?_⟩
      rintro (x | _) hz
      · have hx : x ∉ K := by simpa [old_injective.mem_set_image] using hz
        simpa [extend, Real.dist_eq] using hKf x hx
      · simpa [extend] using hε

/-- `top.finite.new-point.proof`: all five parts. That the sets of the two kinds are a topology is the
instance above, and the first clause says that its open sets are exactly these. -/
theorem new_point (X : Type u) [TopologicalSpace X] [T2Space X] :
    -- (a)
    ((∀ S : Set (Plus X), IsOpen S ↔
        (∃ U : Set X, IsOpen U ∧ S = old '' U) ∨ ∃ K : Set X, IsCompact K ∧ S = (old '' K)ᶜ) ∧
      CompactSpace (Plus X) ∧ IsOpenEmbedding (old : X → Plus X)) ∧
    -- (b)
    (T2Space (Plus X) ↔
      ∀ x : X, ∃ K : Set X, IsCompact K ∧ ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ K) ∧
    -- (c)
    (Dense (range (old : X → Plus X)) ↔ ¬ IsCompact (univ : Set X)) ∧
    -- (d)
    (∀ (Y : Type v) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (p : Y) (j : X → Y),
      IsEmbedding j → range j = {p}ᶜ → IsHomeomorph (extend j p)) ∧
    -- (e)
    (∀ s : ℕ → X, Tendsto (fun n => old (s n)) atTop (𝓝 inf) ↔
      ∀ K : Set X, IsCompact K → {n | s n ∈ K}.Finite) ∧
    ∀ f : X → ℝ, Continuous f → ∀ L : ℝ, (Continuous (extend f L) ↔
      ∀ ε > 0, ∃ K : Set X, IsCompact K ∧ ∀ x ∉ K, |f x - L| < ε) :=
  ⟨⟨fun _ => Iff.rfl, inferInstance, isOpenEmbedding_old⟩, t2_iff, dense_iff,
    fun _ _ _ _ _ _ hj hr => extend_isHomeomorph hj hr, tendsto_inf_iff,
    fun _ hf L => extend_real_continuous_iff hf L⟩

end Arche.Lessons.Next.N4Finite.NewPoint
