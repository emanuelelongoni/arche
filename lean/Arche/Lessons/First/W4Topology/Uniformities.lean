import Arche.Lessons.First.W4Topology.MetricTopology
import Mathlib.Order.Filter.Basic

set_option autoImplicit false

/-!
Uniform spaces, written out from the definition `top.filters.uniformity`: a filter of sets of pairs
with three rules. Mathlib's `UniformSpace` is not used. A `Filter` of Mathlib may contain the empty
set, as a filter in `top.net.filter` may.
-/

namespace Arche.Lessons.First.W4Topology.Uniformities

open Topology Neighbourhoods MetricTopology

variable {X Y : Type*}

/-- `E⁻¹`: all `(y, x)` with `(x, y) ∈ E`. -/
def inv (E : Set (X × X)) : Set (X × X) := {p | (p.2, p.1) ∈ E}

/-- `D ∘ E`: all `(x, z)` with `(x, y) ∈ D` and `(y, z) ∈ E` for some `y`. -/
def comp (D E : Set (X × X)) : Set (X × X) := {p | ∃ y, (p.1, y) ∈ D ∧ (y, p.2) ∈ E}

/-- A uniformity on `X`. The members of the filter `ent` are the entourages. -/
structure Uniformity (X : Type*) where
  ent : Filter (X × X)
  refl : ∀ E ∈ ent, ∀ x, (x, x) ∈ E
  symm : ∀ E ∈ ent, inv E ∈ ent
  half : ∀ E ∈ ent, ∃ D ∈ ent, comp D D ⊆ E

/-- `E[x]`: all `y` with `(x, y) ∈ E`. -/
def at' (E : Set (X × X)) (x : X) : Set X := {y | (x, y) ∈ E}

/-- Step 1: the sets `U` that contain some `E[x]` for each `x ∈ U` form a topology. -/
@[instance_reducible]
def Uniformity.top (𝒰 : Uniformity X) : TopologicalSpace X where
  IsOpen U := ∀ x ∈ U, ∃ E ∈ 𝒰.ent, at' E x ⊆ U
  isOpen_univ _ _ := ⟨Set.univ, Filter.univ_mem, Set.subset_univ _⟩
  isOpen_inter U V hU hV x hx := by
    obtain ⟨E, hE, hEU⟩ := hU x hx.1
    obtain ⟨E', hE', hEV⟩ := hV x hx.2
    exact ⟨E ∩ E', Filter.inter_mem hE hE', fun y hy => ⟨hEU hy.1, hEV hy.2⟩⟩
  isOpen_sUnion S hS := by
    rintro x ⟨U, hUS, hxU⟩
    obtain ⟨E, hE, hEU⟩ := hS U hUS x hxU
    exact ⟨E, hE, hEU.trans (Set.subset_sUnion_of_mem hUS)⟩

/-- Step 2: `E[x]` is a neighbourhood of `x`. The open set is the set of all `y` with
`D[y] ⊆ E[x]` for some entourage `D`. -/
theorem isNbhd_at (𝒰 : Uniformity X) {E : Set (X × X)} (hE : E ∈ 𝒰.ent) (x : X) :
    IsNbhd 𝒰.top x (at' E x) := by
  refine ⟨{y | ∃ D ∈ 𝒰.ent, at' D y ⊆ at' E x}, ?_, ⟨E, hE, subset_rfl⟩, ?_⟩
  · rintro y ⟨D, hD, hDE⟩
    obtain ⟨C, hC, hCD⟩ := 𝒰.half D hD
    refine ⟨C, hC, fun z hz => ⟨C, hC, fun w hw => hDE ?_⟩⟩
    exact hCD ⟨z, hz, hw⟩
  · rintro y ⟨D, hD, hDE⟩
    exact hDE (𝒰.refl D hD y)

/-- Step 2: the neighbourhoods of `x` are exactly the sets `E[x]`. -/
theorem isNbhd_iff (𝒰 : Uniformity X) (x : X) (N : Set X) :
    IsNbhd 𝒰.top x N ↔ ∃ E ∈ 𝒰.ent, at' E x = N := by
  constructor
  · rintro ⟨U, hU, hx, hUN⟩
    obtain ⟨E, hE, hEU⟩ := hU x hx
    refine ⟨E ∪ {p | p.1 = x ∧ p.2 ∈ N}, Filter.mem_of_superset hE Set.subset_union_left, ?_⟩
    ext y
    constructor
    · rintro (h | h)
      · exact hUN (hEU h)
      · exact h.2
    · exact fun h => Or.inr ⟨rfl, h⟩
  · rintro ⟨E, hE, rfl⟩
    exact isNbhd_at 𝒰 hE x

/-- `f` is uniformly continuous. -/
def UCont (𝒰 : Uniformity X) (𝒱 : Uniformity Y) (f : X → Y) : Prop :=
  ∀ E ∈ 𝒱.ent, {p : X × X | (f p.1, f p.2) ∈ E} ∈ 𝒰.ent

/-- A map is continuous if inverse images of neighbourhoods of `f x` are neighbourhoods of `x`. -/
theorem continuous_of_nbhd {s : TopologicalSpace X} {t : TopologicalSpace Y} {f : X → Y}
    (h : ∀ x N, IsNbhd t (f x) N → IsNbhd s x (f ⁻¹' N)) : Continuous[s, t] f := by
  refine @Continuous.mk _ _ s t _ fun V hV => (isOpen_iff_isNbhd s _).2 fun x hx => ?_
  exact h x V ⟨V, hV, hx, subset_rfl⟩

/-- For a continuous map inverse images of neighbourhoods are neighbourhoods. -/
theorem nbhd_of_continuous {s : TopologicalSpace X} {t : TopologicalSpace Y} {f : X → Y}
    (h : Continuous[s, t] f) {x : X} {N : Set Y} (hN : IsNbhd t (f x) N) :
    IsNbhd s x (f ⁻¹' N) := by
  obtain ⟨V, hV, hx, hVN⟩ := hN
  exact ⟨f ⁻¹' V, h.isOpen_preimage V hV, hx, Set.preimage_mono hVN⟩

/-- Step 3: a uniformly continuous map is continuous. -/
theorem UCont.continuous {𝒰 : Uniformity X} {𝒱 : Uniformity Y} {f : X → Y} (hf : UCont 𝒰 𝒱 f) :
    Continuous[𝒰.top, 𝒱.top] f := by
  refine continuous_of_nbhd fun x N hN => ?_
  obtain ⟨E, hE, rfl⟩ := (isNbhd_iff 𝒱 _ _).1 hN
  exact isNbhd_at 𝒰 (hf E hE) x

/-- A filter base: a nonempty family of nonempty sets, and `B ∩ B'` contains a member. -/
structure IsFilterBase (ℬ : Set (Set X)) : Prop where
  nonempty : ℬ.Nonempty
  sets : ∀ B ∈ ℬ, B.Nonempty
  inter : ∀ B ∈ ℬ, ∀ B' ∈ ℬ, ∃ B'' ∈ ℬ, B'' ⊆ B ∩ B'

/-- The filter that a filter base generates: all sets that contain a member. -/
def generated (ℬ : Set (Set X)) (h : IsFilterBase ℬ) : Filter X where
  sets := {S | ∃ B ∈ ℬ, B ⊆ S}
  univ_sets := h.nonempty.imp fun _ hB => ⟨hB, Set.subset_univ _⟩
  sets_of_superset := fun ⟨B, hB, hS⟩ hST => ⟨B, hB, hS.trans hST⟩
  inter_sets := by
    rintro S T ⟨B, hB, hS⟩ ⟨B', hB', hT⟩
    obtain ⟨C, hC, hCB⟩ := h.inter B hB B' hB'
    exact ⟨C, hC, hCB.trans (Set.inter_subset_inter hS hT)⟩

theorem mem_generated {ℬ : Set (Set X)} (h : IsFilterBase ℬ) (S : Set X) :
    S ∈ generated ℬ h ↔ ∃ B ∈ ℬ, B ⊆ S := Iff.rfl

/-- `E_r`: the pairs at distance less than `r`. -/
def near (d : X → X → ℝ) (r : ℝ) : Set (X × X) := {p | d p.1 p.2 < r}

/-- The sets `E_r` with `r > 0`. -/
def nearSets (d : X → X → ℝ) : Set (Set (X × X)) := {E | ∃ r > 0, E = near d r}

/-- Step 4: `E_r ∩ E_s = E_{min(r,s)}`. -/
theorem near_inter (d : X → X → ℝ) (r s : ℝ) : near d r ∩ near d s = near d (min r s) := by
  ext p
  change d p.1 p.2 < r ∧ d p.1 p.2 < s ↔ d p.1 p.2 < min r s
  exact lt_min_iff.symm

/-- Step 4: the sets `E_r` form a filter base. -/
theorem isFilterBase_near [Nonempty X] {d : X → X → ℝ} (hd : IsMetric d) :
    IsFilterBase (nearSets d) where
  nonempty := ⟨_, 1, one_pos, rfl⟩
  sets := by
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨x⟩ := ‹Nonempty X›
    exact ⟨(x, x), show d x x < r by rwa [(hd.eq_zero x x).2 rfl]⟩
  inter := by
    rintro _ ⟨r, hr, rfl⟩ _ ⟨s, hs, rfl⟩
    exact ⟨_, ⟨min r s, lt_min hr hs, rfl⟩, (near_inter d r s).ge⟩

theorem near_inv {d : X → X → ℝ} (hd : IsMetric d) (r : ℝ) : inv (near d r) = near d r := by
  ext p
  change d p.2 p.1 < r ↔ d p.1 p.2 < r
  rw [hd.symm]

theorem near_comp {d : X → X → ℝ} (hd : IsMetric d) (r : ℝ) :
    comp (near d (r / 2)) (near d (r / 2)) ⊆ near d r := by
  rintro ⟨x, z⟩ ⟨y, h1, h2⟩
  have h1' : d x y < r / 2 := h1
  have h2' : d y z < r / 2 := h2
  change d x z < r
  linarith [hd.triangle x z y]

/-- Step 4: the uniformity of a metric. The rules pass from the sets `E_r` to larger sets. -/
def ofMetric [Nonempty X] (d : X → X → ℝ) (hd : IsMetric d) : Uniformity X where
  ent := generated (nearSets d) (isFilterBase_near hd)
  refl := by
    rintro E ⟨_, ⟨r, hr, rfl⟩, hE⟩ x
    exact hE (show d x x < r by rwa [(hd.eq_zero x x).2 rfl])
  symm := by
    rintro E ⟨_, ⟨r, hr, rfl⟩, hE⟩
    refine ⟨_, ⟨r, hr, rfl⟩, ?_⟩
    rw [← near_inv hd r]
    exact fun p hp => hE hp
  half := by
    rintro E ⟨_, ⟨r, hr, rfl⟩, hE⟩
    exact ⟨near d (r / 2), ⟨_, ⟨r / 2, half_pos hr, rfl⟩, subset_rfl⟩, (near_comp hd r).trans hE⟩

theorem mem_ofMetric [Nonempty X] {d : X → X → ℝ} (hd : IsMetric d) (E : Set (X × X)) :
    E ∈ (ofMetric d hd).ent ↔ ∃ r > 0, near d r ⊆ E := by
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, hE⟩
    exact ⟨r, hr, hE⟩
  · rintro ⟨r, hr, hE⟩
    exact ⟨_, ⟨r, hr, rfl⟩, hE⟩

/-- Step 4: `E_r[x]` is the ball `B(x, r)`. -/
theorem near_at {d : X → X → ℝ} (hd : IsMetric d) (x : X) (r : ℝ) :
    at' (near d r) x = ball d x r := by
  ext y
  change d x y < r ↔ d y x < r
  rw [hd.symm]

/-- Step 4: the topology of this uniformity is the metric topology. -/
theorem top_ofMetric [Nonempty X] {d : X → X → ℝ} (hd : IsMetric d) :
    (ofMetric d hd).top = metricTopology d := by
  apply TopologicalSpace.ext
  funext U
  refine propext (forall₂_congr fun x _ => ?_)
  constructor
  · rintro ⟨E, hE, hEU⟩
    obtain ⟨r, hr, hrE⟩ := (mem_ofMetric hd E).1 hE
    exact ⟨r, hr, near_at hd x r ▸ fun y hy => hEU (hrE hy)⟩
  · rintro ⟨r, hr, hrU⟩
    exact ⟨near d r, (mem_ofMetric hd _).2 ⟨r, hr, subset_rfl⟩, (near_at hd x r).le.trans hrU⟩

/-- Step 4: uniform continuity in terms of `ε` and `δ`. It is enough to test the sets `E_ε`. -/
theorem ucont_ofMetric [Nonempty X] [Nonempty Y] {d : X → X → ℝ} {e : Y → Y → ℝ}
    (hd : IsMetric d) (he : IsMetric e) (f : X → Y) :
    UCont (ofMetric d hd) (ofMetric e he) f ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x x', d x x' < δ → e (f x) (f x') < ε := by
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hs⟩ := (mem_ofMetric hd _).1
      (h (near e ε) ((mem_ofMetric he _).2 ⟨ε, hε, subset_rfl⟩))
    exact ⟨δ, hδ, fun x x' hx => hs (show (x, x') ∈ near d δ from hx)⟩
  · intro h E hE
    obtain ⟨ε, hε, hεE⟩ := (mem_ofMetric he E).1 hE
    obtain ⟨δ, hδ, hs⟩ := h ε hε
    exact (mem_ofMetric hd _).2 ⟨δ, hδ, fun p hp => hεE (hs p.1 p.2 hp)⟩

/-- Certifies `top.filters.uniform-topology.proof`. (a) The sets that contain some `E[x]` for each
of their points `x` are the open sets of a topology, and the neighbourhoods of `x` are exactly the
sets `E[x]`. (b) Uniformly continuous maps are continuous. (c) For a nonempty metric space the sets
`E_r` form a filter base, the filter it generates is a uniformity, its topology is the metric
topology, and uniform continuity is the condition with `ε` and `δ`. -/
theorem uniform_topology {X : Type*} :
    (∀ 𝒰 : Uniformity X,
      (∀ U : Set X, IsOpen[𝒰.top] U ↔ ∀ x ∈ U, ∃ E ∈ 𝒰.ent, at' E x ⊆ U) ∧
      ∀ x N, IsNbhd 𝒰.top x N ↔ ∃ E ∈ 𝒰.ent, at' E x = N) ∧
    (∀ {Y : Type*} (𝒰 : Uniformity X) (𝒱 : Uniformity Y) (f : X → Y), UCont 𝒰 𝒱 f →
      Continuous[𝒰.top, 𝒱.top] f) ∧
    ∀ [Nonempty X] (d : X → X → ℝ) (hd : IsMetric d),
      (∃ (hB : IsFilterBase (nearSets d)) (𝒰 : Uniformity X),
        𝒰.ent = generated (nearSets d) hB ∧ 𝒰.top = metricTopology d) ∧
      ∀ {Y : Type*} [Nonempty Y] (e : Y → Y → ℝ) (he : IsMetric e) (f : X → Y),
        UCont (ofMetric d hd) (ofMetric e he) f ↔
          ∀ ε > 0, ∃ δ > 0, ∀ x x', d x x' < δ → e (f x) (f x') < ε :=
  ⟨fun 𝒰 => ⟨fun _ => Iff.rfl, isNbhd_iff 𝒰⟩, fun _ _ _ hf => hf.continuous, fun d hd =>
    ⟨⟨isFilterBase_near hd, ofMetric d hd, rfl, top_ofMetric hd⟩,
      fun _ he f => ucont_ofMetric hd he f⟩⟩

/-- Every entourage contains a symmetric entourage `D` with `D ∘ D ⊆ E`: take `D' ∩ D'⁻¹`. -/
theorem Uniformity.symm_half (𝒰 : Uniformity X) {E : Set (X × X)} (hE : E ∈ 𝒰.ent) :
    ∃ D ∈ 𝒰.ent, (∀ x y, (x, y) ∈ D → (y, x) ∈ D) ∧
      ∀ x y z, (x, y) ∈ D → (y, z) ∈ D → (x, z) ∈ E := by
  obtain ⟨D, hD, hDE⟩ := 𝒰.half E hE
  exact ⟨D ∩ inv D, Filter.inter_mem hD (𝒰.symm D hD), fun x y h => ⟨h.2, h.1⟩,
    fun x y z h1 h2 => hDE ⟨y, h1.1, h2.1⟩⟩

end Arche.Lessons.First.W4Topology.Uniformities
