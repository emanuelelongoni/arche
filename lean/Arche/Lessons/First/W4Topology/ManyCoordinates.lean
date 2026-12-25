import Arche.Lessons.First.W4Topology.CountableComplements
import Mathlib.Topology.Compactness.Compact

set_option autoImplicit false

/-!
Products of uncountably many two-point spaces. In one of them a point lies in the closure of a set
and is not the limit of a sequence of the set. Another one is compact and has a sequence without a
convergent subsequence. The discrete space `{0, 1}` is `Bool`, with `1 = true`.
-/

namespace Arche.Lessons.First.W4Topology.ManyCoordinates

open Set _root_.Topology MetricTopology Products SequencesSuffice CountableComplements
open Arche.FilterNet (Subnet Stages record reaches)

universe u

/-- In a discrete space a sequence that converges to `x` is equal to `x` from some place on. -/
theorem eventually_eq {a : ℕ → Bool} {x : Bool} (h : ConvergesTo a x) :
    ∃ N, ∀ n ≥ N, a n = x :=
  h {x} (isOpen_discrete _) rfl

/-! ### A limit that no sequence reaches -/

/-- The functions with the value `1` at no more than countably many places. -/
def A : Set (ℝ → Bool) := {x | {t | x t = true}.Countable}

/-- The function that is constantly `1`. -/
def one : ℝ → Bool := fun _ => true

theorem one_notMem : one ∉ A := fun h =>
  real_uncountable (Countable.mono (fun _ _ => rfl) h)

/-- A set around `one` that restricts finitely many coordinates contains a point of `A`. -/
theorem one_mem_closure : one ∈ closure A := by
  classical
  refine (Touching.mem_closure_iff A one).2 ?_
  rintro N ⟨V, hV, h1, hVN⟩
  obtain ⟨_, ⟨U, _, hfin, rfl⟩, h1U, hUV⟩ := isBase_boxes.2 V hV one h1
  refine ⟨fun t => decide (U t ≠ univ), hVN (hUV fun t => ?_), ?_⟩
  · by_cases h : U t = univ
    · rw [h]
      trivial
    · have hd : decide (U t ≠ univ) = one t := decide_eq_true h
      rw [hd]
      exact h1U t
  · refine hfin.countable.mono fun t ht => ?_
    exact of_decide_eq_true ht

/-- `A` contains the limits of its sequences. -/
theorem limit_mem {a : ℕ → ℝ → Bool} {x : ℝ → Bool} (ha : ∀ n, a n ∈ A) (hx : ConvergesTo a x) :
    x ∈ A := by
  -- the union of the sets `T n`
  have hT : (⋃ n, {t | a n t = true}).Countable := countable_iUnion ha
  refine hT.mono fun t ht => ?_
  by_contra hnot
  have h0 : ∀ n, a n t = false := fun n =>
    Bool.eq_false_iff.2 fun h => hnot (mem_iUnion.2 ⟨n, h⟩)
  obtain ⟨N, hN⟩ := eventually_eq ((convergesTo_iff a x).1 hx t)
  have hxt : x t = true := ht
  have := hN N le_rfl
  rw [h0 N, hxt] at this
  exact Bool.false_ne_true this

/-- Certifies `top.filters.eg-many-coordinates`. The point `one` is not in `A`, lies in the closure
of `A` and is not the limit of a sequence of points of `A`. The set `A` contains the limits of its
sequences and is not closed, so the space is not first countable. The space is a Hausdorff space. -/
theorem many_coordinates :
    one ∉ A ∧ one ∈ closure A ∧
    (∀ (a : ℕ → ℝ → Bool) (x : ℝ → Bool), (∀ n, a n ∈ A) → ConvergesTo a x → x ∈ A ∧ x ≠ one) ∧
    ¬ IsClosed A ∧
    ¬ IsFirstCountable (inferInstance : TopologicalSpace (ℝ → Bool)) ∧
    ∀ x y : ℝ → Bool, x ≠ y → ∃ U V, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V := by
  have hlim : ∀ (a : ℕ → ℝ → Bool) (x : ℝ → Bool), (∀ n, a n ∈ A) → ConvergesTo a x →
      x ∈ A ∧ x ≠ one := fun a x ha hx =>
    ⟨limit_mem ha hx, fun h => one_notMem (h ▸ limit_mem ha hx)⟩
  have hclosed : ¬ IsClosed A := fun h =>
    one_notMem ((Touching.closed_iff A).1 h ▸ one_mem_closure)
  refine ⟨one_notMem, one_mem_closure, hlim, hclosed, fun h => ?_, fun x y hxy => ?_⟩
  · exact hclosed ((isClosed_iff_seq h A).2 fun a x ha hx => (hlim a x ha hx).1)
  · obtain ⟨t, ht⟩ := Function.ne_iff.1 hxy
    refine ⟨{z | z t = x t}, {z | z t = y t},
      (continuous_proj (X := fun _ : ℝ => Bool) t).isOpen_preimage {x t} (isOpen_discrete _),
      (continuous_proj (X := fun _ : ℝ => Bool) t).isOpen_preimage {y t} (isOpen_discrete _),
      rfl, rfl, ?_⟩
    exact disjoint_left.2 fun z hz hz' => ht (hz.symm.trans hz')

/-! ### Compact spaces and subsequences -/

/-- Every family of open sets with the union `X` has a finite part with the union `X`. -/
def IsCompactSpace (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ 𝓒 : Set (Set X), (∀ U ∈ 𝓒, IsOpen U) → ⋃₀ 𝓒 = univ → ∃ 𝓕 ⊆ 𝓒, 𝓕.Finite ∧ ⋃₀ 𝓕 = univ

theorem isCompactSpace_of {X : Type u} [TopologicalSpace X] [CompactSpace X] : IsCompactSpace X := by
  intro 𝓒 ho hc
  obtain ⟨𝓕, h𝓕, hf, hcov⟩ := isCompact_univ.elim_finite_subcover_image (b := 𝓒) (c := id)
    ho (by rw [← hc, sUnion_eq_biUnion]; rfl)
  exact ⟨𝓕, h𝓕, hf, univ_subset_iff.1 (by rwa [sUnion_eq_biUnion])⟩

/-- The sequence comes back to every open set around `x` after every stage. -/
def IsClusterPoint {X : Type u} [TopologicalSpace X] (a : ℕ → X) (x : X) : Prop :=
  ∀ U, IsOpen U → x ∈ U → ∀ N, ∃ n ≥ N, a n ∈ U

/-- In a compact space every sequence has a cluster point. -/
theorem exists_cluster {X : Type u} [TopologicalSpace X] (hX : IsCompactSpace X) (a : ℕ → X) :
    ∃ x, IsClusterPoint a x := by
  by_contra! hno
  -- the open sets that the sequence finally leaves cover the space
  obtain ⟨𝓕, h𝓕, hf, hcov⟩ := hX {U | IsOpen U ∧ ∃ N, ∀ n ≥ N, a n ∉ U} (fun U hU => hU.1) (by
    refine eq_univ_of_forall fun x => ?_
    have := hno x
    unfold IsClusterPoint at this
    push Not at this
    obtain ⟨U, hU, hx, hN⟩ := this
    exact ⟨U, ⟨hU, hN⟩, hx⟩)
  choose! N hN using fun U (hU : U ∈ 𝓕) => (h𝓕 hU).2
  obtain ⟨M, hM⟩ := (hf.image N).bddAbove
  obtain ⟨U, hU, hx⟩ : a M ∈ ⋃₀ 𝓕 := hcov ▸ trivial
  exact hN U hU M (hM ⟨U, hU, rfl⟩) hx

/-- At a cluster point with a countable local base one chooses a term in the `k`-th set, later and
later, and gets a convergent subsequence. -/
theorem subsequence_of_cluster {X : Type u} [t : TopologicalSpace X] {a : ℕ → X} {x : X}
    (hx : IsClusterPoint a x) (h : HasCountableLocalBase t x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ConvergesTo (a ∘ φ) x := by
  obtain ⟨V, hV, _, hlim⟩ := decreasing h
  obtain ⟨φ, hφ, hmem⟩ := Filter.extraction_forall_of_frequently
    (P := fun k n => a n ∈ V k) fun k => Filter.frequently_atTop.2
      (hx (V k) (hV.1 _ ⟨k, rfl⟩).1 (hV.1 _ ⟨k, rfl⟩).2)
  exact ⟨φ, hφ, hlim _ hmem⟩

/-- The stages of the subnet: pairs of a stage and an open set around `x` that the sequence visits
there. Later means a later stage and a smaller open set. -/
abbrev Visits {X : Type u} [TopologicalSpace X] (a : ℕ → X) (x : X) : Type u :=
  {p : ℕ × (Set X)ᵒᵈ // IsOpen (OrderDual.ofDual p.2) ∧ x ∈ OrderDual.ofDual p.2 ∧
    a p.1 ∈ OrderDual.ofDual p.2}

/-- A subnet converges to each cluster point. -/
theorem subnet_of_cluster {X : Type u} [TopologicalSpace X] {a : ℕ → X} {x : X}
    (hx : IsClusterPoint a x) :
    ∃ ν : Visits a x → X, Subnet a ν ∧ reaches (record ν) x := by
  refine ⟨fun p => a p.1.1, ⟨Arche.FilterNet.days, ⟨⟨⟨(0, OrderDual.toDual univ),
    isOpen_univ, trivial, trivial⟩⟩, ?_⟩, fun p => p.1.1, fun p q h => h.1, fun i =>
      ⟨⟨(i, OrderDual.toDual univ), isOpen_univ, trivial, trivial⟩, le_rfl⟩, rfl⟩, ?_⟩
  · rintro ⟨⟨i, U⟩, hU, hxU, _⟩ ⟨⟨j, V⟩, hV, hxV, _⟩
    obtain ⟨l, hl, hal⟩ := hx _ (hU.inter hV) ⟨hxU, hxV⟩ (max i j)
    exact ⟨⟨(l, OrderDual.toDual (OrderDual.ofDual U ∩ OrderDual.ofDual V)), hU.inter hV,
      ⟨hxU, hxV⟩, hal⟩, ⟨(le_max_left i j).trans hl, inter_subset_left⟩,
      ⟨(le_max_right i j).trans hl, inter_subset_right⟩⟩
  · intro U hU hxU
    obtain ⟨i, _, hi⟩ := hx U hU hxU 0
    exact ⟨⟨(i, OrderDual.toDual U), hU, hxU, hi⟩, fun q hq => hq.2 q.2.2.2⟩

/-! ### One coordinate for each sequence of zeros and ones -/

/-- The `n`-th point: its coordinate at the sequence `s` is `s n`. -/
def point (n : ℕ) : (ℕ → Bool) → Bool := fun s => s n

/-- For given indices, the sequence `s` with `1, 0, 1, 0, …` at these indices and `0` elsewhere. -/
theorem exists_alternating {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ s : ℕ → Bool, (∀ k, s (φ (2 * k)) = true ∧ s (φ (2 * k + 1)) = false) ∧
      ∀ n, n ∉ range φ → s n = false := by
  classical
  refine ⟨fun n => decide (∃ k, φ (2 * k) = n), fun k => ⟨decide_eq_true ⟨k, rfl⟩,
    decide_eq_false ?_⟩, fun n hn => decide_eq_false ?_⟩
  · rintro ⟨j, hj⟩
    have := hφ.injective hj
    omega
  · rintro ⟨k, hk⟩
    exact hn ⟨_, hk⟩

/-- No subsequence converges, because one of its coordinates does not. -/
theorem no_subsequence {φ : ℕ → ℕ} (hφ : StrictMono φ) (x : (ℕ → Bool) → Bool) :
    ¬ ConvergesTo (point ∘ φ) x := by
  intro h
  obtain ⟨s, hs, _⟩ := exists_alternating hφ
  obtain ⟨N, hN⟩ := eventually_eq ((convergesTo_iff _ x).1 h s)
  have h1 : s (φ (2 * N)) = x s := hN (2 * N) (by omega)
  have h0 : s (φ (2 * N + 1)) = x s := hN (2 * N + 1) (by omega)
  rw [(hs N).1] at h1
  rw [(hs N).2, ← h1] at h0
  exact Bool.false_ne_true h0

/-- Certifies `top.filters.false-subsequence.witness`. The product with one factor `{0, 1}` for each
sequence of zeros and ones is compact, and the sequence `point` has no convergent subsequence, so
the claim is false. It has a cluster point, and no cluster point has a countable local base. In a
compact space every sequence has a cluster point and a convergent subnet, and it has a convergent
subsequence if the space is first countable or its topology comes from a metric. -/
theorem false_subsequence :
    IsCompactSpace ((ℕ → Bool) → Bool) ∧
    (∀ φ : ℕ → ℕ, StrictMono φ → ¬ ∃ x, ConvergesTo (point ∘ φ) x) ∧
    (¬ ∀ (X : Type) [TopologicalSpace X], IsCompactSpace X → ∀ a : ℕ → X,
      ∃ (φ : ℕ → ℕ) (x : X), StrictMono φ ∧ ConvergesTo (a ∘ φ) x) ∧
    ((∃ x, IsClusterPoint point x) ∧ ∀ x, IsClusterPoint point x →
      ¬ HasCountableLocalBase (inferInstance : TopologicalSpace ((ℕ → Bool) → Bool)) x) ∧
    (∀ (X : Type u) [t : TopologicalSpace X], IsCompactSpace X → ∀ a : ℕ → X,
      (∃ x, IsClusterPoint a x) ∧
      (∃ (J : Type u) (_ : Preorder J) (ν : J → X) (x : X), Subnet a ν ∧ reaches (record ν) x) ∧
      (IsFirstCountable t →
        ∃ (φ : ℕ → ℕ) (x : X), StrictMono φ ∧ ConvergesTo (a ∘ φ) x)) ∧
    ∀ (X : Type u) (d : X → X → ℝ), IsMetric d → @IsCompactSpace X (metricTopology d) →
      ∀ a : ℕ → X, ∃ (φ : ℕ → ℕ) (x : X), StrictMono φ ∧
        @ConvergesTo X (metricTopology d) (a ∘ φ) x := by
  -- Tychonoff's theorem
  have hcomp : IsCompactSpace ((ℕ → Bool) → Bool) := isCompactSpace_of
  have first : ∀ (X : Type u) [t : TopologicalSpace X], IsCompactSpace X → IsFirstCountable t →
      ∀ a : ℕ → X, ∃ (φ : ℕ → ℕ) (x : X), StrictMono φ ∧ ConvergesTo (a ∘ φ) x := by
    intro X t hX hf a
    obtain ⟨x, hx⟩ := exists_cluster hX a
    obtain ⟨φ, hφ, h⟩ := subsequence_of_cluster hx (hf x)
    exact ⟨φ, x, hφ, h⟩
  refine ⟨hcomp, fun φ hφ ⟨x, h⟩ => no_subsequence hφ x h, fun h => ?_,
    ⟨exists_cluster hcomp point, fun x hx hb => ?_⟩, fun X t hX a => ⟨exists_cluster hX a, ?_,
      fun hf => first X hX hf a⟩, fun X d hd hX a => ?_⟩
  · obtain ⟨φ, x, hφ, hx⟩ := h _ hcomp point
    exact no_subsequence hφ x hx
  · obtain ⟨φ, hφ, h⟩ := subsequence_of_cluster hx hb
    exact no_subsequence hφ x h
  · obtain ⟨x, hx⟩ := exists_cluster hX a
    obtain ⟨ν, hν, h⟩ := subnet_of_cluster hx
    exact ⟨_, inferInstance, ν, x, hν, h⟩
  · exact @first X (metricTopology d) hX (metric_firstCountable hd) a

end Arche.Lessons.First.W4Topology.ManyCoordinates
