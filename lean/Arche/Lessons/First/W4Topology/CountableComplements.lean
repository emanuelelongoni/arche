import Arche.Lessons.First.W4Topology.SequencesSuffice
import Arche.Lessons.FilterNet
import Arche.Lessons.Topology.MissingDistance

set_option autoImplicit false

/-!
The topology of countable complements on the real line. It has the same convergent sequences as the
discrete topology, so sequences do not determine a topology and do not test continuity. Filters are
families of sets (`FilterNet.Proper`), and `FilterNet.reaches F x` says that each open set around `x`
belongs to `F`. Mathlib's filters are not used.
-/

namespace Arche.Lessons.First.W4Topology.CountableComplements

open Set _root_.Topology Neighbourhoods AtAPoint MetricTopology Products SequencesSuffice
open Arche.FilterNet (Proper reaches Stages record)

universe u v

/-- The open sets are the empty set and the sets with a countable complement. -/
@[instance_reducible]
def cocountable : TopologicalSpace ℝ where
  IsOpen U := U = ∅ ∨ Uᶜ.Countable
  isOpen_univ := .inr (by simp)
  isOpen_inter U V := by
    rintro (rfl | hU) (rfl | hV)
    · simp
    · simp
    · simp
    · exact .inr (by rw [compl_inter]; exact hU.union hV)
  isOpen_sUnion S hS := by
    by_cases h : ∃ U ∈ S, Uᶜ.Countable
    · obtain ⟨U, hU, hc⟩ := h
      exact .inr (hc.mono (compl_subset_compl.2 (subset_sUnion_of_mem hU)))
    · refine .inl (sUnion_eq_empty.2 fun U hU => ?_)
      exact (hS U hU).resolve_right fun hc => h ⟨U, hU, hc⟩

theorem isOpen_iff (U : Set ℝ) : IsOpen[cocountable] U ↔ U = ∅ ∨ Uᶜ.Countable := Iff.rfl

theorem countable_compl {U : Set ℝ} (hU : IsOpen[cocountable] U) {x : ℝ} (hx : x ∈ U) :
    Uᶜ.Countable :=
  hU.resolve_left (nonempty_of_mem hx).ne_empty

/-- The real line is uncountable, since the interval `(0, 1)` is. -/
theorem real_uncountable : ¬ (univ : Set ℝ).Countable := fun h =>
  (Arche.Lessons.Topology.MissingDistance.intervalUncountable one_pos).1 (h.mono (subset_univ _))

/-- The complement of one point is uncountable. -/
theorem not_countable_compl_singleton (x : ℝ) : ¬ ({x}ᶜ : Set ℝ).Countable := fun h =>
  real_uncountable (by simpa using h.union (countable_singleton x))

/-- A one-point set is not open. -/
theorem not_isOpen_singleton (x : ℝ) : ¬ IsOpen[cocountable] {x} := fun h =>
  not_countable_compl_singleton x (countable_compl h rfl)

/-! ### Sequences -/

/-- A sequence that is equal to `x` from some place on converges to `x` for every topology. -/
theorem converges_of_eq {X : Type u} (t : TopologicalSpace X) {a : ℕ → X} {x : X}
    (h : ∃ N, ∀ n ≥ N, a n = x) : @ConvergesTo X t a x := by
  obtain ⟨N, hN⟩ := h
  exact fun U _ hx => ⟨N, fun n hn => by rwa [hN n hn]⟩

/-- Remove all `a n` that are different from `x`. -/
theorem converges_cocountable (a : ℕ → ℝ) (x : ℝ) :
    @ConvergesTo ℝ cocountable a x ↔ ∃ N, ∀ n ≥ N, a n = x := by
  refine ⟨fun h => ?_, converges_of_eq cocountable⟩
  have hU : IsOpen[cocountable] {y | y ∈ range a ∧ y ≠ x}ᶜ :=
    .inr (by rw [compl_compl]; exact (countable_range a).mono fun y hy => hy.1)
  obtain ⟨N, hN⟩ := h _ hU fun hx => hx.2 rfl
  exact ⟨N, fun n hn => by_contra fun hne => hN n hn ⟨⟨n, rfl⟩, hne⟩⟩

theorem converges_discrete (a : ℕ → ℝ) (x : ℝ) :
    @ConvergesTo ℝ ⊥ a x ↔ ∃ N, ∀ n ≥ N, a n = x :=
  ⟨fun h => h {x} trivial rfl, converges_of_eq ⊥⟩

/-! ### Where the argument breaks -/

/-- Countably many open sets around `x` have an open intersection, and it contains a strictly
smaller open set around `x`. -/
theorem countable_family {𝓒 : Set (Set ℝ)} (hc : 𝓒.Countable) {x : ℝ}
    (h : ∀ U ∈ 𝓒, IsOpen[cocountable] U ∧ x ∈ U) :
    IsOpen[cocountable] (⋂₀ 𝓒) ∧ ∃ V, IsOpen[cocountable] V ∧ x ∈ V ∧ V ⊂ ⋂₀ 𝓒 := by
  have hcount : (⋂₀ 𝓒)ᶜ.Countable := by
    rw [compl_sInter]
    refine (hc.image _).sUnion ?_
    rintro _ ⟨U, hU, rfl⟩
    exact countable_compl (h U hU).1 (h U hU).2
  refine ⟨.inr hcount, ?_⟩
  -- the intersection has a point `y ≠ x`, since otherwise the complement of `x` would be countable
  obtain ⟨y, hy, hyx⟩ : ∃ y ∈ ⋂₀ 𝓒, y ≠ x := by
    by_contra! hno
    exact not_countable_compl_singleton x
      (hcount.mono (compl_subset_compl.2 fun y hy => hno y hy))
  refine ⟨⋂₀ 𝓒 \ {y}, .inr ?_, ⟨fun U hU => (h U hU).2, hyx.symm⟩, sdiff_subset, ?_⟩
  · rw [Set.sdiff_eq, compl_inter, compl_compl]
    exact hcount.union (countable_singleton y)
  · exact fun hsub => (hsub hy).2 rfl

/-- So no point has a countable local base. -/
theorem no_countable_local_base (x : ℝ) : ¬ HasCountableLocalBase cocountable x := by
  rintro ⟨𝓑, hc, hB, hU⟩
  obtain ⟨_, V, hV, hxV, hlt⟩ := countable_family hc hB
  obtain ⟨B, hB', hBV⟩ := hU V hV hxV
  exact hlt.2 ((sInter_subset_of_mem hB').trans hBV)

/-! ### What is true: filters and nets -/

/-- The image of a filter: the sets whose inverse image belongs to it. -/
def image {X : Type u} {Y : Type v} (f : X → Y) (F : Set (Set X)) : Set (Set Y) :=
  {V | f ⁻¹' V ∈ F}

/-- The neighbourhoods of a point form a proper filter that converges to the point. -/
theorem nbhds_proper {X : Type u} (t : TopologicalSpace X) (x : X) :
    Proper {N | IsNbhd t x N} ∧ @reaches X t {N | IsNbhd t x N} x := by
  have h := threeRules_nbhd t
  exact ⟨⟨⟨h.nonempty x, fun hA hAB => h.larger x _ hA _ hAB, fun hA hB => h.inter x _ hA _ hB⟩,
    fun h0 => h.mem x _ h0⟩, fun U hU hx => ⟨U, hU, hx, subset_rfl⟩⟩

/-- Continuity at a point is tested by proper filters: use the filter of neighbourhoods. -/
theorem contAt_iff_filter {X : Type u} {Y : Type v} [t : TopologicalSpace X]
    [s : TopologicalSpace Y] (f : X → Y) (x : X) :
    ContAt t s f x ↔ ∀ F, Proper F → reaches F x → reaches (image f F) (f x) := by
  constructor
  · intro hf F hF hx V hV hxV
    obtain ⟨U, hU, hxU, hUV⟩ := hf V ⟨V, hV, hxV, subset_rfl⟩
    exact hF.1.enlarge (hx U hU hxU) hUV
  · rintro h N ⟨V, hV, hxV, hVN⟩
    obtain ⟨hp, hr⟩ := nbhds_proper t x
    exact (threeRules_nbhd t).larger x _ (h _ hp hr V hV hxV) _ (preimage_mono hVN)

/-- Continuity at a point is tested by nets: read the filter of neighbourhoods by a net. -/
theorem contAt_iff_net {X : Type u} {Y : Type v} [t : TopologicalSpace X]
    [s : TopologicalSpace Y] (f : X → Y) (x : X) :
    ContAt t s f x ↔ ∀ (I : Type u) [Preorder I] (η : I → X), Stages I →
      reaches (record η) x → reaches (record (f ∘ η)) (f x) := by
  constructor
  · intro hf I _ η _ hx V hV hxV
    obtain ⟨U, hU, hxU, hUV⟩ := hf V ⟨V, hV, hxV, subset_rfl⟩
    obtain ⟨i, hi⟩ := hx U hU hxU
    exact ⟨i, fun j hj => hUV (hi j hj)⟩
  · intro h
    refine (contAt_iff_filter f x).2 fun F hF hx V hV hxV => ?_
    obtain ⟨i, hi⟩ := h _ (Arche.FilterNet.readPoint F) (Arche.FilterNet.index hF)
      ((Arche.FilterNet.convergence hF x).2 hx) V hV hxV
    exact Arche.FilterNet.fromTail hF.1 ⟨i, hi⟩

/-- Certifies `top.filters.false-sequences-suffice.witness`. The identity from the topology of
countable complements to the discrete topology respects all limits of sequences and is not
continuous, so the claim is false. Countable families of open sets around a point do not shrink to
the point, and no point has a countable local base. The claim holds if `X` is first countable, and
for all spaces with proper filters or with nets in place of sequences. -/
theorem false_sequences_suffice :
    (∀ U : Set ℝ, IsOpen[cocountable] U ↔ U = ∅ ∨ Uᶜ.Countable) ∧
    (∀ (a : ℕ → ℝ) (x : ℝ), @ConvergesTo ℝ cocountable a x → @ConvergesTo ℝ ⊥ a x) ∧
    (IsOpen[(⊥ : TopologicalSpace ℝ)] {0} ∧ ¬ IsOpen[cocountable] {0} ∧
      ¬ Continuous[cocountable, ⊥] (id : ℝ → ℝ)) ∧
    (¬ ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y),
      (∀ (a : ℕ → X) (x : X), ConvergesTo a x → ConvergesTo (fun n => f (a n)) (f x)) →
        Continuous f) ∧
    (∀ (x : ℝ) (𝓒 : Set (Set ℝ)), 𝓒.Countable → (∀ U ∈ 𝓒, IsOpen[cocountable] U ∧ x ∈ U) →
      IsOpen[cocountable] (⋂₀ 𝓒) ∧ ∃ V, IsOpen[cocountable] V ∧ x ∈ V ∧ V ⊂ ⋂₀ 𝓒) ∧
    (∀ x, ¬ HasCountableLocalBase cocountable x) ∧
    ∀ (X : Type u) (Y : Type v) [t : TopologicalSpace X] [TopologicalSpace Y] (f : X → Y),
      (IsFirstCountable t →
        (∀ (a : ℕ → X) (x : X), ConvergesTo a x → ConvergesTo (fun n => f (a n)) (f x)) →
          Continuous f) ∧
      ((∀ F x, Proper F → reaches F x → reaches (image f F) (f x)) → Continuous f) ∧
      ((∀ (I : Type u) [Preorder I] (η : I → X) (x : X), Stages I →
        reaches (record η) x → reaches (record (f ∘ η)) (f x)) → Continuous f) := by
  have hseq : ∀ (a : ℕ → ℝ) (x : ℝ), @ConvergesTo ℝ cocountable a x → @ConvergesTo ℝ ⊥ a x :=
    fun a x h => (converges_discrete a x).2 ((converges_cocountable a x).1 h)
  have hid : ¬ Continuous[cocountable, ⊥] (id : ℝ → ℝ) := fun h =>
    not_isOpen_singleton 0 (@Continuous.isOpen_preimage _ _ cocountable ⊥ _ h {0} trivial)
  refine ⟨isOpen_iff, hseq, ⟨trivial, not_isOpen_singleton 0, hid⟩, fun h => ?_,
    fun x 𝓒 hc h => countable_family hc h, no_countable_local_base, ?_⟩
  · exact hid (@h ℝ ℝ cocountable ⊥ id hseq)
  · intro X Y t s f
    refine ⟨fun hX h => ?_, fun h => ?_, fun h => ?_⟩ <;> refine (continuous_iff t s f).2 fun x => ?_
    · exact (contAt_iff_seq (hX x) f).2 fun a => h a x
    · exact (contAt_iff_filter f x).2 fun F => h F x
    · exact (contAt_iff_net f x).2 fun I _ η => h I η x

/-! ### Two topologies on one set -/

/-- Half of Step 1: the filter of the neighbourhoods for `τ` converges for `σ`. -/
theorem open_of_filters {X : Type u} {σ τ : TopologicalSpace X}
    (h : ∀ F x, Proper F → @reaches X τ F x → @reaches X σ F x) {U : Set X}
    (hU : IsOpen[σ] U) : IsOpen[τ] U := by
  refine (isOpen_iff_isNbhd τ U).2 fun x hx => ?_
  obtain ⟨hp, hr⟩ := nbhds_proper τ x
  exact h _ x hp hr U hU hx

/-- Metric spaces are first countable: take the balls with the radii `1 / (n + 1)`. -/
theorem metric_firstCountable {X : Type u} {d : X → X → ℝ} (hd : IsMetric d) :
    IsFirstCountable (metricTopology d) := by
  intro x
  refine ⟨range fun n : ℕ => ball d x (1 / ((n : ℝ) + 1)), countable_range _, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    refine ⟨isOpen_ball hd x _, ?_⟩
    change d x x < 1 / ((n : ℝ) + 1)
    rw [(hd.eq_zero x x).2 rfl]
    positivity
  · intro U hU hx
    obtain ⟨r, hr, hrU⟩ := hU x hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
    exact ⟨_, ⟨n, rfl⟩, (ball_mono d x hn.le).trans hrU⟩

/-- Step 3: first countable topologies with the same convergent sequences have the same closed
sets. -/
theorem eq_of_sequences {X : Type u} {σ τ : TopologicalSpace X} (hσ : IsFirstCountable σ)
    (hτ : IsFirstCountable τ)
    (h : ∀ (a : ℕ → X) (x : X), @ConvergesTo X σ a x ↔ @ConvergesTo X τ a x) : σ = τ := by
  have closed : ∀ A : Set X, IsClosed[σ] A ↔ IsClosed[τ] A := fun A => by
    rw [@isClosed_iff_seq X σ hσ, @isClosed_iff_seq X τ hτ]
    simp only [h]
  apply TopologicalSpace.ext
  funext U
  refine propext ?_
  have := closed Uᶜ
  rwa [@isClosed_compl_iff X σ, @isClosed_compl_iff X τ] at this

/-- Certifies `x.top.filters.two-topologies.solution`. (a) A topology is determined by its
convergent proper filters. (b) It is not determined by its convergent sequences: for the discrete
topology and the topology of countable complements on the real line, a sequence converges to `x`
exactly if it is equal to `x` from some place on, and the topologies are different. (c) Two metrics
with the same convergent sequences give the same topology. -/
theorem two_topologies :
    (∀ (X : Type u) (σ τ : TopologicalSpace X),
      (∀ F x, Proper F → (@reaches X σ F x ↔ @reaches X τ F x)) → σ = τ) ∧
    ((∀ (a : ℕ → ℝ) (x : ℝ),
        (@ConvergesTo ℝ ⊥ a x ↔ ∃ N, ∀ n ≥ N, a n = x) ∧
        (@ConvergesTo ℝ cocountable a x ↔ ∃ N, ∀ n ≥ N, a n = x)) ∧
      (∀ U : Set ℝ, U.Nonempty → (IsOpen[cocountable] U ↔ Uᶜ.Countable)) ∧
      (⊥ : TopologicalSpace ℝ) ≠ cocountable ∧
      ¬ ∀ (X : Type) (σ τ : TopologicalSpace X),
        (∀ (a : ℕ → X) (x : X), @ConvergesTo X σ a x ↔ @ConvergesTo X τ a x) → σ = τ) ∧
    ∀ (X : Type u) (d e : X → X → ℝ), IsMetric d → IsMetric e →
      (∀ (a : ℕ → X) (x : X),
        @ConvergesTo X (metricTopology d) a x ↔ @ConvergesTo X (metricTopology e) a x) →
      metricTopology d = metricTopology e := by
  have hne : (⊥ : TopologicalSpace ℝ) ≠ cocountable := fun h =>
    not_isOpen_singleton 0 (h ▸ (trivial : IsOpen[(⊥ : TopologicalSpace ℝ)] {0}))
  refine ⟨fun X σ τ h => ?_, ⟨fun a x => ⟨converges_discrete a x, converges_cocountable a x⟩,
    fun U hU => ⟨fun h => h.resolve_left hU.ne_empty, .inr⟩, hne, fun h => ?_⟩,
    fun X d e hd he => eq_of_sequences (metric_firstCountable hd) (metric_firstCountable he)⟩
  · apply TopologicalSpace.ext
    funext U
    exact propext ⟨open_of_filters fun F x hF => (h F x hF).2,
      open_of_filters fun F x hF => (h F x hF).1⟩
  · exact hne (h ℝ ⊥ cocountable fun a x =>
      (converges_discrete a x).trans (converges_cocountable a x).symm)

end Arche.Lessons.First.W4Topology.CountableComplements
