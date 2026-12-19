import Mathlib

set_option autoImplicit false

/-! All step IDs below refer to grp.solvable.closure-properties.proof-derived-series-functorial,
proving grp.solvable.closure-properties with condition (a) of grp.solvable.solvable-group. -/

namespace Arche.Lessons.Solvable.DerivedSeries

open Subgroup
open scoped commutatorElement

universe u v

/-- grp.solvable.derived-series. Interpret this number only under condition (a). -/
noncomputable def derivedLength (G : Type u) [Group G] : ℕ :=
  sInf {n | Subgroup.derivedSeries G n = ⊥}

variable {G : Type u} [Group G] {K : Type v} [Group K]

private theorem least {n : ℕ} (h : Subgroup.derivedSeries G n = ⊥) : derivedLength G ≤ n :=
  Nat.sInf_le (s := {i | Subgroup.derivedSeries G i = ⊥}) h

/-- grp.solvable.derived-series, conventions used from subgroup-series through summary. -/
theorem series_conventions (G : Type u) [Group G] :
    Subgroup.derivedSeries G 0 = ⊤ ∧
    (∀ i, Subgroup.derivedSeries G (i + 1) = closure
      {z | ∃ x ∈ Subgroup.derivedSeries G i, ∃ y ∈ Subgroup.derivedSeries G i, x * y * x⁻¹ * y⁻¹ = z}) ∧
    ((∃ n, Subgroup.derivedSeries G n = ⊥) →
      Subgroup.derivedSeries G (derivedLength G) = ⊥ ∧
      (∀ i < derivedLength G, Subgroup.derivedSeries G i ≠ ⊥) ∧
      (derivedLength G = 0 ↔ (⊤ : Subgroup G) = ⊥)) := by
  refine ⟨rfl, fun _ => rfl, fun h => ?_⟩
  have hit : Subgroup.derivedSeries G (derivedLength G) = ⊥ :=
    Nat.sInf_mem (s := {i | Subgroup.derivedSeries G i = ⊥}) h
  refine ⟨hit, fun _ hi he => (Nat.not_le_of_lt hi) (least he), ?_⟩
  constructor
  · intro e
    rw [e, Subgroup.derivedSeries_zero] at hit
    exact hit
  · intro e
    exact Nat.eq_zero_of_le_zero (least (n := 0) (Subgroup.derivedSeries_zero G |>.trans e))

/-- Closure proof, extension boundary cases m = 0 and k = 0. -/
theorem zero_cases (N : Subgroup G) [N.Normal]
    (hq : ∃ n, Subgroup.derivedSeries (G ⧸ N) n = ⊥) (hn : ∃ n, Subgroup.derivedSeries N n = ⊥) :
    (derivedLength (G ⧸ N) = 0 ↔ N = ⊤) ∧ (derivedLength N = 0 ↔ N = ⊥) := by
  rw [((series_conventions _).2.2 hq).2.2, ((series_conventions _).2.2 hn).2.2]
  constructor
  · have e := (⊤ : Subgroup G).map_eq_bot_iff (f := QuotientGroup.mk' N)
    rw [map_top_of_surjective _ (QuotientGroup.mk'_surjective N), QuotientGroup.ker_mk',
      top_le_iff] at e
    exact e
  · have e := (⊤ : Subgroup N).map_eq_bot_iff_of_injective N.subtype_injective
    rw [Subgroup.map_top, range_subtype] at e
    exact e.symm

/-- grp.solvable.closure-properties.proof-derived-series-functorial, transport.
Push and lift generators along the subtype, where the operations agree definitionally. -/
theorem transport {H : Subgroup G} (A : Subgroup H) :
    ⁅A, A⁆.map H.subtype = ⁅A.map H.subtype, A.map H.subtype⁆ := by
  have forward : ⁅A, A⁆.map H.subtype ≤ ⁅A.map H.subtype, A.map H.subtype⁆ := by
    rw [map_le_iff_le_comap, commutator_le]
    intro x hx y hy
    exact commutator_mem_commutator (mem_map_of_mem H.subtype hx) (mem_map_of_mem H.subtype hy)
  have backward : ⁅A.map H.subtype, A.map H.subtype⁆ ≤ ⁅A, A⁆.map H.subtype := by
    apply commutator_le.mpr
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨⁅x, y⁆, commutator_mem_commutator hx hy, rfl⟩
  exact le_antisymm forward backward

/-- grp.solvable.closure-properties.proof-derived-series-functorial, subgroup-series (i). -/
theorem contained {H K : Subgroup G} (h : H ≤ K) (i : ℕ) :
    (Subgroup.derivedSeries H i).map H.subtype ≤ (Subgroup.derivedSeries K i).map K.subtype := by
  induction i with
  | zero => simpa only [Subgroup.derivedSeries_zero, Subgroup.map_top, range_subtype] using h
  | succ i ih =>
    rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_succ, transport, transport,
      commutator_le]
    intro x hx y hy
    exact commutator_mem_commutator (ih hx) (ih hy)

/-- Closure proof, subgroup-series (i). The comap contains all generators. -/
theorem subgroup_series (H : Subgroup G) (i : ℕ) :
    (Subgroup.derivedSeries H i).map H.subtype ≤ Subgroup.derivedSeries G i := by
  induction i with
  | zero => exact le_top
  | succ i ih =>
    rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_succ, map_le_iff_le_comap, commutator_le]
    intro x hx y hy
    exact commutator_mem_commutator (ih (mem_map_of_mem H.subtype hx))
      (ih (mem_map_of_mem H.subtype hy))

/-- Closure proof, identity of grp.solvable.commutator. -/
theorem image_commutator (f : G →* K) (x y : G) :
    f (x * y * x⁻¹ * y⁻¹) = f x * f y * (f x)⁻¹ * (f y)⁻¹ := by
  rw [map_mul, map_mul, map_mul, map_inv, map_inv]

/-- Closure proof, push via the inverse image of the target subgroup. -/
theorem push (f : G →* K) (A : Subgroup G) :
    ⁅A, A⁆.map f ≤ ⁅A.map f, A.map f⁆ := by
  rw [map_le_iff_le_comap, commutator_le]
  intro x hx y hy
  change f (x * y * x⁻¹ * y⁻¹) ∈ ⁅A.map f, A.map f⁆
  rw [image_commutator]
  exact commutator_mem_commutator (mem_map_of_mem f hx) (mem_map_of_mem f hy)

/-- Closure proof, lift generators by choosing two preimages in A. -/
theorem lift (f : G →* K) (A : Subgroup G) :
    ⁅A.map f, A.map f⁆ ≤ ⁅A, A⁆.map f := by
  apply commutator_le.mpr
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact ⟨⁅x, y⁆, commutator_mem_commutator hx hy, image_commutator f x y⟩

private theorem step (f : G →* K) (A : Subgroup G) :
    ⁅A, A⁆.map f = ⁅A.map f, A.map f⁆ :=
  le_antisymm (push f A) (lift f A)

/-- Closure proof, image-series (ii), including non-surjective maps. -/
theorem image_series (f : G →* K) (i : ℕ) :
    (Subgroup.derivedSeries G i).map f = (Subgroup.derivedSeries f.range i).map f.range.subtype := by
  induction i with
  | zero => rw [Subgroup.derivedSeries_zero, Subgroup.derivedSeries_zero, Subgroup.map_top, Subgroup.map_top, range_subtype]
  | succ i ih => rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_succ, step, step, ih]

/-- Closure proof, image-series for the quotient projection. -/
theorem quotient_series (N : Subgroup G) [N.Normal] (i : ℕ) :
    (Subgroup.derivedSeries G i).map (QuotientGroup.mk' N) = Subgroup.derivedSeries (G ⧸ N) i := by
  induction i with
  | zero => exact map_top_of_surjective _ (QuotientGroup.mk'_surjective N)
  | succ i ih => rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_succ, step, ih]

/-- Closure proof, into-kernel. Only push is needed at each successor. -/
theorem into_kernel (N : Subgroup G) [N.Normal] {m : ℕ}
    (hm : Subgroup.derivedSeries (G ⧸ N) m = ⊥) : Subgroup.derivedSeries G m ≤ N := by
  let π := QuotientGroup.mk' N
  have forward (i : ℕ) : (Subgroup.derivedSeries G i).map π ≤ Subgroup.derivedSeries (G ⧸ N) i := by
    induction i with
    | zero => exact le_top
    | succ i ih =>
      rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_succ]
      exact (push π _).trans (commutator_le.mpr fun _ hx _ hy =>
        commutator_mem_commutator (ih hx) (ih hy))
  have e := ((Subgroup.derivedSeries G m).map_eq_bot_iff (f := π)).mp
    (eq_bot_iff.mpr ((forward m).trans_eq hm))
  exact e.trans_eq (QuotientGroup.ker_mk' N)

/-- grp.solvable.closure-properties.proof-derived-series-functorial, reindex by taking the next derived subgroup on each side. -/
theorem reindex (G : Type u) [Group G] (m k : ℕ) :
    (Subgroup.derivedSeries (Subgroup.derivedSeries G m) k).map (Subgroup.derivedSeries G m).subtype =
      Subgroup.derivedSeries G (m + k) := by
  induction k with
  | zero => rw [Subgroup.derivedSeries_zero, Subgroup.map_top, range_subtype, Nat.add_zero]
  | succ k ih =>
    rw [Nat.add_succ m k, Subgroup.derivedSeries_succ, Subgroup.derivedSeries_succ, transport, ih]

/-- grp.solvable.closure-properties, steps subgroups, images, extension and summary. -/
theorem closure_properties (G : Type u) [Group G] :
    (∀ H : Subgroup G, (∃ n, Subgroup.derivedSeries G n = ⊥) →
        (∃ n, Subgroup.derivedSeries H n = ⊥) ∧ derivedLength H ≤ derivedLength G) ∧
    ((∀ (K : Type v) [Group K] (f : G →* K), (∃ n, Subgroup.derivedSeries G n = ⊥) →
        (∃ n, Subgroup.derivedSeries f.range n = ⊥) ∧ derivedLength f.range ≤ derivedLength G) ∧
      (∀ (N : Subgroup G) [N.Normal], (∃ n, Subgroup.derivedSeries G n = ⊥) →
        (∃ n, Subgroup.derivedSeries (G ⧸ N) n = ⊥) ∧ derivedLength (G ⧸ N) ≤ derivedLength G)) ∧
    (∀ (N : Subgroup G) [N.Normal],
      (∃ n, Subgroup.derivedSeries N n = ⊥) → (∃ n, Subgroup.derivedSeries (G ⧸ N) n = ⊥) →
      (∃ n, Subgroup.derivedSeries G n = ⊥) ∧ derivedLength G ≤ derivedLength N + derivedLength (G ⧸ N)) ∧
    (∀ (N : Subgroup G) [N.Normal],
      ((∃ n, Subgroup.derivedSeries G n = ⊥) ↔
        (∃ n, Subgroup.derivedSeries N n = ⊥) ∧ (∃ n, Subgroup.derivedSeries (G ⧸ N) n = ⊥)) ∧
      ((∃ n, Subgroup.derivedSeries G n = ⊥) →
        max (derivedLength N) (derivedLength (G ⧸ N)) ≤ derivedLength G ∧
        derivedLength G ≤ derivedLength N + derivedLength (G ⧸ N))) := by
  have subgroups : ∀ H : Subgroup G, (∃ n, Subgroup.derivedSeries G n = ⊥) →
        (∃ n, Subgroup.derivedSeries H n = ⊥) ∧ derivedLength H ≤ derivedLength G := by
    intro H hg
    have hit := ((series_conventions G).2.2 hg).1
    have e := ((Subgroup.derivedSeries H (derivedLength G)).map_eq_bot_iff_of_injective
      H.subtype_injective).mp (eq_bot_iff.mpr ((subgroup_series H _).trans_eq hit))
    exact ⟨⟨_, e⟩, least e⟩
  have images : (∀ (K : Type v) [Group K] (f : G →* K), (∃ n, Subgroup.derivedSeries G n = ⊥) →
        (∃ n, Subgroup.derivedSeries f.range n = ⊥) ∧ derivedLength f.range ≤ derivedLength G) ∧
      (∀ (N : Subgroup G) [N.Normal], (∃ n, Subgroup.derivedSeries G n = ⊥) →
        (∃ n, Subgroup.derivedSeries (G ⧸ N) n = ⊥) ∧ derivedLength (G ⧸ N) ≤ derivedLength G) := by
    constructor
    · intro K _ f hg
      have e := (image_series f (derivedLength G)).symm
      rw [((series_conventions G).2.2 hg).1, Subgroup.map_bot] at e
      have hit := (map_eq_bot_iff_of_injective _ f.range.subtype_injective).mp e
      exact ⟨⟨_, hit⟩, least hit⟩
    · intro N _ hg
      have e := (quotient_series N (derivedLength G)).symm
      rw [((series_conventions G).2.2 hg).1, Subgroup.map_bot] at e
      exact ⟨⟨_, e⟩, least e⟩
  have extension : ∀ (N : Subgroup G) [N.Normal],
      (∃ n, Subgroup.derivedSeries N n = ⊥) → (∃ n, Subgroup.derivedSeries (G ⧸ N) n = ⊥) →
      (∃ n, Subgroup.derivedSeries G n = ⊥) ∧ derivedLength G ≤ derivedLength N + derivedLength (G ⧸ N) := by
    intro N _ hn hq
    let m := derivedLength (G ⧸ N)
    let k := derivedLength N
    have h : Subgroup.derivedSeries G m ≤ N := into_kernel N ((series_conventions _).2.2 hq).1
    have bound := contained h k
    rw [reindex, show Subgroup.derivedSeries N k = ⊥ from ((series_conventions N).2.2 hn).1,
      Subgroup.map_bot] at bound
    have hit := eq_bot_iff.mpr bound
    exact ⟨⟨_, hit⟩, (least hit).trans_eq (Nat.add_comm m k)⟩
  have summary : ∀ (N : Subgroup G) [N.Normal],
      ((∃ n, Subgroup.derivedSeries G n = ⊥) ↔
        (∃ n, Subgroup.derivedSeries N n = ⊥) ∧ (∃ n, Subgroup.derivedSeries (G ⧸ N) n = ⊥)) ∧
      ((∃ n, Subgroup.derivedSeries G n = ⊥) →
        max (derivedLength N) (derivedLength (G ⧸ N)) ≤ derivedLength G ∧
        derivedLength G ≤ derivedLength N + derivedLength (G ⧸ N)) := by
    intro N _
    refine ⟨⟨fun hg => ⟨(subgroups N hg).1, (images.2 N hg).1⟩,
      fun h => (extension N h.1 h.2).1⟩, fun hg => ?_⟩
    obtain ⟨hn, ln⟩ := subgroups N hg
    obtain ⟨hq, lq⟩ := images.2 N hg
    exact ⟨max_le ln lq, (extension N hn hq).2⟩
  exact ⟨subgroups, images, extension, summary⟩

end Arche.Lessons.Solvable.DerivedSeries
