import Arche.Developments.SequencesSee.Claim1
import Mathlib.Data.PNat.Interval

set_option autoImplicit false

namespace Arche.Developments.SequencesSee.Claim2

/-!
Certificate for the claim `m2` of `dev.top.filters.first-countable.a-lamp-for-every-number`, stated
in the section "Where a sequence is enough", its pause and the proof "One point from each set".

From the lessons:

* `IsLocalBase t x 𝓑`: the members of `𝓑` are open sets around `x`, and every open set around `x`
  contains one of them.
* `HasCountableLocalBase t x`: there is a countable (finite or infinite) local base at `x`.
* `IsFirstCountable t`: every point has a countable local base.

The sets `B n` and `V n` are counted from 0.
-/

open Set Topology
open Arche.Lessons.First.W4Topology.Products (ConvergesTo)
open Arche.Lessons.First.W4Topology.SequencesSuffice
open Arche.Lessons.First.W4Topology.AtAPoint (ContAt continuous_iff)
open Claim1

universe u v

/-- `f` is continuous at `x`: for every open set `W` around `f x` some open set around `x` is sent
into `W`. -/
def ContinuousAtPoint {X : Type u} {Z : Type v} [TopologicalSpace X] [TopologicalSpace Z]
    (f : X → Z) (x : X) : Prop :=
  ∀ W, IsOpen W → f x ∈ W → ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, f y ∈ W

theorem continuousAtPoint_iff {X : Type u} {Z : Type v} [t : TopologicalSpace X]
    [s : TopologicalSpace Z] (f : X → Z) (x : X) : ContinuousAtPoint f x ↔ ContAt t s f x := by
  constructor
  · rintro h N ⟨W, hW, hx, hWN⟩
    obtain ⟨U, hU, hxU, hUW⟩ := h W hW hx
    exact ⟨U, hU, hxU, fun y hy => hWN (hUW y hy)⟩
  · intro h W hW hx
    obtain ⟨U, hU, hxU, hUW⟩ := h W ⟨W, hW, hx, Subset.rfl⟩
    exact ⟨U, hU, hxU, fun y hy => hUW hy⟩

/-- A function is continuous if and only if it is continuous at every point. -/
theorem continuous_iff_point {X : Type u} {Z : Type v} [t : TopologicalSpace X]
    [s : TopologicalSpace Z] (f : X → Z) : Continuous f ↔ ∀ x, ContinuousAtPoint f x :=
  (continuous_iff t s f).trans (forall_congr' fun x => (continuousAtPoint_iff f x).symm)

/-- A countable local base can be listed, if necessary with repetitions. -/
theorem listed {X : Type u} [t : TopologicalSpace X] (x : X) :
    HasCountableLocalBase t x ↔ ∃ B : ℕ → Set X, IsLocalBase t x (range B) := by
  constructor
  · rintro ⟨𝓑, hc, h⟩
    obtain ⟨B₀, hB₀, _⟩ := h.2 univ isOpen_univ trivial
    obtain ⟨B, rfl⟩ := hc.exists_eq_range ⟨B₀, hB₀⟩
    exact ⟨B, h⟩
  · rintro ⟨B, h⟩
    exact ⟨_, countable_range B, h⟩

/-- One point from each of the shrinking sets. -/
theorem one_from_each {X : Type u} [t : TopologicalSpace X] {x : X} {B : ℕ → Set X}
    (h : IsLocalBase t x (range B)) {a : ℕ → X} (ha : ∀ n, a n ∈ ⋂ k ≤ n, B k) :
    ConvergesTo a x := by
  intro U hU hx
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := h.2 U hU hx
  exact ⟨k, fun n hn => hk (mem_iInter₂.1 (ha n) k hn)⟩

/-- The pictures of lamps for 1, 2, 3, ... that agree with `x` at the lamps 1, ..., n. -/
def agree (x : ℕ+ → Bool) (n : ℕ) : Set (ℕ+ → Bool) := {y | ∀ k : ℕ+, (k : ℕ) ≤ n → y k = x k}

/-- They form a local base at `x`; the sets for `n ≥ 1` are enough. -/
theorem agree_localBase (x : ℕ+ → Bool) :
    IsLocalBase inferInstance x (range fun n : ℕ => agree x (n + 1)) := by
  constructor
  · rintro _ ⟨n, rfl⟩
    refine ⟨(isOpen_iff _).2 fun y hy => ⟨Finset.Icc 1 (Nat.succPNat n), fun z hz k hk => ?_⟩,
      fun _ _ => rfl⟩
    exact (hz k (Finset.mem_Icc.2 ⟨k.pos, PNat.coe_le_coe _ _ |>.1 hk⟩)).trans (hy k hk)
  · intro U hU hx
    obtain ⟨s, hs⟩ := (isOpen_iff U).1 hU x hx
    refine ⟨_, ⟨s.sup (fun k => (k : ℕ)), rfl⟩, fun y hy => hs y fun k hk => hy k ?_⟩
    exact (Finset.le_sup (f := fun k : ℕ+ => (k : ℕ)) hk).trans (Nat.le_succ _)

/-- The claim `m2`. -/
theorem certificate :
    -- a countable local base can be listed, and one point from each `V n` gives a limit
    (∀ (X : Type u) [t : TopologicalSpace X] (x : X),
      (HasCountableLocalBase t x ↔ ∃ B : ℕ → Set X, IsLocalBase t x (range B)) ∧
      ∀ B : ℕ → Set X, IsLocalBase t x (range B) → ∀ V : ℕ → Set X, (∀ n, V n = ⋂ k ≤ n, B k) →
        (∀ n, IsOpen (V n) ∧ x ∈ V n ∧ V (n + 1) ⊆ V n) ∧
        ∀ a : ℕ → X, (∀ n, a n ∈ V n) → ConvergesTo a x) ∧
    -- closure and continuity, at a point with a countable local base
    (∀ (X : Type u) [t : TopologicalSpace X] (x : X), HasCountableLocalBase t x →
      (∀ B : Set X, x ∈ closure B ↔ ∃ a : ℕ → X, (∀ n, a n ∈ B) ∧ ConvergesTo a x) ∧
      ∀ (Z : Type v) [TopologicalSpace Z] (f : X → Z), ContinuousAtPoint f x ↔
        ∀ a : ℕ → X, ConvergesTo a x → ConvergesTo (fun n => f (a n)) (f x)) ∧
    -- closed sets, if every point has a countable local base
    (∀ (X : Type u) [t : TopologicalSpace X], IsFirstCountable t → ∀ B : Set X,
      IsClosed B ↔ ∀ (a : ℕ → X) (x : X), (∀ n, a n ∈ B) → ConvergesTo a x → x ∈ B) ∧
    -- the halves that hold in every space
    (∀ (X : Type u) [TopologicalSpace X] (x : X) (a : ℕ → X), ConvergesTo a x →
      (∀ B : Set X, (∀ n, a n ∈ B) → x ∈ closure B) ∧
      ∀ (Z : Type v) [TopologicalSpace Z] (f : X → Z), ContinuousAtPoint f x →
        ConvergesTo (fun n => f (a n)) (f x)) ∧
    -- lamps for 1, 2, 3, ...
    ∀ x : ℕ+ → Bool, IsLocalBase inferInstance x (range fun n : ℕ => agree x (n + 1)) := by
  refine ⟨fun X t x => ⟨listed x, ?_⟩, fun X t x h => ⟨mem_closure_iff_seq h, fun Z _ f =>
    (continuousAtPoint_iff f x).trans (contAt_iff_seq h f)⟩, fun X t h => isClosed_iff_seq h,
    fun X _ x a ha => ⟨fun B hB => mem_closure_of_seq hB ha, fun Z _ f hf =>
      seq_of_contAt ((continuousAtPoint_iff f x).1 hf) ha⟩, agree_localBase⟩
  intro B hB V hV
  obtain rfl : V = fun n => ⋂ k ≤ n, B k := funext hV
  refine ⟨fun n => ⟨(finite_Iic n).isOpen_biInter fun k _ => (hB.1 _ ⟨k, rfl⟩).1,
    mem_iInter₂.2 fun k _ => (hB.1 _ ⟨k, rfl⟩).2,
    fun y hy => mem_iInter₂.2 fun k hk => mem_iInter₂.1 hy k (Nat.le_succ_of_le hk)⟩,
    fun a ha => one_from_each hB ha⟩

end Arche.Developments.SequencesSee.Claim2
