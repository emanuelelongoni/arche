import Arche.Lessons.First.W4Topology.ManyCoordinates
import Mathlib.Data.PNat.Basic
import Mathlib.Topology.Constructions

set_option autoImplicit false

namespace Arche.Developments.SequencesSee.Claim1

/-!
Certificate for the claim `m1` of `dev.top.filters.first-countable.a-lamp-for-every-number`, stated
in the opening, the section "The space of all pictures" and its pause.

A picture is a function to `Bool`, where `true` is 1 (the lamp is on) and `false` is 0. `Bool` is
discrete and the pictures carry Mathlib's product topology. The certificates of this reading use the
following definitions of the lessons:

* `ConvergesTo a x`: each open set around `x` contains all terms of `a` from some number on.
* `A`: the pictures `x : ℝ → Bool` for which the set of all `t` with `x t = true` is countable.
* `one`: the picture with all lamps on, called `u` in the text.
-/

open Set Topology
open Arche.Lessons.First.W4Topology.Products (ConvergesTo convergesTo_iff)
open Arche.Lessons.First.W4Topology.ManyCoordinates (A one eventually_eq one_mem_closure limit_mem
  one_notMem)
open Arche.Lessons.First.W4Topology.CountableComplements (converges_of_eq real_uncountable)

open Classical in
/-- The picture in which exactly the lamps with the property `P` are on. -/
noncomputable def picture {ι : Type*} (P : ι → Prop) : ι → Bool := fun t => decide (P t)

theorem picture_true {ι : Type*} {P : ι → Prop} {t : ι} : picture P t = true ↔ P t := by
  simp [picture]

theorem picture_false {ι : Type*} {P : ι → Prop} {t : ι} : picture P t = false ↔ ¬ P t := by
  simp [picture]

/-- The open sets of pictures: the inspector looks at finitely many lamps. -/
theorem isOpen_iff {ι : Type*} (U : Set (ι → Bool)) :
    IsOpen U ↔ ∀ x ∈ U, ∃ s : Finset ι, ∀ y : ι → Bool, (∀ t ∈ s, y t = x t) → y ∈ U := by
  rw [isOpen_pi_iff]
  constructor
  · intro h x hx
    obtain ⟨s, v, hv, hs⟩ := h x hx
    exact ⟨s, fun y hy => hs fun t ht => by rw [hy t ht]; exact (hv t ht).2⟩
  · intro h x hx
    obtain ⟨s, hs⟩ := h x hx
    exact ⟨s, fun t => {x t}, fun t _ => ⟨isOpen_discrete _, rfl⟩, fun y hy => hs y hy⟩

/-- The pictures that agree with `x` at finitely many given lamps form an open set. -/
theorem isOpen_agree {ι : Type*} (x : ι → Bool) (s : Finset ι) :
    IsOpen {y : ι → Bool | ∀ t ∈ s, y t = x t} :=
  (isOpen_iff _).2 fun _ hy => ⟨s, fun _ hz t ht => (hz t ht).trans (hy t ht)⟩

/-- A sequence of pictures converges if and only if each lamp finally stays as in the limit. -/
theorem converges_iff {ι : Type*} (a : ℕ → ι → Bool) (x : ι → Bool) :
    ConvergesTo a x ↔ ∀ t, ∃ N, ∀ n ≥ N, a n t = x t :=
  (convergesTo_iff a x).trans
    (forall_congr' fun _ => ⟨eventually_eq, converges_of_eq inferInstance⟩)

/-- A point is in the closure of a set if and only if every open set around it meets the set. -/
theorem mem_closure_iff_open {X : Type*} [TopologicalSpace X] (B : Set X) (x : X) :
    x ∈ closure B ↔ ∀ U, IsOpen U → x ∈ U → ∃ y ∈ U, y ∈ B :=
  mem_closure_iff

/-- For a sequence of pictures there is one lamp that is off in all those that belong to `A`. -/
theorem exists_off (a : ℕ → ℝ → Bool) : ∃ t, ∀ n, a n ∈ A → a n t = false := by
  have hc : (⋃ n ∈ {n | a n ∈ A}, {t | a n t = true}).Countable :=
    (to_countable _).biUnion fun n hn => hn
  by_contra! h
  refine real_uncountable (hc.mono fun t _ => ?_)
  obtain ⟨n, hn, ht⟩ := h t
  exact mem_iUnion₂.2 ⟨n, hn, by simpa using ht⟩

/-- The claim `m1`. -/
theorem certificate :
    -- the open sets
    (∀ U : Set (ℝ → Bool), IsOpen U ↔
      ∀ x ∈ U, ∃ s : Finset ℝ, ∀ y : ℝ → Bool, (∀ t ∈ s, y t = x t) → y ∈ U) ∧
    -- `u` lies in the closure of `A`: every open set around it contains a point of `A`
    (one ∈ closure A ∧ ∀ U : Set (ℝ → Bool), IsOpen U → one ∈ U → ∃ y ∈ U, y ∈ A) ∧
    -- for every sequence in `A` there is a lamp that is off in all members
    (∀ a : ℕ → ℝ → Bool, (∀ n, a n ∈ A) → ∃ t, ∀ n, a n t = false) ∧
    -- no sequence in `A` converges to `u`
    (∀ a : ℕ → ℝ → Bool, (∀ n, a n ∈ A) → ¬ ConvergesTo a one) ∧
    -- `A` contains the limits of its sequences, and is not closed
    (∀ (a : ℕ → ℝ → Bool) (x : ℝ → Bool), (∀ n, a n ∈ A) → ConvergesTo a x → x ∈ A) ∧
    ¬ IsClosed A ∧
    -- convergence means that each lamp finally stays as it is in the limit
    (∀ (a : ℕ → ℝ → Bool) (x : ℝ → Bool),
      ConvergesTo a x ↔ ∀ t, ∃ N, ∀ n ≥ N, a n t = x t) ∧
    -- lamps for 1, 2, 3, ...: the pictures with exactly 1, ..., n on converge to "all on"
    ConvergesTo (fun n : ℕ => picture fun k : ℕ+ => (k : ℕ) ≤ n) (fun _ => true) := by
  refine ⟨isOpen_iff, ⟨one_mem_closure, (mem_closure_iff_open _ _).1 one_mem_closure⟩,
    fun a ha => ?_, fun a ha h => one_notMem (limit_mem ha h), fun a x => limit_mem,
    fun h => one_notMem (h.closure_subset one_mem_closure), converges_iff,
    (converges_iff _ _).2 fun k => ⟨k, fun n hn => picture_true.2 hn⟩⟩
  obtain ⟨t, ht⟩ := exists_off a
  exact ⟨t, fun n => ht n (ha n)⟩

end Arche.Developments.SequencesSee.Claim1
