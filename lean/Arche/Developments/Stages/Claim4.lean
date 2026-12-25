import Arche.Lessons.First.W4Topology.Nets
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.PNat.Interval
import Mathlib.Tactic

set_option autoImplicit false

open Set

namespace Arche.Developments.Stages.Claim4

/-!
Certificate for the claim `m4` of `dev.top.net.recover.stages`, stated in "What does a net
remember?".

`Stages I` says that `I` with its reflexive and transitive relation is a directed set, `record η` is
the family of all sets that contain `η j` for all `j` from some stage on, and `Proper F` says that
the family `F` is a proper filter: not empty, closed under larger sets and under intersections of
two members, and without the empty set.
-/

open Arche.FilterNet (Stages record Proper recordProper)
open Arche.Lessons.First.W4Topology.Nets (Converges)

/-- The sequence `1, 1/2, 1/3, 1/4, ...` -/
noncomputable def x (n : ℕ+) : ℝ := 1 / (n : ℝ)

/-- The places `2, 1, 4, 3, ...` -/
def swap (n : ℕ+) : ℕ+ := if (n : ℕ) % 2 = 1 then n + 1 else n - 1

theorem swap_coe (n : ℕ+) : (swap n : ℕ) = if (n : ℕ) % 2 = 1 then (n : ℕ) + 1 else n - 1 := by
  unfold swap
  split_ifs with h
  · rfl
  · have := n.pos
    rw [PNat.sub_coe, ite_eq_left]
    · rfl
    · rw [← PNat.coe_lt_coe, PNat.one_coe]
      omega

theorem swap_swap (n : ℕ+) : swap (swap n) = n := by
  apply PNat.coe_injective
  rw [swap_coe, swap_coe]
  have := n.pos
  split_ifs <;> omega

/-- A set belongs to the record of a sequence if it contains all terms with finitely many
exceptions. -/
theorem mem_record_iff {X : Type*} (y : ℕ+ → X) (S : Set X) :
    S ∈ record y ↔ {n | y n ∉ S}.Finite := by
  constructor
  · rintro ⟨i, hi⟩
    exact (finite_Ico 1 i).subset fun n hn =>
      ⟨show (1 : ℕ) ≤ n from n.pos, not_le.1 fun h => hn (hi n h)⟩
  · intro h
    obtain ⟨m, hm⟩ := h.bddAbove
    exact ⟨m + 1, fun j hj => by_contra fun hj' =>
      absurd ((PNat.lt_add_right m 1).trans_le hj) (not_lt.2 (hm hj'))⟩

/-- The claim `m4`. -/
theorem certificate :
    -- the record: all sets in which the net is from some stage on
    (∀ (I X : Type*) [Preorder I] (η : I → X) (S : Set X),
      S ∈ record η ↔ ∃ i, ∀ j ≥ i, η j ∈ S) ∧
    -- a net converges to `p` iff every open set around `p` belongs to its record
    (∀ (I X : Type*) [Preorder I] [TopologicalSpace X] (η : I → X) (p : X), Stages I →
      ((∀ U, IsOpen U → p ∈ U → ∃ i, ∀ j ≥ i, η j ∈ U) ↔ ∀ U, IsOpen U → p ∈ U → U ∈ record η)) ∧
    -- the record of a net is a proper filter
    (∀ (I X : Type*) [Preorder I] (η : I → X), Stages I → Proper (record η)) ∧
    -- the second sequence is `1/2, 1, 1/4, 1/3, ...`: neighbours are exchanged in pairs
    ((∀ k : ℕ+, x (swap (2 * k)) = 1 / (2 * (k : ℝ) - 1) ∧
        ∀ n : ℕ+, (n : ℕ) + 1 = 2 * k → x (swap n) = 1 / (2 * (k : ℝ))) ∧
      x (swap 1) = 1 / 2 ∧ x (swap 2) = 1 ∧ x (swap 3) = 1 / 4 ∧ x (swap 4) = 1 / 3 ∧
      x ≠ fun n => x (swap n)) ∧
    -- both have the same record: the sets that contain `1/n` with finitely many exceptions
    record x = {S | {n : ℕ+ | 1 / (n : ℝ) ∉ S}.Finite} ∧
    record (fun n => x (swap n)) = record x := by
  have h1 : (swap 1 : ℕ) = 2 := swap_coe 1
  have h2 : (swap 2 : ℕ) = 1 := swap_coe 2
  have h3 : (swap 3 : ℕ) = 4 := swap_coe 3
  have h4 : (swap 4 : ℕ) = 3 := swap_coe 4
  refine ⟨fun _ _ _ _ _ => Iff.rfl, fun _ _ _ _ _ _ _ => Iff.rfl,
    fun _ _ _ η h => recordProper h η, ⟨fun k => ⟨?_, fun n hn => ?_⟩, ?_, ?_, ?_, ?_, fun h => ?_⟩,
    ?_, ?_⟩
  · have : (swap (2 * k) : ℕ) + 1 = 2 * k := by
      rw [swap_coe]
      have := k.pos
      rw [PNat.mul_coe, show ((2 : ℕ+) : ℕ) = 2 from rfl]
      split_ifs <;> omega
    have : ((swap (2 * k) : ℕ) : ℝ) + 1 = 2 * k := by exact_mod_cast this
    rw [x, ← this, add_sub_cancel_right]
  · have : (swap n : ℕ) = 2 * k := by rw [swap_coe]; split_ifs <;> omega
    rw [x, this]
    push_cast
    rfl
  · rw [x, h1]; norm_num
  · rw [x, h2]; norm_num
  · rw [x, h3]; norm_num
  · rw [x, h4]; norm_num
  · have := congrFun h 1
    simp only [x, h1] at this
    norm_num at this
  · ext S
    exact mem_record_iff x S
  · ext S
    rw [mem_record_iff, mem_record_iff]
    have e : {n | x (swap n) ∉ S} = swap ⁻¹' {n | x n ∉ S} := rfl
    have inj : Function.Injective swap := Function.LeftInverse.injective swap_swap
    have sur : Function.Surjective swap := Function.RightInverse.surjective swap_swap
    rw [e]
    exact ⟨fun h => image_preimage_eq {n | x n ∉ S} sur ▸ h.image swap,
      fun h => h.preimage inj.injOn⟩

end Arche.Developments.Stages.Claim4
