import Arche.Lessons.First.W4Topology.Nets
import Mathlib.Data.PNat.Basic
import Mathlib.Order.Sum.Order

set_option autoImplicit false

namespace Arche.Developments.Stages.Claim2

/-!
Certificate for the claim `m2` of `dev.top.net.recover.stages`, stated in "Stages" and in the proof
after the definition of convergence.

A `Preorder` is a relation `≤` that is reflexive and transitive. `Stages I` says that `I` is not
empty and that any two elements have a common later one, so that `I` is a directed set. A net is a
function on `I`, and `Converges η x` says that for every open set `U` that contains `x` there is a
stage `i` with `η j ∈ U` for all `j ≥ i`; for this neither of the two properties is asked.
-/

open Arche.FilterNet (Stages)
open Arche.Lessons.First.W4Topology.Nets (Converges limits_meet)

/-- Two sequences of stages side by side: `a 1, a 2, ...` and `b 1, b 2, ...` -/
abbrev Fork : Type := ℕ+ ⊕ ℕ+

/-- The stage `a n`. -/
abbrev a (n : ℕ+) : Fork := .inl n

/-- The stage `b n`. -/
abbrev b (n : ℕ+) : Fork := .inr n

/-- The value `0` at each `a n` and the value `1` at each `b n`. -/
def value : Fork → ℝ := Sum.elim (fun _ => 0) fun _ => 1

/-- The claim `m2`. -/
theorem certificate :
    -- the order of the two sequences side by side
    ((∀ m n, a m ≤ a n ↔ m ≤ n) ∧ (∀ m n, b m ≤ b n ↔ m ≤ n) ∧
      ∀ m n, ¬ a m ≤ b n ∧ ¬ b m ≤ a n) ∧
    -- it is reflexive and transitive, and not directed
    ((∀ i : Fork, i ≤ i) ∧ (∀ i j k : Fork, i ≤ j → j ≤ k → i ≤ k) ∧ ¬ Stages Fork) ∧
    -- the family converges to `0` and to `1`
    ((∀ n, value (a n) = 0 ∧ value (b n) = 1) ∧ Converges value 0 ∧ Converges value 1) ∧
    -- in a Hausdorff space a net converges to at most one point
    ∀ (X : Type*) [TopologicalSpace X],
      (∀ x y : X, x ≠ y → ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ U ∩ V = ∅) →
      ∀ (I : Type*) [Preorder I], Stages I → ∀ (η : I → X) (x y : X),
        Converges η x → Converges η y → x = y := by
  refine ⟨⟨fun _ _ => Sum.inl_le_inl_iff, fun _ _ => Sum.inr_le_inr_iff,
    fun _ _ => ⟨Sum.not_inl_le_inr, Sum.not_inr_le_inl⟩⟩,
    ⟨fun _ => le_rfl, fun _ _ _ => le_trans, fun h => ?_⟩,
    ⟨fun _ => ⟨rfl, rfl⟩, fun U _ h => ⟨a 1, ?_⟩, fun U _ h => ⟨b 1, ?_⟩⟩, ?_⟩
  · obtain ⟨k | k, h1, h2⟩ := h.2 (a 1) (b 1)
    · exact Sum.not_inr_le_inl h2
    · exact Sum.not_inl_le_inr h1
  · rintro (n | n) hn
    · exact h
    · exact absurd hn Sum.not_inl_le_inr
  · rintro (n | n) hn
    · exact absurd hn Sum.not_inr_le_inl
    · exact h
  · intro X _ sep I _ hI η x y hx hy
    by_contra hne
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := sep x y hne
    exact (limits_meet hI hx hy hU hV hxU hyV).ne_empty hUV

end Arche.Developments.Stages.Claim2
