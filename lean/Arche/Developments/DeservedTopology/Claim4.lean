import Arche.Lessons.First.W4Topology.InitialFinal

set_option autoImplicit false

/-!
Certificate for the claim `m4` of `dev.top.built.initial.every-open-set-has-a-price`, stated in the
section "The two answers side by side" and proved again in the proof on the test for maps in.
-/

namespace Arche.Developments.DeservedTopology.Claim4

open Set Topology
open Arche.Lessons.First.W4Topology.InitialFinal

universe u v w

/-- Certifies the claim. A topology `τ` on `X` that passes the test for maps in is the one generated
by the sets `f_i⁻¹(U)`. A topology `τ` on `X` that passes the test for maps out is the final one: a
set is open if and only if all its inverse images under the `g_j` are. In both cases it is enough
that `τ` passes the test for the spaces in the universe of `X`, since the only spaces that the proof
uses are `X` with two topologies. -/
theorem certificate (X : Type u) (I : Type v) (Y : I → Type w) [∀ i, TopologicalSpace (Y i)]
    (τ : TopologicalSpace X) :
    (∀ f : ∀ i, X → Y i,
      (∀ (W : Type u) [TW : TopologicalSpace W] (h : W → X),
        Continuous[TW, τ] h ↔ ∀ i, Continuous (f i ∘ h)) →
      Generates τ {S | ∃ i U, IsOpen U ∧ S = f i ⁻¹' U}) ∧
    ∀ g : ∀ i, Y i → X,
      (∀ (Z : Type u) [TZ : TopologicalSpace Z] (k : X → Z),
        Continuous[τ, TZ] k ↔ ∀ i, Continuous (k ∘ g i)) →
      ∀ U, IsOpen[τ] U ↔ ∀ i, IsOpen (g i ⁻¹' U) := by
  refine ⟨fun f h => ?_, fun g h U => ?_⟩
  · obtain ⟨σ, hσ, _⟩ := existsUnique_generates (pulled f)
    rw [initial_unique hσ h]
    exact hσ
  · rw [final_unique h]
    exact Iff.rfl

end Arche.Developments.DeservedTopology.Claim4
