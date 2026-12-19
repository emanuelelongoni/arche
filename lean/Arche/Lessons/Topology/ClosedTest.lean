import Mathlib.Topology.Continuous
import Arche.Lessons.Sierpinski

set_option autoImplicit false

namespace Arche.Lessons.Topology.ClosedTest

open Set
open scoped _root_.Topology

universe u v

variable {X : Type u} {Y : Type v}

/-- top.limits.closed-test.proof, step 1 (law). Compare membership without topologies. -/
theorem pullComplement (f : X → Y) (B : Set Y) : f ⁻¹' Bᶜ = (f ⁻¹' B)ᶜ := by
  ext x
  calc
    x ∈ f ⁻¹' Bᶜ ↔ f x ∉ B := Iff.rfl
    _ ↔ x ∉ f ⁻¹' B := Iff.rfl
    _ ↔ x ∈ (f ⁻¹' B)ᶜ := Iff.rfl

/-- top.limits.closed-test.proof, step 2 (forward). Pull back the open complement. -/
theorem closedPullback [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y)
    (hf : Continuous f) (F : Set Y) (hF : IsClosed F) : IsClosed (f ⁻¹' F) := by
  have ho : IsOpen Fᶜ := hF.isOpen_compl
  have hp : IsOpen (f ⁻¹' Fᶜ) := continuous_def.mp hf Fᶜ ho
  rw [pullComplement f F] at hp
  exact ⟨hp⟩

/-- top.limits.closed-test.proof, step 3 (backward). Test the complement of each open. -/
theorem continuousOfClosed [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y)
    (h : ∀ F : Set Y, IsClosed F → IsClosed (f ⁻¹' F)) : Continuous f := by
  apply continuous_def.mpr
  intro U hU
  let F := Uᶜ
  have he : Fᶜ = U := compl_compl U
  have hF : IsClosed F := ⟨by rw [he]; exact hU⟩
  have hp : IsClosed (f ⁻¹' F) := h F hF
  have ho : IsOpen (f ⁻¹' F)ᶜ := hp.isOpen_compl
  rw [← pullComplement f F, he] at ho
  exact ho

/-- top.limits.closed-test, steps 1–3. Only the criterion needs topologies. -/
theorem closedTest (f : X → Y) :
    (∀ B : Set Y, f ⁻¹' Bᶜ = (f ⁻¹' B)ᶜ) ∧
    ∀ [TopologicalSpace X] [TopologicalSpace Y],
      (Continuous f ↔ ∀ F : Set Y, IsClosed F → IsClosed (f ⁻¹' F)) := by
  refine ⟨pullComplement f, ?_⟩
  intro _ _
  exact ⟨closedPullback f, continuousOfClosed f⟩

/-- top.sierpinski.wrong, specialising step 2 of top.limits.closed-test.proof to {1}. -/
theorem oneFibre [TopologicalSpace X] (g : X → Bool)
    (hg : Continuous[_, Arche.Sierpinski.reversed] g) : IsClosed (g ⁻¹' {true}) := by
  let : TopologicalSpace Bool := Arche.Sierpinski.reversed
  have he : ({true} : Set Bool)ᶜ = {false} := by
    ext b
    cases b
    · exact ⟨fun _ => rfl, fun _ h => Bool.noConfusion (show false = true from h)⟩
    · exact ⟨fun h => False.elim (h rfl), fun h => Bool.noConfusion (show true = false from h)⟩
  have ho : IsOpen ({false} : Set Bool) := fun _ => rfl
  have hc : IsClosed ({true} : Set Bool) := ⟨by rw [he]; exact ho⟩
  exact (closedTest g).2.mp hg {true} hc

end Arche.Lessons.Topology.ClosedTest
