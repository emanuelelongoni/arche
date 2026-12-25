import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic

set_option autoImplicit false

/-!
Certificate for the claim `m1` of `dev.top.built.initial.every-open-set-has-a-price`, stated in the
opening.
-/

namespace Arche.Developments.DeservedTopology.Claim1

open Set Topology

universe u v

/-- The usual topology of the line. It has a name because a second topology on the line stands beside
it. -/
abbrev line : TopologicalSpace ℝ := inferInstance

/-- The set `{0}` is not open in the usual line. -/
theorem not_isOpen_zero : ¬ IsOpen[line] {0} := not_isOpen_singleton 0

/-- The inverse image of the single point `0` under `t ↦ t` is not open. -/
theorem not_continuous_id {D : TopologicalSpace ℝ} (hD : ∀ U, IsOpen[D] U) :
    ¬ Continuous[line, D] fun t : ℝ => t := fun h =>
  not_isOpen_zero ((@continuous_def ℝ ℝ line D _).1 h {0} (hD _))

/-- Certifies the claim. If every subset of `X` is open, every function from `X` to any space is
continuous. For the line `D` in which every set is open, `t ↦ t` from the usual line to `D` is not
continuous, and `{0}` is a set that is open for `D` only. If only the empty set and `X` are open,
every function from any space to `X` is continuous, and a function from `X` to the real numbers is
continuous only if it is constant. Such topologies exist on every set. -/
theorem certificate :
    (∀ (X : Type u) (T : TopologicalSpace X), (∀ U, IsOpen[T] U) →
      ∀ (Y : Type v) [TY : TopologicalSpace Y] (f : X → Y), Continuous[T, TY] f) ∧
    (∀ D : TopologicalSpace ℝ, (∀ U, IsOpen[D] U) →
      (IsOpen[D] {0} ∧ ¬ IsOpen[line] {0}) ∧
      ¬ Continuous[line, D] fun t : ℝ => t) ∧
    (∀ (X : Type u) (T : TopologicalSpace X), (∀ U, IsOpen[T] U ↔ U = ∅ ∨ U = univ) →
      (∀ (W : Type v) [TW : TopologicalSpace W] (f : W → X), Continuous[TW, T] f) ∧
      ∀ f : X → ℝ, Continuous[T, inferInstance] f → ∀ x y, f x = f y) ∧
    ∀ X : Type u, (∃ T : TopologicalSpace X, ∀ U, IsOpen[T] U) ∧
      ∃ T : TopologicalSpace X, ∀ U, IsOpen[T] U ↔ U = ∅ ∨ U = univ := by
  refine ⟨fun X T hT Y TY f => (@continuous_def X Y T TY f).2 fun U _ => hT _,
    fun D hD => ⟨⟨hD _, not_isOpen_zero⟩, not_continuous_id hD⟩, fun X T hT => ⟨?_, ?_⟩,
    fun X => ⟨⟨⊥, fun _ => trivial⟩, ⟨⊤, fun U => TopologicalSpace.isOpen_top_iff U⟩⟩⟩
  · intro W TW f
    refine (@continuous_def W X TW T f).2 fun U hU => ?_
    rcases (hT U).1 hU with rfl | rfl
    · exact isOpen_empty
    · exact isOpen_univ
  · intro f hf x y
    by_contra hxy
    -- the inverse image of the line without `f x` contains `y` and not `x`
    have h : IsOpen[T] (f ⁻¹' {f x}ᶜ) := (@continuous_def X ℝ T _ f).1 hf _ isOpen_compl_singleton
    have hy : y ∈ f ⁻¹' {f x}ᶜ := fun e => hxy (Eq.symm e)
    rcases (hT _).1 h with e | e
    · rw [e] at hy
      exact hy
    · have hx : x ∈ f ⁻¹' {f x}ᶜ := by
        rw [e]
        trivial
      exact hx rfl

end Arche.Developments.DeservedTopology.Claim1
