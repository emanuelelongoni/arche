import Arche.Developments.TwoPointMaps.Claim2
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false

open Set Topology

namespace Arche.Developments.TwoPointMaps

/-!
Certificate for the claim `m3` of `dev.top.sierpinski.restore.two-point-maps`, stated in "The other
key".
-/

theorem zeros_eq {X : Type*} (g : X → Fin 2) : {x | g x = 0} = {x | g x = 1}ᶜ := by
  ext x
  change g x = 0 ↔ ¬ g x = 1
  omega

/-- With the other key the ones form a closed set. -/
theorem continuous_R_iff_closed {X : Type*} [t : TopologicalSpace X] (g : X → Fin 2) :
    Continuous[t, R] g ↔ IsClosed {x | g x = 1} := by
  rw [continuous_R, zeros_eq, isOpen_compl_iff]

theorem mark_continuous_R {X : Type*} [t : TopologicalSpace X] (F : Set X) :
    Continuous[t, R] (mark F) ↔ IsClosed F := by rw [continuous_R_iff_closed, ones_mark]

theorem open_R_pair (U : Set (Fin 2)) : IsOpen[R] U ↔ U = ∅ ∨ U = {0} ∨ U = {0, 1} := by
  have h : (univ : Set (Fin 2)) = {0, 1} := by ext x; simp; omega
  exact h ▸ Iff.rfl

theorem Claim3.certificate :
    (∀ U : Set (Fin 2), IsOpen[R] U ↔ U = ∅ ∨ U = {0} ∨ U = {0, 1}) ∧
    -- exchanging 0 and 1
    (∃ e : @Homeomorph (Fin 2) (Fin 2) R S, e 0 = 1 ∧ e 1 = 0) ∧
    -- the zeros and the ones
    (∀ (X : Type*) [t : TopologicalSpace X],
      BijOn (fun g : X → Fin 2 => {x | g x = 0}) {g | Continuous[t, R] g} {U | IsOpen U} ∧
      BijOn (fun g : X → Fin 2 => {x | g x = 1}) {g | Continuous[t, R] g} {F | IsClosed F}) ∧
    -- the example
    (∀ g : ℝ → Fin 2, (∀ x, g x = 1 ↔ x = 0) → Continuous[inferInstance, R] g) ∧
    (∃ g : ℝ → Fin 2, ∀ x, g x = 1 ↔ x = 0) ∧ ¬ IsOpen ({0} : Set ℝ) := by
  refine ⟨open_R_pair, ⟨@Homeomorph.mk _ _ R S (Equiv.swap 0 1) ?_ ?_,
      Equiv.swap_apply_left 0 1, Equiv.swap_apply_right 0 1⟩,
    fun X t => ⟨⟨fun g => (continuous_R g).1, fun f _ g _ h => ones_inj ?_, fun U hU =>
      ⟨mark Uᶜ, (mark_continuous_R _).2 hU.isClosed_compl, ?_⟩⟩,
      fun g => (continuous_R_iff_closed g).1, fun f _ g _ h => ones_inj h, fun F hF =>
      ⟨mark F, (mark_continuous_R F).2 hF, ones_mark F⟩⟩,
    fun g h => (continuous_R_iff_closed g).2 ?_, ⟨mark {0}, mark_one _⟩, not_isOpen_singleton 0⟩
  · refine (@continuous_S _ R _).2 (.inr (.inl (ext fun x => ?_)))
    revert x
    decide
  · refine (@continuous_R _ S _).2 (.inr (.inl (ext fun x => ?_)))
    revert x
    decide
  · simpa only [zeros_eq, compl_inj_iff] using h
  · simp only [zeros_eq, ones_mark, compl_compl]
  · have : {x | g x = 1} = {0} := ext h
    rw [this]
    exact isClosed_singleton

end Arche.Developments.TwoPointMaps
