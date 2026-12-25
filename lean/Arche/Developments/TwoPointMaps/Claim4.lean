import Arche.Developments.TwoPointMaps.Claim2

set_option autoImplicit false

open Set Topology

namespace Arche.Developments.TwoPointMaps

/-!
Certificate for the claim `m4` of `dev.top.sierpinski.restore.two-point-maps`, stated in "A detector".
-/

theorem Claim4.certificate (X Y : Type*) [t : TopologicalSpace X] [s : TopologicalSpace Y]
    (h : X → Y) :
    (Continuous h ↔ ∀ f : Y → Fin 2, Continuous[s, S] f → Continuous[t, S] (f ∘ h)) ∧
    -- the map that is 1 on `U` and 0 elsewhere
    (∀ (U : Set Y) (f : Y → Fin 2), (∀ y ∈ U, f y = 1) → (∀ y ∉ U, f y = 0) →
      ∀ x, (f ∘ h) x = 1 ↔ h x ∈ U) ∧
    -- it notices a discontinuity
    ∀ (U : Set Y) (f : Y → Fin 2), (∀ y ∈ U, f y = 1) → (∀ y ∉ U, f y = 0) → IsOpen U →
      ¬ IsOpen {x | h x ∈ U} → Continuous[s, S] f ∧ ¬ Continuous[t, S] (f ∘ h) := by
  have one (U : Set Y) (f : Y → Fin 2) (h1 : ∀ y ∈ U, f y = 1) (h0 : ∀ y ∉ U, f y = 0) (y : Y) :
      f y = 1 ↔ y ∈ U :=
    ⟨fun e => by_contra fun k => by have := h0 y k; omega, h1 y⟩
  refine ⟨⟨fun hc f hf => (continuous_S _).2 (((continuous_S f).1 hf).preimage hc),
      fun k => continuous_def.2 fun U hU => ?_⟩, fun U f h1 h0 x => one U f h1 h0 (h x),
    fun U f h1 h0 hU bad => ⟨(continuous_S f).2 ?_, fun k => bad ?_⟩⟩
  · change IsOpen {x | h x ∈ U}
    have := (continuous_S _).1 (k (mark U) ((continuous_mark U).2 hU))
    simpa only [Function.comp_apply, mark_one] using this
  · rwa [show {y | f y = 1} = U from ext (one U f h1 h0)]
  · simpa only [Function.comp_apply, one U f h1 h0] using (continuous_S _).1 k

end Arche.Developments.TwoPointMaps
