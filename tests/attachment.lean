import Arche

open Arche.TopologyTests
open scoped Topology

section
variable {X D S A B T : Type*} [TopologicalSpace X] [TopologicalSpace D]
  [TopologicalSpace A] [TopologicalSpace B]
  (f : S → X) (i : S → D) (r : A → T) (s : B → T)

example (q : TopologicalSpace (Push f i)) (p : TopologicalSpace (Pull r s))
    (hx : Continuous[‹TopologicalSpace X›, q] (ix f i))
    (hd : Continuous[‹TopologicalSpace D›, q] (iy f i))
    (ha : Continuous[p, ‹TopologicalSpace A›] (px r s))
    (hb : Continuous[p, ‹TopologicalSpace B›] (py r s))
    (h : Push f i → Pull r s) (hh : Continuous[q, p] h) :
    Continuous[
      TopologicalSpace.coinduced (Quot.mk (Seam f i)) (inferInstance : TopologicalSpace (X ⊕ D)),
      TopologicalSpace.induced Subtype.val (inferInstance : TopologicalSpace (A × B))] h := by
  -- Boundary arrows cannot be substituted for the maps of the pieces.
  fail_if_success have _ : X → Pull r s := h ∘ f
  fail_if_success have _ : D → Pull r s := h ∘ i
  exact carryReading f i r s q p hx hd ha hb h hh

end

open Lean in
run_cmd do
  let .thmInfo info ← getConstInfo ``carryReading | throwError "expected a theorem"
  for step in [``finest, ``coarsest, ``continuous_id_iff_le, ``Continuous.comp] do
    unless info.value.getUsedConstants.contains step do
      throwError "carryReading must use {step}"

#print axioms Arche.TopologyTests.carryReading

-- Each switch alone leaves this reading continuous. Together they break it.
example :
    Continuous[⊥, ⊤] (ix (plug Unit) (plug Unit)) ∧
    Continuous[⊥, ⊤] (iy (plug Unit) (plug Unit)) ∧
    Continuous[⊥, ⊤] (px readStar id) ∧ Continuous[⊥, ⊥] (py readStar id) ∧
    ∃ h : Corner Unit → Pull readStar id,
      (∀ u, h (ix (plug Unit) (plug Unit) u) = ⟨(if u then Fog.one else Fog.zero, ()), rfl⟩) ∧
      (∀ u, h (iy (plug Unit) (plug Unit) u) = ⟨(Fog.zero, ()), rfl⟩) ∧
      Continuous h ∧ Continuous[⊤, inferInstance] h ∧ Continuous[inferInstance, ⊥] h ∧
      ¬ Continuous[⊤, ⊥] h :=
  twoSwitches

open Lean in
run_cmd do
  let .thmInfo info ← getConstInfo ``twoSwitches | throwError "expected a theorem"
  for step in [``transfer, ``recordTopology, ``recordLegs, ``cannotSeparate] do
    unless info.value.getUsedConstants.contains step do
      throwError "twoSwitches must use {step}"

#print axioms Arche.TopologyTests.twoSwitches
