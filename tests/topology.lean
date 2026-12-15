import Arche

open Arche.TopologyTests
open scoped Topology

variable {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace W]

section
variable (f : X → Z) (g : Y → Z)

example (hf : Continuous f) (hg : Continuous g) :
    Continuous (px f g) ∧ Continuous (py f g) ∧ f ∘ px f g = g ∘ py f g ∧
    Continuous (f ∘ px f g) ∧ Continuous (g ∘ py f g) :=
  pullSquare f g hf hg

example (u : W → Pull f g) :
    Continuous u ↔ Continuous (px f g ∘ u) ∧ Continuous (py f g ∘ u) :=
  pullTest f g u

example (a : W → X) (b : W → Y) (ha : Continuous a) (hb : Continuous b)
    (h : f ∘ a = g ∘ b) :
    ∃! u : W → Pull f g, Continuous u ∧ px f g ∘ u = a ∧ py f g ∘ u = b :=
  pullLift f g a b ha hb h

example (t : TopologicalSpace (Pull f g))
    (hx : Continuous[t, ‹TopologicalSpace X›] (px f g))
    (hy : Continuous[t, ‹TopologicalSpace Y›] (py f g)) :
    t ≤ (TopologicalSpace.induced Subtype.val (inferInstance : TopologicalSpace (X × Y))) :=
  coarsest f g t hx hy
end

#print axioms Arche.TopologyTests.pullLift
#print axioms Arche.TopologyTests.coarsest

section
variable (f : Z → X) (g : Z → Y)

example (hf : Continuous f) (hg : Continuous g) :
    Continuous (ix f g) ∧ Continuous (iy f g) ∧ ix f g ∘ f = iy f g ∘ g ∧
    Continuous (ix f g ∘ f) ∧ Continuous (iy f g ∘ g) :=
  pushSquare f g hf hg

example (v : Push f g → W) :
    Continuous v ↔ Continuous (v ∘ ix f g) ∧ Continuous (v ∘ iy f g) :=
  pushTest f g v

example (a : X → W) (b : Y → W) (ha : Continuous a) (hb : Continuous b)
    (h : a ∘ f = b ∘ g) :
    ∃! v : Push f g → W, Continuous v ∧ v ∘ ix f g = a ∧ v ∘ iy f g = b :=
  pushDesc f g a b ha hb h

example (t : TopologicalSpace (Push f g))
    (hx : Continuous[‹TopologicalSpace X›, t] (ix f g))
    (hy : Continuous[‹TopologicalSpace Y›, t] (iy f g)) :
    TopologicalSpace.coinduced (Quot.mk (Seam f g)) (inferInstance : TopologicalSpace (X ⊕ Y)) ≤ t :=
  finest f g t hx hy
end

#print axioms Arche.TopologyTests.pushDesc
#print axioms Arche.TopologyTests.finest

section
example (a b : Unit → W) :
    ∃! v : Unit ⊕ Unit → W, Continuous v ∧ v ∘ Sum.inl = a ∧ v ∘ Sum.inr = b :=
  lampExtension a b

example :
    Continuous[⊥, ⊤] (@Sum.inl Unit Unit) ∧ Continuous[⊥, ⊤] (@Sum.inr Unit Unit) ∧
    Continuous (fun _ : Unit ↦ true) ∧ Continuous (fun _ : Unit ↦ false) ∧
    ¬ ∃ v : Unit ⊕ Unit → Bool, Continuous[⊤, ⊥] v ∧
      v ∘ Sum.inl = (fun _ ↦ true) ∧ v ∘ Sum.inr = (fun _ ↦ false) :=
  brokenLamp

example :
    Continuous readStar ∧ Continuous (@id Unit) ∧
    Continuous[⊥, ⊤] (px readStar id) ∧ Continuous[⊥, ⊥] (py readStar id) ∧
    Continuous (@id Fog) ∧ Continuous readStar ∧ readStar ∘ id = id ∘ readStar ∧
    ¬ ∃ u : Fog → Pull readStar id, Continuous[⊤, ⊥] u ∧
      px readStar id ∘ u = id ∧ py readStar id ∘ u = readStar :=
  brokenRecord

example : (inferInstance : TopologicalSpace (Pull readStar id)) = ⊤ :=
  recordTopology
end

#print axioms Arche.TopologyTests.brokenLamp
#print axioms Arche.TopologyTests.lampExtension
#print axioms Arche.TopologyTests.brokenRecord
#print axioms Arche.TopologyTests.recordTopology

section
variable (Z : Type*) [TopologicalSpace Z]

example [Nonempty Z] :
    centre Z = iy (plug Z) (plug Z) false ∧
    (∀ p : Corner Z, p = centre Z ∨ p = left Z ∨ p = right Z) ∧
    centre Z ≠ left Z ∧ centre Z ≠ right Z ∧ left Z ≠ right Z :=
  threePoints Z

example :
    Continuous (plug Z) ∧ (∀ U : Set (Corner Z), IsOpen U) ∧
    (∃! v : Corner Z → Bool, Continuous v ∧
      v ∘ ix (plug Z) (plug Z) = id ∧ v ∘ iy (plug Z) (plug Z) = off) :=
  transfer Z

example :
    Continuous[⊥, ⊤] (ix (plug Z) (plug Z)) ∧ Continuous[⊥, ⊤] (iy (plug Z) (plug Z)) ∧
    Continuous (@id Bool) ∧ Continuous off ∧ id ∘ plug Z = off ∘ plug Z ∧
    ¬ ∃ v : Corner Z → Bool, Continuous[⊤, ⊥] v ∧
      v ∘ ix (plug Z) (plug Z) = id ∧ v ∘ iy (plug Z) (plug Z) = off :=
  brokenTransfer Z

end

#print axioms Arche.TopologyTests.threePoints
#print axioms Arche.TopologyTests.transfer
#print axioms Arche.TopologyTests.brokenTransfer

-- The witnesses refute the actual extrema, in addition to failure of factorisation.
example :
    ¬ ((inferInstance : TopologicalSpace (Pull readStar id)) ≤ ⊥) :=
  pullNotFinest

example (Z : Type*) [TopologicalSpace Z] :
    ¬ (⊤ ≤ (inferInstance : TopologicalSpace (Corner Z))) :=
  pushNotCoarsest Z

example (a : W → Fog) (b : W → Unit) :
    ∃! u : W → Pull readStar id, Continuous u ∧ px readStar id ∘ u = a ∧
      py readStar id ∘ u = b :=
  pairRecord a b

example : (inferInstance : TopologicalSpace (Unit ⊕ Unit)) = ⊥ ∧
    Continuous (@Sum.inl Unit Unit) ∧ Continuous (@Sum.inr Unit Unit) :=
  lampTopology

#print axioms Arche.TopologyTests.pullNotFinest
#print axioms Arche.TopologyTests.pushNotCoarsest
#print axioms Arche.TopologyTests.pairRecord
#print axioms Arche.TopologyTests.lampTopology

-- Each projection or coprojection has its own type. The original f and g
-- cannot replace them when testing an arbitrary incoming or outgoing map.
section
variable (f : X → Z) (g : Y → Z)

example (u : W → Pull f g) : Continuous u ↔ Continuous (px f g ∘ u) ∧
    Continuous (py f g ∘ u) := by
  fail_if_success have _ : W → X := f ∘ u
  fail_if_success have _ : W → Y := g ∘ u
  exact pullTest f g u

end

section
variable (f : Z → X) (g : Z → Y)

example (v : Push f g → W) : Continuous v ↔ Continuous (v ∘ ix f g) ∧
    Continuous (v ∘ iy f g) := by
  fail_if_success have _ : X → W := v ∘ f
  fail_if_success have _ : Y → W := v ∘ g
  exact pushTest f g v

end

#print axioms Arche.TopologyTests.pullSquare
#print axioms Arche.TopologyTests.pullTest
#print axioms Arche.TopologyTests.pushSquare
#print axioms Arche.TopologyTests.pushTest

-- The elementary trial explicitly chooses the indiscrete candidate.
-- No subspace or product test is available to this argument.
example (a : W → Fog) (b : W → Unit) :
    ∃! u : W → Pull readStar id, Continuous[‹TopologicalSpace W›, ⊤] u ∧
      px readStar id ∘ u = a ∧ py readStar id ∘ u = b :=
  elementaryRecord a b

open Lean in
run_cmd do
  let .thmInfo info ← getConstInfo ``elementaryRecord | throwError "expected a theorem"
  let uses := info.value.getUsedConstants
  unless uses.contains ``continuous_top do
    throwError "the chosen target is indiscrete"
  for deferred in [``pairRecord, ``pullLift, ``pullTest, ``recordTopology, ``coarsest] do
    if uses.contains deferred then throwError "trial depends on {deferred}"

#print axioms Arche.TopologyTests.elementaryRecord

example (t : TopologicalSpace (Pull readStar id)) :
    Continuous[t, ⊤] (px readStar id) ∧ Continuous[t, ⊥] (py readStar id) :=
  recordLegs t

open Lean in
run_cmd do
  let .thmInfo info ← getConstInfo ``brokenRecord | throwError "expected a theorem"
  unless info.value.getUsedConstants.contains ``recordLegs do
    throwError "check both projections independently of the source topology"

#print axioms Arche.TopologyTests.recordLegs

example (u : Unit → W) (V : Set W) :
    u ⁻¹' V = ∅ ∨ u ⁻¹' V = Set.univ :=
  pointPreimage u V

example (t : TopologicalSpace (Unit ⊕ Unit)) :
    Continuous[⊥, t] (@Sum.inl Unit Unit) ∧ Continuous[⊥, t] (@Sum.inr Unit Unit) :=
  pointInclusions t

open Lean in
run_cmd do
  for (proof, step) in [(``pointMap, ``pointPreimage), (``pointInclusions, ``pointMap),
      (``brokenLamp, ``pointInclusions), (``brokenLamp, ``pointMap),
      (``lampTopology, ``pointInclusions)] do
    let .thmInfo info ← getConstInfo proof | throwError "expected a theorem"
    unless info.value.getUsedConstants.contains step do
      throwError "{proof} must use {step}"

#print axioms Arche.TopologyTests.pointPreimage
#print axioms Arche.TopologyTests.pointMap
#print axioms Arche.TopologyTests.pointInclusions
