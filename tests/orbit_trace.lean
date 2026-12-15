import Arche

open MulAction Arche.OrbitTrace
open scoped Classical

variable (G X K : Type*) [Group G] [MulAction G X] [Fintype G] [Fintype X] [Field K]

example (h : (Nat.card G : K) ≠ 0) (x : X) :
    average (perm G X K) h (Pi.basisFun K X x) x =
      (Nat.card (stabilizer G x) : K) / Nat.card G :=
  diagonal G X K h x

abbrev AverageIdentity := ∀ (G X : Type*) [Group G] [MulAction G X] [Fintype G] [Fintype X],
    (Nat.card (orbitRel.Quotient G X) : ℚ) =
      (1 / (Nat.card G : ℚ)) * ∑ g : G, (Nat.card (fixedBy X g) : ℚ)

example : AverageIdentity := @byColumns

example : AverageIdentity := @byProjection

example (h : (Nat.card G : K) ≠ 0) :
    (Nat.card (orbitRel.Quotient G X) : K) =
      (1 / (Nat.card G : K)) * ∑ g : G, (Nat.card (fixedBy X g) : K) :=
  byRank G X K h

-- The orbit-sum result needs neither a finite group nor division.
example (H Y F : Type*) [Group H] [MulAction H Y] [Field F] [Fintype Y] :
    ∃ b : Module.Basis (orbitRel.Quotient H Y) F (fixed (perm H Y F)),
      (∀ ω, (b ω).val = ∑ y ∈ (Finset.univ.filter fun y : Y => (⟦y⟧ : orbitRel.Quotient H Y) = ω),
        Pi.basisFun F Y y) ∧
      Module.finrank F (fixed (perm H Y F)) = Nat.card (orbitRel.Quotient H Y) :=
  orbitBasis H Y F

example {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : G →* Module.End K V) (h : (Nat.card G : K) ≠ 0) :
    (LinearMap.range (average ρ h) = fixed ρ ∧ ∀ v, average ρ h (average ρ h v) = average ρ h v) ∧
    LinearMap.trace K V (average ρ h) = (Module.finrank K (fixed ρ) : K) ∧
    (Module.finrank K (fixed ρ) : K) = (1 / (Nat.card G : K)) * ∑ g, LinearMap.trace K V (ρ g) :=
  fixedSpaceTrace ρ h

example (p : ℕ) [Fact p.Prime] (h : ¬ p ∣ Nat.card G) :
    Nat.card G * Nat.card (orbitRel.Quotient G X) ≡
      ∑ g : G, Nat.card (fixedBy X g) [MOD p] :=
  modular G X p h

example (p : ℕ) [Fact p.Prime] (h : ¬ p ∣ Nat.card G)
    (bound : Nat.card G * Nat.card X < p) :
    Nat.card G * Nat.card (orbitRel.Quotient G X) = ∑ g : G, Nat.card (fixedBy X g) :=
  recover G X p h bound

#print axioms byProjection
#print axioms byColumns
#print axioms fixedSpaceTrace
#print axioms fourCounters
#print axioms changeField
#print axioms signLine

open Arche.TwoPointAction
attribute [local instance] counterAction

example :
    Nat.card (orbitRel.Quotient Switch (Fin 4)) = 3 ∧ ∀ v : Fin 4 → ℚ,
      average (perm Switch (Fin 4) ℚ) (by rw [orderSwitch]; norm_num) v =
        ![(v 0 + v 1)/2, (v 0 + v 1)/2, v 2, v 3] :=
  fourCounters

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

example : Module.finrank K (fixed (perm Switch (Fin 4) K)) = 3 :=
  counterDimension K

example (h : (Nat.card Switch : K) ≠ 0) :
    Module.finrank K (LinearMap.range (average (perm Switch (Fin 4) K) h)) = 3 :=
  counterRank K h

example (h : (Nat.card Switch : K) ≠ 0) :
    LinearMap.trace K _ (average (perm Switch (Fin 4) K) h) = (4 + 2 : K) / 2 :=
  counterTrace K h

example :
    (Nat.card Switch : ZMod 2) = 0 ∧
    Module.finrank (ZMod 2) (fixed (perm Switch (Fin 4) (ZMod 2))) = 3 ∧
    ∃ (h₃ : (Nat.card Switch : ZMod 3) ≠ 0) (h₅ : (Nat.card Switch : ZMod 5) ≠ 0),
      let P₃ := average (perm Switch (Fin 4) (ZMod 3)) h₃
      let P₅ := average (perm Switch (Fin 4) (ZMod 5)) h₅
      LinearMap.trace (ZMod 3) _ P₃ = 0 ∧
      Module.finrank (ZMod 3) (LinearMap.range P₃) = 3 ∧
      (3 : ZMod 3) = 0 ∧
      LinearMap.trace (ZMod 5) _ P₅ = 3 ∧
      Module.finrank (ZMod 5) (LinearMap.range P₅) = 3 ∧
      ∀ n : ℕ, n ≤ 4 → (n : ZMod 5) = LinearMap.trace (ZMod 5) _ P₅ → n = 3 :=
  changeField

example :
    LinearMap.trace ℚ ℚ (signRep 1) = 1 ∧
    LinearMap.trace ℚ ℚ (signRep press) = -1 ∧
    (∀ m : ℕ, LinearMap.trace ℚ ℚ (signRep press) ≠ m) ∧
    Module.finrank ℚ (fixed signRep) = 0 ∧ (∀ t, t ∈ fixed signRep ↔ t = 0) :=
  signLine

#print axioms orbitBasis
#print axioms diagonal
#print axioms recover

open Lean in
def checkStep (name : Name) (steps : List Name) : Elab.Command.CommandElabM Unit := do
  let .thmInfo info ← getConstInfo name | throwError "{name} is not a theorem"
  for step in steps do
    unless info.value.getUsedConstants.contains step do throwError "{name} must use {step}"
  for ax in ← collectAxioms name do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "{name} depends on {ax}"

-- A route cannot borrow an elementary count in a helper in this lesson.
open Lean in
partial def checkRankRoute (name : Name) (seen : NameSet := {}) :
    Elab.Command.CommandElabM NameSet := do
  if seen.contains name then return seen
  let mut visited := seen.insert name
  let info ← getConstInfo name
  let some proof := info.value? | return visited
  for dep in proof.getUsedConstants do
    if (`Arche.OrbitCounting).isPrefixOf dep ||
       [``byColumns, ``diagonal, ``card_orbit_mul_card_stabilizer_eq_card_group,
        ``sum_card_fixedBy_eq_card_orbits_mul_card_group].contains dep then
      throwError "{name} borrows {dep} on the projection route"
    if (`Arche.OrbitTrace).isPrefixOf dep then visited ← checkRankRoute dep visited
  return visited

open Lean Elab.Command Meta in
def route (key : String) (steps : List (Name × List Name)) : CommandElabM (String × Json) := do
  let checked ← steps.mapM fun (name, deps) => do
    checkStep name deps
    let info ← getConstInfo name
    let inputs ← liftTermElabM <| forallTelescope info.type fun xs _ => do
      let mut flags := #[]
      for x in xs do
        let decl ← x.fvarId!.getDecl
        if decl.type.isAppOf ``Ne then flags := flags.push "nonzero order in K"
        else if decl.type.isAppOf ``FiniteDimensional then flags := flags.push "finite-dimensional V"
        else if decl.type.isAppOf ``Module.Basis then flags := flags.push "supplied basis of U"
        else if ← isProp decl.type then
          unless decl.binderInfo.isInstImplicit do throwError "{name} has a further assumption"
      return flags
    return #[name.toString] ++ inputs
  return ("grp.actions.orbit-counting.proof-" ++ key,
    Json.mkObj [("proves", toJson "grp.actions.orbit-counting"), ("steps", toJson checked)])

open Lean in
run_cmd do
  let .defnInfo action ← getConstInfo ``perm | throwError "expected permutation action"
  unless [``moveOne, ``moveMul].all (action.value.getUsedConstants.contains ·) do
    throwError "The action laws must be checked on the point basis"
  for (decl, steps) in [
      (``swapModuloFive, [``byRank, ``uniqueSmall]),
      (``counterFreedom, [``fourCounters]), (``trivialCollision, [``ZMod.natCast_self]),
      (``moveOne, [``moveBasis, ``Arche.BasisExtension.agree]),
      (``moveMul, [``moveBasis, ``Arche.BasisExtension.agree]),
      (``mark, [``column]), (``traceInBasis, [``LinearMap.trace_eq_matrix_trace]),
      (``absorb, [``Fintype.sum_equiv, ``Equiv.mulLeft]),
      (``onFixed, [``Finset.sum_const]), (``splitSpace, [``project, ``onFixed]),
      (``fixedSpaceTrace, [``project, ``adaptedTrace, ``traceAverage]),
      (``modular, [``byRank]), (``recover, [``modular, ``countBound]),
      (``fourCounters, [``byProjection, ``counterRows]),
      (``counterTrace, [``rows, ``sumSwitch, ``counterRows]),
      (``counterDimension, [``orbitBasis, ``fourCounters]),
      (``counterRank, [``project, ``counterDimension]),
      (``changeField, [``counterTrace, ``counterDimension, ``counterRank]),
      (``signLine, [``fixedSpaceTrace, ``sumSwitch])] do
    checkStep decl steps
  let .thmInfo field ← getConstInfo ``changeField | throwError "expected a field comparison"
  if field.value.getUsedConstants.contains ``fourCounters then
    throwError "Compute traces directly in each field instead of casting the rational count"
  let columns ← route "diagonal"
    [(``row, [``mark, ``traceInBasis]), (``rows, [``row, ``traceAverage]),
     (``diagonal, [``mark]), (``byColumns, [``rows, ``diagonal, ``Arche.OrbitCounting.columnSize,
        ``Arche.OrbitCounting.totalWeight])]
  let projection ← route "trace-of-the-averaging-operator"
    [(``column, [``moveBasis]), (``project, [``absorb, ``onFixed]),
     (``orbitBasis, [``asSum, ``constantOnOrbits, ``readCoordinate]),
     (``adaptedTrace, [``splitSpace, ``Arche.BasisExtension.concatenate, ``onFixed, ``traceInBasis]),
     (``rows, [``row, ``traceAverage]), (``byRank, [``orbitBasis, ``adaptedTrace, ``rows]),
     (``byProjection, [``byRank])]
  let visited ← checkRankRoute ``byProjection
  if visited.contains ``fixedSpaceTrace then
    throwError "The permutation proof must supply its own orbit sums, without choosing a new basis"
  let .thmInfo rank ← getConstInfo ``byRank | throwError "expected the rank theorem"
  if rank.value.getUsedConstants.contains ``Module.finBasis then
    throwError "The rank proof cannot replace the supplied orbit-sum basis"
  let actual := Json.mkObj [columns, projection]
  let source ← IO.FS.readFile "../library/evidence/routes/orbit-trace.json"
  let .ok expected := Json.parse source | throwError "Invalid proof witness"
  unless expected == actual do throwError "Proof route changed: {actual.compress}"
  IO.println s!"Proof evidence: {actual.compress}"

/-- error: Arche.OrbitTrace.byColumns must use Arche.OrbitTrace.byRank -/
#guard_msgs in
run_cmd checkStep ``byColumns [``byRank]

#guard_msgs (drop info) in
#check_failure (@byRank : ∀ (G X K : Type*) [Group G] [MulAction G X] [Field K]
  [Fintype G] [Fintype X], (Nat.card (orbitRel.Quotient G X) : K) =
    (1 / (Nat.card G : K)) * ∑ g : G, (Nat.card (fixedBy X g) : K))

-- The matrix acts on columns, and inverse moves give both inverses.
example (g : G) : perm G X K g * perm G X K g⁻¹ = 1 ∧ perm G X K g⁻¹ * perm G X K g = 1 :=
  inverseMoves G X K g

example (a c d : ℚ) :
    average (perm Switch (Fin 4) ℚ) (by rw [orderSwitch]; norm_num) ![a, a, c, d] = ![a, a, c, d] :=
  counterFreedom a c d

-- Both older examples in the three-proof comparison.
example (p : ℕ) [Fact p.Prime] :
    Nat.card (orbitRel.Quotient Unit (Fin p)) = p ∧
    (Nat.card (orbitRel.Quotient Unit (Fin p)) : ZMod p) = 0 :=
  trivialCollision p

example : Nat.card (orbitRel.Quotient Switch Switch) = 1 :=
  swapModuloFive

-- Check the actual local premises behind the route's shorter captions.
example (h : (Nat.card G : K) ≠ 0) :
    LinearMap.trace K _ (average (perm G X K) h) =
      (1 / (Nat.card G : K)) * ∑ g : G, (Nat.card (fixedBy X g) : K) :=
  rows G X K h

example {V : Type*} [AddCommGroup V] [Module K V]
    (ρ : G →* Module.End K V) (h : (Nat.card G : K) ≠ 0) :
    LinearMap.range (average ρ h) = fixed ρ ∧
    ∀ v, average ρ h (average ρ h v) = average ρ h v :=
  project ρ h

example {V I : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype I]
    (ρ : G →* Module.End K V) (h : (Nat.card G : K) ≠ 0)
    (u : Module.Basis I K (fixed ρ)) :
    let W := LinearMap.ker (average ρ h)
    ∃ w : Module.Basis (Fin (Module.finrank K W)) K W, ∃ B : Module.Basis (I ⊕ Fin (Module.finrank K W)) K V,
      (∀ i, B (.inl i) = ↑(u i)) ∧ (∀ j, B (.inr j) = ↑(w j)) ∧
      LinearMap.trace K V (average ρ h) = (Module.finrank K (fixed ρ) : K) :=
  adaptedTrace ρ h u

example (v : X → K) :
    v ∈ fixed (perm G X K) ↔
      ∀ x y : X, (⟦x⟧ : orbitRel.Quotient G X) = ⟦y⟧ → v x = v y :=
  constantOnOrbits G X K v

example : Nat.card (fixedBy (Fin 4) (1 : Switch)) = 4 ∧
    Nat.card (fixedBy (Fin 4) press) = 2 ∧
    (∀ x : Fin 4, press • x = x ↔ x = 2 ∨ x = 3) :=
  counterRows
