import Arche

open MulAction Arche.OrbitCounting

-- No nonemptiness hypothesis on X. Every row, column and reciprocal is required.
example (G X : Type*) [Group G] [MulAction G X] [Fintype G] [Fintype X] :
    let n := Nat.card {p : G × X // p.1 • p.2 = p.2}
    n = ∑ g : G, Nat.card (fixedBy X g) ∧
    n = ∑ x : X, Nat.card (stabilizer G x) ∧
    (n : ℚ) = Nat.card G * ∑ x : X, (1 : ℚ) / Nat.card (orbit G x) :=
  fixingPairs G X

#print axioms fixingPairs

-- The equality is in ℚ, with independent universes and an arbitrary finite action.
abbrev AverageIdentity := ∀ (G X : Type*) [Group G] [MulAction G X] [Fintype G] [Fintype X],
    (Nat.card (orbitRel.Quotient G X) : ℚ) =
      (1 / (Nat.card G : ℚ)) * ∑ g : G, (Nat.card (fixedBy X g) : ℚ)

example : AverageIdentity := @countFirst
#print axioms countFirst

-- Pretransitivity alone admits the empty action. Its orbit count cannot be one.
example (G X : Type*) [Group G] [MulAction G X] [Fintype G] [Fintype X]
    [Nonempty X] [IsPretransitive G X] :
    (∑ g : G, (Nat.card (fixedBy X g) : ℚ)) = Nat.card G :=
  oneOrbitTotal G X

example : AverageIdentity := @splitFirst
#print axioms splitFirst

-- Inspect direct dependencies of elaborated proofs, including the body of
-- the imported theorem. A proposition alone cannot identify its proof.
open Lean in
def requireUses (name : Name) (steps : List Name) : Elab.Command.CommandElabM Unit := do
  let .thmInfo info ← getConstInfo name | throwError "{name} is not a theorem"
  let dependencies := info.value.getUsedConstants
  for step in steps do
    unless dependencies.contains step do
      throwError "{name} does not use {step}"
  for ax in ← collectAxioms name do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "{name} depends on {ax}"

-- Build the independent map from imported theorem names and their actual
-- local premises. The common finite-action context is checked above.
open Lean Elab.Command Meta in
def proofWitness (proofId target : String) (steps : List (Name × List Name)) :
    CommandElabM (String × Json) := do
  let checked ← steps.mapM fun (name, deps) => do
    requireUses name deps
    let info ← getConstInfo name
    let inputs ← liftTermElabM <| forallTelescope info.type fun xs _ => do
      let mut localInputs := #[]
      for x in xs do
        let decl ← x.fvarId!.getDecl
        if decl.binderInfo.isInstImplicit || (← isProp decl.type) then
          unless [``Group, ``MulAction, ``Fintype].any (decl.type.isAppOf ·) do
            localInputs := localInputs.push (← ppExpr decl.type).pretty
      return localInputs
    return #[name.toString] ++ inputs
  return (proofId, Json.mkObj [("proves", toJson target), ("steps", toJson checked)])

open Lean in
run_cmd do
  let pairs ← proofWitness "grp.actions.fixing-pairs-count.proof-sort-the-pairs"
    "grp.actions.fixing-pairs-count"
    [(``rows, []), (``columns, []),
     (``columnSize, [``card_orbit_mul_card_stabilizer_eq_card_group]),
     (``fixingPairs, [``rows, ``columns, ``columnSize])]
  let count ← proofWitness "grp.actions.orbit-counting.proof-count-pairs-two-ways"
    "grp.actions.orbit-counting"
    [(``orbitWeight, []), (``totalWeight, [``selfEquivSigmaOrbits', ``orbitWeight]),
     (``countFirst, [``fixingPairs, ``totalWeight])]
  let split ← proofWitness "grp.actions.orbit-counting.proof-reduce-to-one-orbit"
    "grp.actions.orbit-counting"
    [(``splitRow, []), (``splitRows, [``splitRow]),
     (``oneOrbitTotal, [``rows, ``columns, ``columnSize, ``orbit_eq_univ]),
     (``splitFirst, [``splitRows, ``oneOrbitTotal])]
  let actual := Json.mkObj [pairs, count, split]
  let source ← IO.FS.readFile "../library/evidence/routes/orbit-counting.json"
  let .ok expected := Json.parse source | throwError "Invalid proof witness"
  unless expected == actual do
    throwError "The route witness differs from the imported proofs: {actual.compress}"
  IO.println s!"Proof evidence: {actual.compress}"

-- A same-typed substitution and a transitive case missing a necessary hypothesis
-- must fail here. Neither fixture introduces a declaration in the library.
/-- error: Arche.OrbitCounting.splitFirst does not use Arche.OrbitCounting.fixingPairs -/
#guard_msgs in
run_cmd requireUses ``splitFirst [``fixingPairs]

#guard_msgs (drop info) in
#check_failure (@oneOrbitTotal : ∀ (G X : Type*) [Group G] [MulAction G X] [Fintype G]
  [Fintype X] [IsPretransitive G X], (∑ g : G, (Nat.card (fixedBy X g) : ℚ)) = Nat.card G)
