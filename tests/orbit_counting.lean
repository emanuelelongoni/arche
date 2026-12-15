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

run_cmd requireUses ``fixingPairs [``rows, ``columns, ``columnSize]
run_cmd requireUses ``columnSize [``card_orbit_mul_card_stabilizer_eq_card_group]
run_cmd requireUses ``totalWeight [``selfEquivSigmaOrbits', ``orbitWeight]
run_cmd requireUses ``countFirst [``fixingPairs, ``totalWeight]
run_cmd requireUses ``splitRows [``splitRow]
run_cmd requireUses ``oneOrbitTotal [``rows, ``columns, ``columnSize, ``orbit_eq_univ]
run_cmd requireUses ``splitFirst [``splitRows, ``oneOrbitTotal]

-- A same-typed substitution and a transitive case missing a necessary hypothesis
-- must fail here. Neither fixture introduces a declaration in the library.
/-- error: Arche.OrbitCounting.splitFirst does not use Arche.OrbitCounting.fixingPairs -/
#guard_msgs in
run_cmd requireUses ``splitFirst [``fixingPairs]

#guard_msgs (drop info) in
#check_failure (@oneOrbitTotal : ∀ (G X : Type*) [Group G] [MulAction G X] [Fintype G]
  [Fintype X] [IsPretransitive G X], (∑ g : G, (Nat.card (fixedBy X g) : ℚ)) = Nat.card G)
