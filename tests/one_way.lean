import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Subgroup Arche.Lessons.Cosets.OneWay

variable {G : Type*} [Group G]

example (H : Subgroup G) (x : G) :
    x ∈ passing H ↔ (fun h => x * h * x⁻¹) '' (H : Set G) ⊆ H :=
  passes H x

example (H : Subgroup G) (x : G) :
    (x ∈ passing H ∧ x⁻¹ ∈ passing H) ↔
      (fun h => x * h * x⁻¹) '' (H : Set G) = H :=
  inverseTest H x

example (H : Subgroup G) : (passing H)ˣ ≃* normalizer (H : Set G) := reversible H

example (H : Subgroup G) (u : (passing H)ˣ) :
    (reversible H u : G) = (u.val : G) := rfl

example (H : Subgroup G) (T : Set G)
    (symm : ∀ t ∈ T, t⁻¹ ∈ T)
    (checks : ∀ t ∈ T, (fun h => t * h * t⁻¹) '' (H : Set G) ⊆ H) :
    (∀ x ∈ closure T, (fun h => x * h * x⁻¹) '' (H : Set G) = H) ∧
      (closure T = ⊤ → H.Normal) := symmetricTest H T symm checks

#guard_msgs (drop info) in
#check_failure (@symmetricTest G _ : ∀ (H : Subgroup G) (T : Set G),
  (∀ t ∈ T, (fun h => t * h * t⁻¹) '' (H : Set G) ⊆ H) →
  (∀ x ∈ closure T, (fun h => x * h * x⁻¹) '' (H : Set G) = H) ∧ (closure T = ⊤ → H.Normal))

example (H : Subgroup G) (x : G) :
    let L := (fun h => x * h) '' (H : Set G)
    let R := (fun h => h * x) '' (H : Set G)
    let C := (fun h => x * h * x⁻¹) '' (H : Set G)
    (L ⊆ R ↔ C ⊆ H) ∧ (L = R ↔ C = H) := sides H x

example (H : Subgroup G) [Finite H] (x : G)
    (hx : (fun h => x * h) '' (H : Set G) ⊆ (fun h => h * x) '' (H : Set G)) :
    (fun h => x * h) '' (H : Set G) = (fun h => h * x) '' (H : Set G) :=
  finiteSides H x hx

example :
    let b : ℚ ≃ᵃ[ℚ] ℚ := AffineEquiv.constVAdd ℚ ℚ (1 : ℚ)
    let a : ℚ ≃ᵃ[ℚ] ℚ := AffineEquiv.homothetyUnitsMulHom (0 : ℚ) (Units.mk0 2 (by norm_num))
    let H := zpowers b
    a ∈ passing H ∧ a⁻¹ ∉ passing H ∧ a ∉ normalizer (H : Set (ℚ ≃ᵃ[ℚ] ℚ)) := dilation

example :
    let b : ℚ ≃ᵃ[ℚ] ℚ := AffineEquiv.constVAdd ℚ ℚ (1 : ℚ)
    let a : ℚ ≃ᵃ[ℚ] ℚ := AffineEquiv.homothetyUnitsMulHom (0 : ℚ) (Units.mk0 2 (by norm_num))
    let H := zpowers b
    let K := closure ({a, b} : Set (ℚ ≃ᵃ[ℚ] ℚ))
    a ∈ passing H ∧ a⁻¹ ∈ closure ({a} : Set (ℚ ≃ᵃ[ℚ] ℚ)) ∧ a⁻¹ ∉ passing H ∧
      H ≤ K ∧ b ∈ passing H ∧ ¬ (H.subgroupOf K).Normal := missingLetter

example :
    let b : ℚ ≃ᵃ[ℚ] ℚ := AffineEquiv.constVAdd ℚ ℚ (1 : ℚ)
    let a : ℚ ≃ᵃ[ℚ] ℚ := AffineEquiv.homothetyUnitsMulHom (0 : ℚ) (Units.mk0 2 (by norm_num))
    let H := zpowers b
    let L := (fun h => a * h) '' (H : Set (ℚ ≃ᵃ[ℚ] ℚ))
    let R := (fun h => h * a) '' (H : Set (ℚ ≃ᵃ[ℚ] ℚ))
    L ⊆ R ∧ b * a ∈ R ∧ b * a ∉ L := differentSides

#print axioms passes
#print axioms inverseTest
#print axioms reversible
#print axioms symmetricTest
#print axioms sides
#print axioms rulerWork
#print axioms lettersWork
#print axioms sideWork

open Arche.Lessons.Cosets.NormalSubgroups

-- A change to the tested quantifier or to the division of labour between
-- the two directions cannot pass on the strength of the conclusion alone.
open Lean in
def checkRoute (name : Name) (deps : List Name) : Elab.Command.CommandElabM Unit := do
  let info ← getConstInfo name
  let some body := info.value? (allowOpaque := true) | throwError "No body for {name}"
  -- Lean may lift a field proof from a structure literal into a local
  -- auxiliary theorem. Follow those children, never an unrelated import.
  let mut uses := body.getUsedConstants
  for child in uses do
    if name.isPrefixOf child then
      if let some proof := (← getConstInfo child).value? (allowOpaque := true) then
        uses := uses ++ proof.getUsedConstants
  for dep in deps do
    unless uses.contains dep do
      throwError "{name} does not use {dep} in {uses.toList}"
  for ax in ← collectAxioms name do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "{name} uses {ax}"

open Lean in
run_cmd do
  checkRoute ``passing [``Arche.Lessons.Foundations.FirstConsequences.inverseProduct]
  checkRoute ``both [``inverseTest, ``mem_normalizer_iff_conj_image_eq]
  checkRoute ``reversible [``both, ``Arche.Lessons.Foundations.FirstConsequences.rightInverseUnique, ``Units.ext]
  checkRoute ``symmetricTest [``both, ``Arche.Lessons.Foundations.GeneratedSubgroup.closureMinimal, ``normalizer_eq_top_iff]
  checkRoute ``sides [``Set.image_subset_image_iff, ``Function.Injective.image_injective]
  checkRoute ``dilation [``rationalAffineConjugationProperWithEqualCountableCardinality]
  checkRoute ``finiteSides [``sides, ``finiteConjugateInclusionGivesEquality]
  checkRoute ``rulerWork [``dilation, ``passes, ``inverseTest, ``reversible]
  checkRoute ``lettersWork [``missingLetter, ``symmetricTest]
  checkRoute ``sideWork [``sides, ``differentSides, ``finiteSides]
  let entry := fun (slug : String) (route : List Name) =>
    let key := "grp.cosets.one-way-" ++ slug
    (key ++ ".proof", Json.mkObj [("proves", toJson key),
      ("steps", toJson (route.map fun n => [n.toString]))])
  let imported := Json.mkObj [
    entry "monoid" [``passing, ``passes],
    entry "inverse" [``inverseTest],
    entry "units" [``both, ``reversible],
    entry "generators" [``symmetricTest],
    entry "sides" [``sides]]
  let source ← IO.FS.readFile "../library/evidence/routes/one-way.json"
  let .ok expected := Json.parse source | throwError "Invalid proof witness"
  unless imported == expected do throwError "Imported steps differ from the reading"
  IO.println s!"Proof evidence: {imported.compress}"
