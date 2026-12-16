import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open IntermediateField Arche.Fixing
noncomputable section
local instance : Algebra ℚ E := ratAlg

example {k E : Type*} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E) :
    Module.finrank K E = 1 ↔ K = ⊤ := degreeOne K

example {J : Type*} [Group J] (I : Subgroup J) :
    I.index = 1 ↔ I = ⊤ := indexOne I

#print axioms Arche.Fixing.degreeOne
#print axioms Arche.Fixing.indexOne

example {k E : Type*} [Field k] [Field E] [Algebra k E]
    (K : IntermediateField k E) (I : Subgroup (E ≃ₐ[k] E)) :
    (K ≤ fixedField I ↔ I ≤ K.fixingSubgroup) ∧ K ≤ fixedField K.fixingSubgroup ∧
      I ≤ (fixedField I).fixingSubgroup := checklist K I

example : (∀ x y : Bool, y ≤ forget x ↔ x ≤ forget y) ∧ forget (forget false) ≠ false :=
  wrongReturn

example : r ^ 2 = 2 ∧ i ^ 2 = -1 ∧ s ^ 2 = -2 := squares

example : σ three r ≠ r ∧ σ three i ≠ i ∧ σ three (r * i) = r * i := culprit

example (K : Fields) : K = ⊥ ∨ K = ⊤ ∨ K = ℚ⟮r⟯ ∨ K = ℚ⟮i⟯ ∨ K = ℚ⟮s⟯ := allFields K

example : ℚ⟮r⟯ ⊓ ℚ⟮i⟯ = (⊥ : Fields) ∧ ℚ⟮r⟯ ⊔ ℚ⟮i⟯ = (⊤ : Fields) :=
  twoBranches rows.1 rows.2.1 (by decide) (by decide) (by decide)

example : Module.finrank ℚ ℚ⟮r⟯ = 2 := quadratic rows.1 (by decide)

example : ∀ τ ∈ ℚ⟮i⟯.fixingSubgroup, τ (r * i) = r * i → τ r = r := changeBase.2.2
example (H : Subgroup G) :
    (∀ a, σ a ∈ H ↔ a = 1 ∨ a = three) ↔ fixedField H = ℚ⟮s⟯ :=
  partners _ _ rows.2.2 H

example (K L : Fields) (a b : Label) (ha : Row K a) (hb : Row L b)
    (na : a ≠ 1) (nb : b ≠ 1) (ne : a ≠ b) : K ⊓ L = ⊥ ∧ K ⊔ L = ⊤ :=
  twoBranches ha hb na nb ne

#print axioms Arche.Fixing.allFields
#print axioms Arche.Fixing.twoBranches
#print axioms Arche.Fixing.changeBase

open Lean in
run_cmd do
  for (decl, steps) in [
      (``degreeOne, [``finrank_eq_one_iff', ``inv_eq_of_mul_eq_one_right]),
      (``indexOne, [``Nat.card_eq_one_iff_unique, ``QuotientGroup.mk_eq_one_iff]),
      (``bothTests, [``degreeOne, ``indexOne]),
      (``reversal, [``IntermediateField.mem_fixedField_iff, ``IntermediateField.mem_fixingSubgroup_iff]),
      (``checklist, [``Arche.TowerReturn.testFix]),
      (``wrongReturn, []),
      (``recover, [``Arche.OrderTransport.fieldInput]),
      (``Arche.Fixing.generator, [``IntermediateField.adjoin_induction]),
      (``cyclotomicInput, [``IsCyclotomicExtension.autEquivPow_symm_apply_zeta]),
      (``ambient, [``IsCyclotomicExtension.adjoin_primitive_root_eq_top]),
      (``halfway, [``sq_eq_one_iff, ``IsPrimitiveRoot.pow_eq_one_iff_dvd]),
      (``squares, [``halfway]),
      (``changes, [``squares]),
      (``signs, [``cyclotomicInput, ``halfway]),
      (``culprit, [``signs, ``changes]),
      (``rows, [``signs, ``labels, ``changes, ``Arche.Fixing.generator]),
      (``baseFixers, [``IntermediateField.fixingSubgroup_bot, ``IntermediateField.fixingSubgroup_top]),
      (``endpoints, [``IsGalois.fixedField_eq_iff_fixingSubgroup_eq]),
      (``allGroups, [``twoForceThird, ``bitPatterns, ``groupEq, ``rows]),
      (``allFields, [``recover, ``allGroups]),
      (``partners, [``IsGalois.fixedField_eq_iff_fixingSubgroup_eq]),
      (``twoBranches, [``Arche.OrderTransport.fields, ``Arche.Fixing.full, ``recover]),
      (``quadratic, [``IntermediateField.finrank_eq_fixingSubgroup_index, ``Subgroup.index_mul_card]),
      (``distinctBranches, [``reversal]),
      (``productDiagram, [``culprit, ``allFields, ``quadratic, ``twoBranches]),
      (``changeBase, [``rows, ``recover, ``Arche.Fixing.generator, ``mul_right_cancel₀])] do
    let .thmInfo info ← getConstInfo decl | throwError "expected a theorem"
    -- Lean can factor a large simplification into private proof terms.
    let mut used := info.value.getUsedConstants
    for name in info.value.getUsedConstants do
      if decl.isPrefixOf name then
        if let .thmInfo proof ← getConstInfo name then
          used := used ++ proof.value.getUsedConstants
    for step in steps do
      unless used.contains step do logError m!"{decl} must use {step}"
    for ax in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"{decl} depends on {ax}"
