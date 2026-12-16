import Arche

open Polynomial IntermediateField
open Arche.RootChoices

variable {K E L : Type*} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
    {a : E} (h : IsIntegral K a)

include h in
example {b : L} (hb : aeval b (minpoly K a) = 0) :
    ∃! f : K⟮a⟯ →ₐ[K] L, f (AdjoinSimple.gen K a) = b ∧
      Function.Injective f ∧ ∀ p : K[X], f (aeval (AdjoinSimple.gen K a) p) = aeval b p :=
  extendOnce h hb

include h in
example : Finite (K⟮a⟯ →ₐ[K] L) ∧
    Nat.card (K⟮a⟯ →ₐ[K] L) = Fintype.card ((minpoly K a).rootSet L) :=
  count L h

include h in
example (s : ((minpoly K a).map (algebraMap K L)).Splits) :
    Nat.card (K⟮a⟯ →ₐ[K] L) = (minpoly K a).natSepDegree ∧
    (Nat.card (K⟮a⟯ →ₐ[K] L) = Module.finrank K K⟮a⟯ ↔ (minpoly K a).Separable) :=
  splitCount h s

#print axioms Arche.RootChoices.extendOnce
#print axioms Arche.RootChoices.count
#print axioms Arche.RootChoices.splitCount

example :
    minpoly ℚ realCube = cubic ∧ cubic.Separable ∧
    Module.finrank ℚ ℚ⟮realCube⟯ = 3 ∧
    IsEmpty (ℚ⟮realCube⟯ →ₐ[ℚ] ℚ) ∧
    Nat.card (ℚ⟮realCube⟯ →ₐ[ℚ] ℝ) = 1 ∧
    Nat.card (ℚ⟮realCube⟯ →ₐ[ℚ] ℂ) = 3 ∧
    ¬ (cubic.map (algebraMap ℚ ℝ)).Splits ∧
    ¬ (cubic.map (algebraMap ℚ ℚ⟮realCube⟯)).Splits ∧
    ¬ Normal ℚ ℚ⟮realCube⟯ :=
  threeTargets

#print axioms Arche.RootChoices.threeTargets

example :
    ∃ b : AlgebraicClosure (RatFunc (ZMod 2)),
      b ^ 2 = algebraMap Base (AlgebraicClosure Base) RatFunc.X ∧
      minpoly Base b = squareTest ∧
      Module.finrank Base Base⟮b⟯ = 2 ∧
      (squareTest.map (algebraMap Base (AlgebraicClosure Base))) = (X - C b)^2 ∧
      Nat.card (Base⟮b⟯ →ₐ[Base] AlgebraicClosure Base) = 1 ∧
      ¬ squareTest.Separable ∧ IsPurelyInseparable Base Base⟮b⟯ ∧ Normal Base Base⟮b⟯ :=
  repeated

#print axioms Arche.RootChoices.repeated

include h in
example [IsAlgClosed L] :
    Nonempty (K⟮a⟯ →ₐ[K] L) ∧ Nat.card (K⟮a⟯ →ₐ[K] L) = (minpoly K a).natSepDegree :=
  closedCount L h

example {b : Ω} (hb : b ^ 2 = algebraMap Base Ω RatFunc.X) :
    minpoly Base b = squareTest ∧ Module.finrank Base Base⟮b⟯ = 2 ∧
    squareTest.map (algebraMap Base Ω) = (X - C b)^2 ∧
    Nat.card (Base⟮b⟯ →ₐ[Base] Ω) = 1 ∧
    ¬ squareTest.Separable ∧ IsPurelyInseparable Base Base⟮b⟯ ∧ Normal Base Base⟮b⟯ :=
  squareCase hb

example {b : Ω} (hb : b ^ 2 = algebraMap Base Ω RatFunc.X) :
    Nat.card (ℚ⟮realCube⟯ →ₐ[ℚ] ℝ) = 1 ∧ Nat.card (ℚ⟮realCube⟯ →ₐ[ℚ] ℂ) = 3 ∧
    Nat.card (Base⟮b⟯ →ₐ[Base] Ω) = 1 :=
  diagnose hb

#print axioms Arche.RootChoices.closedCount
#print axioms Arche.RootChoices.squareCase
#print axioms Arche.RootChoices.diagnose

open Lean in
run_cmd do
  for (decl, steps) in [
      (``forced, [``aeval_algHom_apply, ``aeval_gen_minpoly]),
      (``longWord, [``aeval_modByMonic_eq_self_of_root, ``PowerBasis.constr_pow_aeval]),
      (``Arche.RootChoices.product, [``longWord, ``PowerBasis.exists_eq_aeval']),
      (``extendOnce, [``longWord, ``Arche.RootChoices.product, ``PowerBasis.algHom_ext]),
      (``Arche.RootChoices.count, [``choices, ``Nat.card_congr]),
      (``splitCount, [``Arche.RootChoices.count, ``card_rootSet_eq_natDegree_iff_of_splits,
        ``natSepDegree_eq_of_splits, ``IntermediateField.adjoin.finrank]),
      (``closedCount, [``extendOnce, ``splitCount, ``IsAlgClosed.exists_aeval_eq_zero]),
      (``oneReal, [``cubeValue, ``Odd.pow_injective]),
      (``noFraction, [``oneReal]),
      (``cubeMinimum, [``noFraction, ``irreducible_X_pow_sub_C_of_prime, ``Irreducible.separable]),
      (``threeTargets, [``cubeMinimum, ``forced, ``Arche.RootChoices.count, ``splitCount, ``Normal.splits]),
      (``noSquare, [``RatFunc.intDegree_mul, ``RatFunc.intDegree_X]),
      (``squareMinimum, [``noSquare, ``irreducible_X_pow_sub_C_of_prime]),
      (``doubleFactor, [``sub_pow_char]),
      (``singleImage, [``Arche.RootChoices.count, ``eq_zero_of_pow_eq_zero]),
      (``squareCase, [``squareMinimum, ``doubleFactor, ``singleImage, ``splitCount,
        ``isPurelyInseparable_adjoin_simple_iff_pow_mem, ``IsPurelyInseparable.normal]),
      (``repeated, [``IsAlgClosed.exists_pow_nat_eq, ``squareCase]),
      (``diagnose, [``threeTargets, ``squareCase])] do
    let .thmInfo info ← getConstInfo decl | throwError "expected a theorem"
    for step in steps do
      unless info.value.getUsedConstants.contains step do logError m!"{decl} must use {step}"
    for ax in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"{decl} depends on {ax}"
  let .defnInfo e ← getConstInfo ``choices | throwError "expected an equivalence"
  -- The kernel stores the proof fields of an equivalence in auxiliary declarations.
  let mut used := e.value.getUsedConstants
  for name in e.value.getUsedConstants do
    if (``choices).isPrefixOf name then
      if let .thmInfo proof ← getConstInfo name then
        used := used ++ proof.value.getUsedConstants
  for step in [``forced, ``extendOnce, ``PowerBasis.algHom_ext] do
    unless used.contains step do logError m!"choices must use {step}"
