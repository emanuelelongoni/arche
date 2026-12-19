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
    Nat.card (K⟮a⟯ →ₐ[K] L) = Fintype.card ((minpoly K a).rootSet L) ∧
    ∃ e : (K⟮a⟯ →ₐ[K] L) ≃ (minpoly K a).rootSet L,
      (∀ f, (e f : L) = f (AdjoinSimple.gen K a)) ∧
      ∀ b (p : K[X]), e.symm b (aeval (AdjoinSimple.gen K a) p) = aeval (b : L) p :=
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
      (``substitute, [``Module.Basis.constr]),
      (``shortWord, [``aeval_eq_sum_range', ``PowerBasis.basis_eq_pow, ``Module.Basis.constr_basis]),
      (``longWord, [``aeval_modByMonic_eq_self_of_root, ``shortWord]),
      (``competitor, [``aeval_algHom_apply]),
      (``Arche.RootChoices.product, [``longWord, ``PowerBasis.exists_eq_aeval']),
      (``extendOnce, [``longWord, ``Arche.RootChoices.product, ``PowerBasis.exists_eq_aeval']),
      (``extendUniquely, [``extendOnce, ``competitor, ``PowerBasis.exists_eq_aeval']),
      (``choices, [``forced, ``extendOnce, ``competitor]),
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
    -- Include proof fields extracted into auxiliary declarations of this definition.
    let mut pending := [decl]
    let mut used : Array Name := #[]
    while !pending.isEmpty do
      let name := pending.head!
      pending := pending.drop 1
      let some body := (← getConstInfo name).value? (allowOpaque := true)
        | throwError "No body for {name}"
      for dep in body.getUsedConstants do
        if decl.isPrefixOf dep && !used.contains dep then pending := dep :: pending
        used := used.push dep
        if dep.toString.contains "algHom_ext" ||
            [``PowerBasis.constr_pow_aeval, ``PowerBasis.constr_pow_gen, ``PowerBasis.lift].contains dep then
          throwError "{decl} must not use {dep}"
    for step in steps do
      unless used.contains step do logError m!"{decl} must use {step}"
    for ax in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"{decl} depends on {ax}"
