import Arche
open Arche.Indets MvPolynomial IntermediateField
variable (k : Type*) [Field k]

example : AlgebraicIndependent k ![x k, y k] ∧
    AlgebraicIndependent k ![x k, s k] ∧ AlgebraicIndependent k ![y k, s k] ∧
    ¬ AlgebraicIndependent k ![x k, y k, s k] := counterexample k

example : IsTranscendenceBasis k ![x k, y k] ∧
    adjoin k {x k, y k} = ⊤ ∧ Transcendental k (x k) ∧
    Transcendental k (y k) ∧ Transcendental k (s k) := basis k

example : IsAlgebraic (adjoin k {x k}) (x k) ∧
    Transcendental (adjoin k {x k}) (y k) ∧
    Transcendental (adjoin k {x k}) (s k) ∧
    ¬ AlgebraicIndependent (adjoin k {x k}) ![y k, s k] ∧
    adjoin (adjoin k {x k}) {y k} = ⊤ ∧
    IsTranscendenceBasis (adjoin k {x k}) ![y k] := changeBase k

example : ¬ AlgebraicIndependent k ![x k, s k, x k * y k] ∧
    IsAlgebraic (adjoin k {s k, x k * y k}) (x k) ∧
    IsAlgebraic (adjoin k {s k, x k * y k}) (y k) := sumProduct k

example : Transcendental k (x k) ∧ Transcendental k (y k) ∧
    Transcendental k (s k) ∧ adjoin k {x k, y k, s k} = ⊤ ∧
    ¬ IsTranscendenceBasis k ![x k, y k, s k] := separate k

example : difference k = (X 2 - X 0 - X 1 : MvPolynomial (Fin 3) k) := rfl
example : difference k ≠ 0 ∧ aeval ![x k, y k, s k] (difference k) = 0 := relation k
example : shift k = (X 1 - X 0 - C (c k) : MvPolynomial (Fin 2) (K k)) := rfl
example : shift k ≠ 0 ∧ aeval ![y k, s k] (shift k) = 0 := newEquation k
example : x k * (s k - x k) = p k := eliminateY k
example : (x k)^2 - s k * x k + p k = 0 := firstRoot k
example : constraint k = (X 0 ^ 2 - X 1 * X 0 + X 2 : MvPolynomial (Fin 3) k) := rfl
example : constraint k ≠ 0 ∧ aeval ![x k, s k, p k] (constraint k) = 0 := constraintTest k
example : quadratic k ≠ 0 ∧ Polynomial.aeval (x k) (quadratic k) = 0 ∧
    Polynomial.aeval (y k) (quadratic k) = 0 := quadraticTest k

-- Include the small characteristic case where two need not be invertible.
example : ¬ AlgebraicIndependent (ZMod 2) ![x (ZMod 2), y (ZMod 2), s (ZMod 2)] :=
  (counterexample _).2.2.2

#print axioms Arche.Indets.counterexample
#print axioms Arche.Indets.separate
#print axioms Arche.Indets.changeBase
#print axioms Arche.Indets.sumProduct

example : AlgebraicIndependent k ![x k, y k] ∧
    AlgebraicIndependent k ![x k, s k] ∧ AlgebraicIndependent k ![y k, s k] ∧
    ¬ AlgebraicIndependent k ![x k, y k, s k] ∧
    IsTranscendenceBasis k ![x k, y k] ∧ adjoin k {x k, y k} = ⊤ := pairs k
example : x k ∉ Set.range (algebraMap k (E k)) ∧
    AlgebraicIndependent k ![y k, s k] ∧ IsAlgebraic (K k) (x k) ∧
    Transcendental (K k) (y k) ∧ Transcendental (K k) (s k) ∧
    ¬ AlgebraicIndependent (K k) ![y k, s k] ∧
    adjoin (K k) {y k} = ⊤ ∧ IsTranscendenceBasis (K k) ![y k] := contrast k

open Lean in
run_cmd do
  for (decl, steps) in [
      (``original, [``readBack, ``IsFractionRing.injective]),
      (``undo, [``original, ``AlgebraicIndependent.eq_zero_of_aeval_eq_zero]),
      (``keepFirst, [``undo]),
      (``keepSecond, [``undo]),
      (``counterexample, [``original, ``keepFirst, ``keepSecond, ``relation]),
      (``fractions, [``IsFractionRing.div_surjective, ``readBack, ``mem_adjoin_iff_div]),
      (``basisOfGeneration, [``isAlgebraic_algebraMap, ``IntermediateField.isAlgebraic_adjoin_iff_top]),
      (``basis, [``fractions, ``original, ``basisOfGeneration, ``AlgebraicIndependent.transcendental]),
      (``pairs, [``counterexample, ``basis, ``fractions]),
      (``contrast, [``keepSecond, ``changeBase, ``basis, ``isAlgebraic_algebraMap]),
      (``separate, [``basis, ``counterexample, ``adjoin.mono]),
      (``paid, [``Polynomial.X_sub_C_ne_zero]),
      (``oneLeft, [``AlgebraicIndependent.transcendental_adjoin, ``IntermediateField.transcendental_adjoin_iff]),
      (``remaining, [``oneLeft, ``original, ``keepFirst]),
      (``tower, [``fractions, ``adjoin_simple_adjoin_simple]),
      (``changeBase, [``paid, ``remaining, ``newEquation, ``tower, ``basisOfGeneration]),
      (``firstRoot, [``eliminateY]),
      (``constraintTest, [``firstRoot]),
      (``rootIdentities, [``firstRoot]),
      (``quadraticTest, [``rootIdentities]),
      (``sumProduct, [``constraintTest, ``quadraticTest])] do
    let .thmInfo info ← getConstInfo decl | throwError "expected a theorem"
    let used := info.value.getUsedConstants
    for step in steps do
      unless used.contains step do logError m!"{decl} must use {step}"
    for ax in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"{decl} depends on {ax}"
