import Arche

open Arche.SwapField
noncomputable section

-- The two axes, the diagonal, the field and the commute square.
example (p : V) :
    Φ p = p.1 • ω + p.2 • (ω^2) ∧ (Φ p)^2 = Φ p.swap ∧
    (p ∈ D ↔ (Φ p)^2 = Φ p) := square p

example : IsCompl D A ∧ ¬ ∃ U : Submodule k V,
    IsCompl D U ∧ ∀ p ∈ U, Prod.swap p ∈ U := lines

example : IsCompl fixed movingLine ∧
    ¬ ∃ U : Submodule k K, IsCompl fixed U ∧ ∀ z ∈ U, z^2 ∈ U := transport

example : Algebra.IsSeparable k K := separate

example (z : K) :
    (z ∈ fixed ↔ z = 0 ∨ z = 1) ∧ (z ∈ movingLine ↔ z = 0 ∨ z = ω) :=
  fieldLines z

example (z : K) : T z = algebraMap k K (Algebra.trace k K z) ∧ T z = z + z^2 :=
  traceFormula z

example : (∀ z, (T z)^2 = T z ∧ T (z^2) = T z ∧ T (T z) = 0) ∧
    T ω = 1 ∧ T 1 = 0 := plain

example : (∀ z, P z = T (ω*z) ∧ (P z)^2 = P z ∧ P (P z) = P z) ∧
    P 1 = 1 ∧ P ω = 1 ∧ P (ω^2) = 0 ∧ P (ω^2) ≠ (P ω)^2 := weighted

-- The witness is the operator F itself, on a plane over two scalars.
example : Module.finrank k K = 2 ∧
    (F.toLinearMap : Module.End k K)^2 = 1 ∧
    (∀ Q : Module.End k K, (2 : k) • Q - 1 = 1) ∧
    ∀ Q : Module.End k K, Q^2 = Q → (2 : k) • Q - 1 ≠ F.toLinearMap := recipe

example (p : V) :
    Φ (p.1+p.2,p.1+p.2) = (Φ p)^2 + Φ p ∧
    ((Φ p)^2 + Φ p = 0 ↔ p ∈ D) := numerator p

example : Set.range T = (fixed : Set K) ∧ LinearMap.ker T = fixed := imageKernel

example (x : K) : F x = x^2 := squares x

example (p : V) : F (Φ p) = Φ p.swap :=
  (squares _).trans (square p).2.1

example (p : V) : project p + (project p.swap).swap = (p.1+p.2,p.1+p.2) :=
  (conjugates p).2.2.2

-- The stronger witness in the return also applies to the actual projection.
example (z : K) : P z + P z - z = z := collapse P z

open Lean in
run_cmd do
  for (decl, steps) in [
      (``lines, [``three, ``Arche.SwapField.split]),
      (``pairSum, [``moves, ``roots, ``back]),
      (``bijection, [``table, ``four, ``three]),
      (``Arche.SwapField.square, [``back, ``swap, ``bit]),
      (``transport, [``lines, ``Arche.SwapField.square, ``Submodule.isCompl_map]),
      (``separate, [``derivativeOne, ``fourth, ``minpoly.dvd, ``Polynomial.Separable.of_dvd]),
      (``traceFormula, [``FiniteField.algebraMap_trace_eq_sum_pow]),
      (``plain, [``traceFormula, ``pairSum, ``back]),
      (``weighted, [``plain, ``Arche.SwapField.cube, ``roots]),
      (``recipe, [``squares, ``back, ``moves, ``collapse]),
      (``numerator, [``Arche.SwapField.square]),
      (``imageKernel, [``plain, ``fieldLines])] do
    let .thmInfo info ← getConstInfo decl | throwError "expected a theorem"
    for step in steps do
      unless info.value.getUsedConstants.contains step do throwError "{decl} must use {step}"
  for decl in [``oneVector, ``lines, ``squares, ``bijection, ``transport, ``fieldLines,
      ``separate, ``weighted, ``recipe, ``conjugates, ``numerator, ``imageKernel] do
    for ax in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"
