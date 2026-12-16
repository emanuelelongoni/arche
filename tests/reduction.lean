import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Polynomial Arche.Reduction

example (p : ℕ) [Fact p.Prime] (f : ℤ[X]) (hf : f ≠ 0) :
    (f.map (Int.castRingHom (ZMod p))).degree = f.degree ↔ ¬ (p:ℤ) ∣ f.leadingCoeff :=
  topTerm p f hf

example (f g : ℤ[X]) (hf : f.IsPrimitive) (dvd : g ∣ f) (nu : ¬ IsUnit g) :
    0 < g.natDegree := primitiveFactor f g hf dvd nu

example (p : ℕ) [Fact p.Prime] (f g h : ℤ[X]) (eq : f = g*h)
    (hf : f ≠ 0) (deg : (res p f).degree = f.degree) :
    (res p g).natDegree = g.natDegree ∧ (res p h).natDegree = h.natDegree :=
  keepBoth p f g h eq hf deg

example (p : ℕ) [Fact p.Prime] (f : ℤ[X]) (prim : f.IsPrimitive)
    (deg : (f.map (Int.castRingHom (ZMod p))).degree = f.degree)
    (irr : Irreducible (f.map (Int.castRingHom (ZMod p)))) : Irreducible f :=
  testPrime p f prim deg irr

example : (X^2 + X + 1 : (ZMod 2)[X]).natDegree = 2 ∧
    (X^2 + X + 1 : (ZMod 2)[X]).eval 0 = 1 ∧
    (X^2 + X + 1 : (ZMod 2)[X]).eval 1 = 1 ∧
    (∀ x : ZMod 2, ¬ IsRoot (X^2 + X + 1) x) ∧
    Irreducible (X^2 + X + 1 : (ZMod 2)[X]) := binaryCheck

example : res 2 (X^2 + X + 1) = X^2 + X + 1 ∧
    res 2 (C 3 * X^2 + C 3 * X + C 3) = X^2 + X + 1 ∧
    res 2 (C 2 * X^3 + C 3 * X^2 + C 3 * X + C 1) = X^2 + X + 1 := parityImages

example : original = X^2 + X + 1 ∧ original.IsPrimitive ∧
    original.degree = 2 ∧ (res 2 original).degree = original.degree ∧
    res 2 original = X^2 + X + 1 ∧ Irreducible (res 2 original) ∧
    Irreducible original := firstCheck

example : scaled = C 3 * X^2 + C 3 * X + C 3 := rfl
example : cubic = C 2 * X^3 + C 3 * X^2 + C 3 * X + C 1 := rfl

example : scaled = C 3 * original ∧ scaled.content = 3 ∧ ¬ scaled.IsPrimitive ∧
    ¬ IsUnit (C (3:ℤ)) ∧ ¬ IsUnit original ∧ ¬ Irreducible scaled ∧
    res 2 (C 3) = 1 ∧ res 2 scaled = X^2 + X + 1 ∧
    (res 2 scaled).degree = scaled.degree ∧ Irreducible (res 2 scaled) := contentTrap

example : cubic.IsPrimitive ∧ cubic = (C 2 * X + 1) * original ∧
    ¬ IsUnit (C (2:ℤ) * X + 1) ∧ ¬ IsUnit original ∧ ¬ Irreducible cubic ∧
    res 2 (C 2 * X + 1) = 1 ∧ res 2 cubic = X^2 + X + 1 ∧
    cubic.degree = 3 ∧ (res 2 cubic).degree = 2 ∧ Irreducible (res 2 cubic) := degreeTrap

example : res 2 original = res 2 scaled ∧ res 2 scaled = res 2 cubic ∧
    Irreducible (res 2 original) ∧ Irreducible original ∧
    ¬ Irreducible scaled ∧ ¬ Irreducible cubic := threeCheck

example : repair = C 3 * X^2 + X + 1 ∧ repair.IsPrimitive ∧ repair.degree = 2 ∧
    res 3 repair = X + 1 ∧ (res 3 repair).degree = 1 ∧
    res 2 repair = X^2 + X + 1 ∧ (res 2 repair).degree = repair.degree ∧
    Irreducible (res 2 repair) ∧ Irreducible repair ∧
    (res 5 repair).degree = repair.degree ∧ (res 5 repair).eval 1 = 0 ∧
    res 5 repair = (X - 1) * (C 3 * X - 1) ∧
    ¬ IsUnit (X - 1 : (ZMod 5)[X]) ∧ ¬ IsUnit (C (3:ZMod 5)*X - 1) ∧
    ¬ Irreducible (res 5 repair) := repairCheck

example : repair.IsPrimitive ∧ Irreducible repair ∧
    (res 5 repair).degree = repair.degree ∧ ¬ Irreducible (res 5 repair) := converseTrap

-- Check the critical steps as well as the end propositions.
open Lean in
run_cmd do
  for (decl, steps) in [
      (``topTerm, [``degree_map_le, ``le_degree_of_ne_zero, ``coeff_map,
        ``ZMod.intCast_zmod_eq_zero_iff_dvd]),
      (``primitiveFactor, [``eq_C_of_natDegree_le_zero, ``isUnit_C]),
      (``keepBoth, [``Polynomial.map_mul, ``natDegree_mul, ``natDegree_map_le]),
      (``testPrime, [``irreducible_or_factor, ``primitiveFactor, ``keepBoth,
        ``not_isUnit_of_natDegree_pos, ``Irreducible.isUnit_or_isUnit]),
      (``binaryCheck, [``irreducible_of_degree_le_three_of_not_isRoot]),
      (``parityImages, [``Polynomial.map_add, ``Polynomial.map_mul, ``Polynomial.map_pow,
        ``map_C, ``map_X]),
      (``primitiveAtOne, [``C_dvd_iff_dvd_coeff]),
      (``Arche.Reduction.basic, [``primitiveAtOne]),
      (``firstCheck, [``Arche.Reduction.basic, ``topTerm, ``binaryCheck, ``testPrime]),
      (``contentTrap, [``Arche.Reduction.basic, ``binaryCheck, ``content_C_mul]),
      (``degreeTrap, [``primitiveAtOne, ``degree_cubic, ``binaryCheck]),
      (``threeCheck, [``parityImages, ``binaryCheck, ``contentTrap, ``degreeTrap, ``firstCheck]),
      (``design, [``primitiveAtOne]),
      (``loseAtThree, [``degree_linear]),
      (``proveAtTwo, [``topTerm, ``binaryCheck, ``testPrime]),
      (``splitAtFive, [``topTerm, ``not_isUnit_of_natDegree_pos]),
      (``converseTrap, [``proveAtTwo, ``splitAtFive]),
      (``repairCheck, [``design, ``loseAtThree, ``proveAtTwo, ``splitAtFive, ``converseTrap])] do
    let .thmInfo info ← getConstInfo decl | throwError "expected a theorem"
    if decl == ``parityImages then
      for later in [``contentTrap, ``degreeTrap, ``firstCheck] do
        if info.value.getUsedConstants.contains later then
          logError m!"the parity calculation must be independent of {later}"
    for step in steps do
      unless info.value.getUsedConstants.contains step do logError m!"{decl} must use {step}"
    for ax in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"
