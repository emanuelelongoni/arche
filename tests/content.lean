import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Polynomial Arche.RingContent

example : (C (6:ℤ)*X+C 9 : ℤ[X]) = C 3*(C 2*X+C 3) ∧
    (C (2:ℤ)*X+C 3).IsPrimitive ∧ (C (6:ℤ)*X+C 9).content = 3 ∧
    ¬ (C (6:ℤ)*X+C 9).IsPrimitive := extractThree

example : f.natDegree = 1 ∧ ¬ IsUnit f ∧ ¬ IsUnit (C (3:ℤ)) ∧ ¬ IsUnit g ∧
    ¬ Irreducible f ∧ ¬ Prime f := overIntegers

example : f.map (Int.castRingHom ℚ) = C 6 * X + C 9 ∧
    f.map (Int.castRingHom ℚ) = C 3 * g.map (Int.castRingHom ℚ) ∧
    C (3:ℚ) * C (1/3) = 1 ∧ IsUnit (C (3:ℚ)) ∧
    ¬ IsUnit (f.map (Int.castRingHom ℚ)) ∧ Irreducible (f.map (Int.castRingHom ℚ)) ∧
    Prime (f.map (Int.castRingHom ℚ)) := overRationals

example : 0 < f.natDegree ∧ Irreducible (f.map (Int.castRingHom ℚ)) ∧ ¬ Irreducible f :=
  failedTransfer

example : liftQ g = C 2 * X + C 3 ∧ ¬ IsUnit (liftQ g) ∧
    Irreducible (liftQ g) ∧ Prime (liftQ g) ∧ Irreducible g ∧ Prime g := companion

example (a b : ℤ[X]) (ha : a.IsPrimitive) (hb : b.IsPrimitive) :
    (a*b).IsPrimitive := gauss a b ha hb

example : (C (6:ℤ)*X+C 4).content = 2 ∧
    ((C (6:ℤ)*X+C 9)*(C 6*X+C 4)).content = 6 ∧
    (C (6:ℤ)*X+C 9)*(C 6*X+C 4) = C 36 * X^2 + C 78 * X + C 36 ∧
    Nat.gcd 36 78 = 6 := productCheck

example (p : ℚ[X]) (hp : p.natDegree = 1) : Irreducible p := linear p hp

example : f.content = 3 ∧ ¬ f.IsPrimitive ∧ g.IsPrimitive ∧
    ¬ IsUnit f ∧ ¬ Irreducible f ∧ ¬ Prime f ∧
    ¬ IsUnit (liftQ f) ∧ Irreducible (liftQ f) ∧ Prime (liftQ f) ∧
    ¬ IsUnit g ∧ Irreducible g ∧ Prime g ∧
    ¬ IsUnit (liftQ g) ∧ Irreducible (liftQ g) ∧ Prime (liftQ g) ∧
    ¬ IsUnit (C (3:ℤ)) ∧ C (3:ℚ) * C (1/3) = 1 ∧ IsUnit (C (3:ℚ)) :=
  lineCheck

example : ¬ IsUnit (6:ZMod 15) ∧ (2:ZMod 15)^2 = 4 ∧
    3 * (2:ZMod 15)^2 + 2 + 1 = 0 := quadraticSlip

example {K : Type*} [Field K] [CharZero K] (a : K) (ha : a^4 = 2) :
    a^4 + 2 ≠ 0 := quarticSlip a ha

open Lean in
run_cmd do
  for (decl, steps) in [
      (``primitivePart, [``C_dvd_iff_dvd_coeff, ``dvd_sub, ``isUnit_of_dvd_one]),
      (``extractThree, [``primitivePart, ``content_C_mul]),
      (``overIntegers, [``extractThree, ``Int.isUnit_iff, ``not_isUnit_of_natDegree_pos,
        ``Prime.irreducible]),
      (``constantUnit, [``eq_C_of_natDegree_eq_zero, ``isUnit_C, ``isUnit_iff_ne_zero]),
      (``linear, [``not_isUnit_of_natDegree_pos, ``natDegree_mul, ``constantUnit]),
      (``overRationals, [``extractThree, ``Polynomial.map_mul, ``linear, ``Irreducible.prime]),
      (``failedTransfer, [``overIntegers, ``overRationals]),
      (``companion, [``linear, ``primitivePart, ``Irreducible.prime,
        ``Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast]),
      (``lineCheck, [``extractThree, ``overIntegers, ``overRationals, ``failedTransfer, ``companion]),
      (``vanishes, [``C_dvd_iff_dvd_coeff, ``coeff_map, ``ZMod.intCast_zmod_eq_zero_iff_dvd]),
      (``gauss, [``Nat.exists_prime_and_dvd, ``vanishes, ``Polynomial.map_mul, ``mul_eq_zero]),
      (``otherPart, [``C_dvd_iff_dvd_coeff, ``dvd_sub, ``content_C_mul]),
      (``shortcut, [``extractThree, ``otherPart, ``gauss, ``content_C_mul]),
      (``Arche.RingContent.expand, []),
      (``checkGcd, [``Nat.gcd_rec]),
      (``productCheck, [``shortcut, ``Arche.RingContent.expand, ``checkGcd]),
      (``quadraticSlip, []), (``quarticSlip, [])] do
    let .thmInfo info ← getConstInfo decl | throwError "expected a theorem"
    for step in steps do
      unless info.value.getUsedConstants.contains step do logError m!"{decl} must use {step}"
    for ax in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"
