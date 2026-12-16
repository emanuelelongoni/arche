import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Arche.ForcedMaps

example : (2 : ZMod 3) + 2 = 1 ∧ (2 : ZMod 3)*0 = 0 ∧
    (2 : ZMod 3)*1 = 2 ∧ (2 : ZMod 3)*2 = 1 := marks

example : (1:ℚ)/2 = 3/6 ∧ (2:ZMod 3)*2 = 1 ∧
    (∀ x : ZMod 3, 2*x = 1 ↔ x = 2) ∧
    (∀ x : ZMod 3, 6*x = 3) ∧
    (∀ x : ZMod 3, 3*x ≠ 1) ∧
    ¬ ∃ H : ℚ →+* ZMod 3, ∀ n : ℤ, H (n : ℚ) = (n : ZMod 3) :=
  clock

section Quotient
variable {R S : Type*} [Ring R] [Ring S] (I : Ideal R) [I.IsTwoSided] (f : R →+* S)

example (g : R ⧸ I →+* S) (e : g.comp (Ideal.Quotient.mk I) = f) : I ≤ RingHom.ker f :=
  lost I f g e

example : (∃! g : R ⧸ I →+* S, g.comp (Ideal.Quotient.mk I) = f) ↔ I ≤ RingHom.ker f :=
  descent I f

example : ∃ g : R ⧸ RingHom.ker f →+* S,
    g.comp (Ideal.Quotient.mk (RingHom.ker f)) = f ∧
    (∀ x, g x = 0 ↔ x = 0) ∧ Function.Injective g ∧ Set.range g = Set.range f :=
  kernelCase f

example : ∃ g : ℤ ⧸ RingHom.ker (RingHom.id ℤ) →+* ℤ,
    g.comp (Ideal.Quotient.mk (RingHom.ker (RingHom.id ℤ))) = RingHom.id ℤ ∧
    g 1 = 1 ∧ g 1 ≠ 0 ∧ g 0 = 0 ∧ g 0 ≠ 1 :=
  printedFibre
end Quotient

section Fractions
variable {D K F : Type*} [CommRing D] [IsDomain D] [Field K] [Field F]
  [Algebra D K] [IsFractionRing D K] (f : D →+* F)

example : (∀ b, b ≠ 0 → f b ≠ 0) ↔ Function.Injective f :=
  denominatorTest f

example (H : K →+* F) (e : H.comp (algebraMap D K) = f) : ∀ b, b ≠ 0 → f b ≠ 0 :=
  denominators f H e

example : (∃! H : K →+* F, H.comp (algebraMap D K) = f) ↔ ∀ b, b ≠ 0 → f b ≠ 0 :=
  extensionTest K f

example (H : K →+* F) (e : H.comp (algebraMap D K) = f) :
    (∀ a b : D, b ≠ 0 → H (algebraMap D K a / algebraMap D K b) = f a / f b) ∧
    Function.Injective H :=
  embedding f H e
end Fractions

section Prime
variable (p : ℕ) [Fact p.Prime]

example :
    (∃! g : ℤ ⧸ Ideal.span ({2 * (p : ℤ)} : Set ℤ) →+* ZMod p,
      g.comp (Ideal.Quotient.mk _) = Int.castRingHom (ZMod p)) ∧
    ¬ ∃ g : ℤ ⧸ Ideal.span ({(p : ℤ) + 1} : Set ℤ) →+* ZMod p,
      g.comp (Ideal.Quotient.mk _) = Int.castRingHom (ZMod p) :=
  twoQuotients p

example :
    Int.castRingHom (ZMod p) 1 = 1 ∧ (p : ℤ) ≠ 0 ∧
    Int.castRingHom (ZMod p) p = 0 ∧
    ¬ Function.Injective (Int.castRingHom (ZMod p)) ∧
    ¬ ∃ H : ℚ →+* ZMod p, H.comp (algebraMap ℤ ℚ) = Int.castRingHom (ZMod p) :=
  lostPrime p

example :
    (∀ a b c d : ℤ, b ≠ 0 → d ≠ 0 → (b : ZMod p) ≠ 0 → (d : ZMod p) ≠ 0 →
      (a : ℚ) / b = (c : ℚ) / d → (a : ZMod p) / b = (c : ZMod p) / d) ∧
    (∀ a b : ℤ, b ≠ 0 → (a : ℚ) / b = 1 / p → b = a * p ∧ (b : ZMod p) = 0) ∧
    (p : ℚ) / p = 1 / 1 ∧ (p : ZMod p) = 0 ∧ (1 : ZMod p) ≠ 0 ∧ (1 : ZMod p) / 1 = 1 :=
  goodNames p
end Prime

open Lean in
run_cmd do
  for (decl, steps) in [
      (``marks, []),
      (``clock, [``marks, ``map_mul, ``map_one]),
      (``lost, [``Ideal.Quotient.eq_zero_iff_mem, ``map_zero]),
      (``sameClass, [``Ideal.Quotient.eq, ``map_sub, ``sub_eq_zero]),
      (``nameClass, [``Ideal.Quotient.mk_surjective, ``sameClass]),
      (``classLaws, [``Ideal.Quotient.mk_surjective, ``map_add, ``map_mul, ``map_zero, ``map_one]),
      (``everyClass, [``Ideal.Quotient.mk_surjective]),
      (``descent, [``lost, ``nameClass, ``classLaws, ``everyClass]),
      (``byDifference, [``map_sub, ``sub_eq_zero]),
      (``kernelCase, [``descent, ``byDifference, ``Ideal.Quotient.eq_zero_iff_mem,
        ``RingHom.mem_ker, ``Ideal.Quotient.mk_surjective]),
      (``printedFibre, [``kernelCase, ``map_one, ``map_zero]),
      (``denominators, [``map_mul, ``mul_div_cancel₀, ``map_one, ``zero_ne_one]),
      (``denominatorTest, [``byDifference, ``map_zero]),
      (``forced, [``denominators, ``mul_div_cancel₀, ``eq_div_iff, ``map_mul]),
      (``sameFraction, [``div_eq_div_iff, ``IsFractionRing.injective, ``map_mul]),
      (``names, [``IsFractionRing.div_surjective]),
      (``nameFraction, [``names, ``sameFraction]),
      (``fractionLaws, [``names, ``div_add_div, ``div_mul_div_comm, ``mul_ne_zero,
        ``map_add, ``map_mul, ``map_zero, ``map_one]),
      (``everyFraction, [``names, ``forced]),
      (``extensionTest, [``denominators, ``nameFraction, ``fractionLaws, ``everyFraction]),
      (``embedding, [``forced, ``byDifference, ``denominatorTest, ``div_eq_zero_iff]),
      (``reducePrime, [``ZMod.natCast_self]),
      (``twoQuotients, [``descent, ``lost, ``Ideal.span_singleton_le_iff_mem, ``reducePrime]),
      (``lostPrime, [``map_one, ``reducePrime, ``denominatorTest, ``denominators]),
      (``goodNames, [``sameFraction, ``div_eq_div_iff, ``ZMod.natCast_self])] do
    let some body := (← getConstInfo decl).value? (allowOpaque := true)
      | throwError "No body for {decl}"
    let used := body.getUsedConstants
    for step in steps do
      unless used.contains step do throwError "{decl} must use {step}"
    for ax in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"
