import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Arche.RingSpectrum
variable {R : Type*} [CommRing R]

example (e : R) (he : e * e = e) :
    D (1-e) = (D e)ᶜ ∧ IsClopen (D e) ∧ IsClopen (D (1-e)) :=
  partition e he

example : ∃ c : ZMod 15 ≃+* ZMod 3 × ZMod 5,
    (∀ x, c x = (mod3 x, mod5 x)) ∧
    (∀ (u : ZMod 3) (v : ZMod 5), c.symm (u,v) = 10 * u.val + 6 * v.val) ∧
    c 10 = (1,0) ∧ c 6 = (0,1) ∧
    (∀ x, c (x * 10) = (mod3 x, 0) ∧ c (x * 6) = (0, mod5 x)) :=
  factors

example : D (10 : ZMod 15) = {atThree} ∧ D (6 : ZMod 15) = {atFive} ∧
    atThree ≠ atFive ∧ (∀ P : PrimeSpectrum (ZMod 15), P = atThree ∨ P = atFive) ∧
    IsClopen (D (10 : ZMod 15)) ∧ IsClopen (D (6 : ZMod 15)) :=
  readers

example : Function.Surjective thin ∧
    (∀ x, thin x = 0 ↔ x = 0 ∨ x = 6) ∧ (∀ x y, thin x = 0 → thin y = 0 → x * y = 0) ∧
    thin 3 = 3 ∧ (3 : ZMod 6) * 3 = 3 ∧ (3 : ZMod 12) * (1-3) = 6 ∧
    (6 : ZMod 12) ≠ 0 ∧ (6 : ZMod 12) * 6 = 0 ∧
    (3 : ZMod 12) * 3 ≠ 3 ∧ D (1-3 : ZMod 12) = (D (3 : ZMod 12))ᶜ ∧
    IsClopen (D (3 : ZMod 12)) ∧ IsClopen (D (1-3 : ZMod 12)) ∧
    (3 : ZMod 12) * 3 = 9 ∧ (9 : ZMod 12) * 9 = 9 ∧ thin 9 = 3 ∧
    D (9 : ZMod 12) = D (3 : ZMod 12) :=
  repair

example (U : Set (PrimeSpectrum R)) (h : IsClopen U) :
    ∃ e : R, e * e = e ∧ D e = U ∧ D (1-e) = Uᶜ :=
  realise U h

example :
    coordinates '' (Arche.RingSplitting.part (10 : ZMod 15) : Set (ZMod 15)) = {z | z.2 = 0} ∧
    coordinates '' (Arche.RingSplitting.part (6 : ZMod 15) : Set (ZMod 15)) = {z | z.1 = 0} :=
  ranges

example (P : PrimeSpectrum R) (a : R) (n : ℕ) (h : a ^ n ∈ P.asIdeal) :
    a ∈ P.asIdeal := powerTest P a n h
example (P : PrimeSpectrum R) (a : R) (h : IsNilpotent a) : a ∈ P.asIdeal :=
  invisible P a h

open Lean in
run_cmd do
  for (decl, steps) in [
      (``common, [``Ideal.mul_mem_left, ``Ideal.mul_mem_right]),
      (``palette, []),
      (``internalUnits, [``Arche.RingSplitting.ringProduct, ``selectors]),
      (``apart, [``Ideal.mul_mem_left]),
      (``bells, [``Ideal.IsPrime.mem_or_mem, ``apart, ``PrimeSpectrum.isOpen_basicOpen]),
      (``partition, [``Arche.RingSplitting.complement, ``bells]),
      (``selectors, [``Arche.RingSplitting.complement]),
      (``forward, [``digits, ``map_add, ``map_mul, ``map_natCast, ``ZMod.natCast_zmod_val]),
      (``back, [``sheets, ``Arche.RingSplitting.rejoin]),
      (``coordinates, [``back, ``forward, ``RingHom.prod]),
      (``axes, [``ten, ``six]),
      (``factors, [``coordinates, ``axes]),
      (``ranges, [``coordinates, ``axes]),
      (``identify, [``Ideal.IsPrime.mem_or_mem_of_mul_eq_zero, ``Ideal.mul_mem_right]),
      (``seeTen, [``identify, ``axes, ``ten, ``mul_inv_cancel₀]),
      (``seeSix, [``identify, ``axes, ``six, ``mul_inv_cancel₀]),
      (``readers, [``partition, ``seeTen, ``seeSix]),
      (``thickening, [``ZMod.castHom_surjective]),
      (``powerTest, [``Ideal.IsPrime.one_notMem, ``Ideal.IsPrime.mem_or_mem]),
      (``invisible, [``powerTest]),
      (``sameSignal, [``Ideal.IsPrime.mem_or_mem, ``Ideal.mul_mem_left]),
      (``falseLift, [``invisible, ``bells]),
      (``repair, [``falseLift, ``thickening, ``sameSignal]),
      (``slips, [``PrimeSpectrum.isClosed_iff_zeroLocus_ideal, ``PrimeSpectrum.zeroLocus_sup,
        ``PrimeSpectrum.zeroLocus_empty_iff_eq_top, ``Submodule.mem_sup]),
      (``errorPower, [``nilpotent_iff_mem_prime, ``pow_succ]),
      (``powered, [``IsCoprime.pow, ``mul_pow]),
      (``realise, [``slips, ``errorPower, ``powered, ``apart, ``partition])] do
    let some body := (← getConstInfo decl).value? (allowOpaque := true)
      | throwError "No body for {decl}"
    let used := body.getUsedConstants
    for step in steps do
      unless used.contains step do throwError "{decl} must use {step}"
    for ax in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"

-- The proposed reverse argument has one sound step.
example (a : R) (opp : D (1-a) = (D a)ᶜ) (P : PrimeSpectrum R) :
    a * (1-a) ∈ P.asIdeal :=
  common a opp P

example : (List.range 3).map (fun i => (10 : ZMod 15) * i) = [0,10,5] ∧
    (List.range 5).map (fun i => (6 : ZMod 15) * i) = [0,6,12,3,9] :=
  palette

-- The two axes, with identity laws inherited from the central splitting.
example :
    Arche.RingSplitting.Identity (Arche.RingSplitting.part (10 : ZMod 15)) 10 ∧
    Arche.RingSplitting.Identity (Arche.RingSplitting.part (6 : ZMod 15)) 6 :=
  internalUnits

-- Pin the representation and quoted arithmetic at the public boundary.
example (a : R) (P : PrimeSpectrum R) : P ∈ D a ↔ a ∉ P.asIdeal :=
  PrimeSpectrum.mem_basicOpen a P
example (a : R) : IsNilpotent a ↔ ∀ J : Ideal R, J.IsPrime → a ∈ J :=
  nilpotent_iff_mem_prime
example : mod3 = ZMod.castHom (by decide : 3 ∣ 15) (ZMod 3) ∧
    mod5 = ZMod.castHom (by decide : 5 ∣ 15) (ZMod 5) ∧
    thin = ZMod.castHom (by decide : 6 ∣ 12) (ZMod 6) := ⟨rfl,rfl,rfl⟩
example : atThree.asIdeal = RingHom.ker mod3 ∧ atFive.asIdeal = RingHom.ker mod5 := ⟨rfl,rfl⟩
