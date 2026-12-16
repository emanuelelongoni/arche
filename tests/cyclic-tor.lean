import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open CategoryTheory TensorProduct
open Arche.CyclicTor

example (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    Nonempty ((((Tor' (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ZMod m))).obj
      (ModuleCat.of ℤ (ZMod n))) ≃ₗ[ℤ] ZMod (m.gcd n)) :=
  cyclic m n hm hn

open LinearMap (ker range)
open scoped ZeroObject

example (n : ℕ) (hn : 0 < n) :
    (∀ a x, dial n (a ⊗ₜ[ℤ] x) = a • x) ∧
    (∀ x, (dial n).symm x = 1 ⊗ₜ[ℤ] x) ∧
    (∀ x, dial n (1 ⊗ₜ[ℤ] x) = x) ∧
    (∀ a x, (1 : ℤ) ⊗ₜ[ℤ] (a • (x : ZMod n)) = (a : ℤ) ⊗ₜ[ℤ] x) :=
  calibrate n hn

example (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    (∀ x, (times m).rTensor (ZMod n) (1 ⊗ₜ[ℤ] x) = (m : ℤ) ⊗ₜ[ℤ] x) ∧
    ∀ z, dial n ((times m).rTensor (ZMod n) z) = (m : ZMod n) * dial n z :=
  Arche.CyclicTor.trace m n hm hn

example (m : ℕ) (hm : 0 < m) :
    Function.Injective (times m) ∧ range (times m) = ker (reduce m) ∧
    Function.Surjective (reduce m) := row m hm

example (m i : ℕ) (hm : 0 < m) :
    (resolution m hm).complex.X 0 = ModuleCat.of ℤ ℤ ∧
    (resolution m hm).complex.X 1 = ModuleCat.of ℤ ℤ ∧
    (resolution m hm).complex.X (i + 2) = 0 ∧
    QuasiIso (augmentation m) :=
  ⟨rfl, rfl, rfl, exactRow m hm⟩

example (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    ∃ e : T m n ≃ₗ[ℤ] ker (pulse m n),
      Function.Injective ((K m n).subtype.comp e.toLinearMap) ∧
      range ((K m n).subtype.comp e.toLinearMap) = ker (pulse m n) :=
  recover m n hm hn

example (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    (∀ x : ℤ, (x : ZMod n) ∈ K m n ↔ (↑(n / m.gcd n) : ℤ) ∣ x) ∧
    ∃ e : ZMod (m.gcd n) ≃ₗ[ℤ] K m n, ∀ k : ℤ,
      (e (k : ZMod (m.gcd n))).val = ↑((↑(n / m.gcd n) : ℤ) * k) :=
  spacing m n hm hn

example :
    (List.range 8).map (fun i => pulse 6 8 (i : ZMod 8)) = [0,6,4,2,0,6,4,2] ∧
    (∀ x : ZMod 8, pulse 6 8 x = 0 ↔ x = 0 ∨ x = 4) ∧
    (6 : ℕ) * 4 = 24 ∧ 24 = (3 : ℕ) * 8 ∧
    pulse 6 8 1 = 6 ∧ (6 : ZMod 8) ≠ 0 ∧
    Function.Injective (times 6) ∧ ker (times 6) = ⊥ ∧
    ¬ Function.Injective ((times 6).rTensor (ZMod 8)) := collision

example : TapTest ∧
    ∃ (e : T 6 8 ≃ₗ[ℤ] K 6 8) (labels : ZMod 2 ≃ₗ[ℤ] K 6 8),
      (labels 1).val = (4 : ZMod 8) ∧
      range ((K 6 8).subtype.comp e.toLinearMap) = K 6 8 := echo

example : (∀ m n, 0 < m → 0 < n → numbering m n ∧
    Nonempty (T m n ≃ₗ[ℤ] ZMod (m.gcd n))) ∧
    Nat.gcd 6 5 = 1 ∧ step 6 5 = 5 ∧
    (∀ x : ZMod 5, pulse 6 5 x = 0 ↔ x = 0) ∧ Nonempty (T 6 5 ≃ₗ[ℤ] ZMod 1) ∧
    Nat.gcd 6 9 = 3 ∧ step 6 9 = 3 ∧
    (∀ x : ZMod 9, pulse 6 9 x = 0 ↔ x = 0 ∨ x = 3 ∨ x = 6) ∧
    Nonempty (T 6 9 ≃ₗ[ℤ] ZMod 3) := Arche.CyclicTor.swap

-- Name the constructions too. A calculation of an abstract group alone
-- would miss the direction of resolution or the actual inclusion.
open Lean in
run_cmd do
  for (decl, steps) in [
      (``calibrate, [``TensorProduct.smul_tmul]),
      (``Arche.CyclicTor.trace, [``calibrate, ``LinearMap.rTensor_tmul]),
      (``row, [``mul_left_cancel₀, ``ZMod.intCast_surjective, ``ZMod.intCast_zmod_eq_zero_iff_dvd]),
      (``exactRow, [``row, ``ShortComplex.moduleCat_exact_iff_range_eq_ker]),
      (``resolution, [``freePart, ``augmentation, ``exactRow]),
      (``cycles, [``Arche.CyclicTor.trace]),
      (``boundaries, [``Functor.map_zero]),
      (``toCycles, [``resolution, ``ProjectiveResolution.isoLeftDerivedObj,
        ``boundaries, ``HomologicalComplex.isoHomologyπ, ``ShortComplex.moduleCatCyclesIso]),
      (``recover, [``toCycles, ``cycles, ``LinearEquiv.ofSubmodules, ``Submodule.range_subtype]),
      (``divisible, [``ZMod.intCast_zmod_eq_zero_iff_dvd, ``Nat.coprime_div_gcd_div_gcd,
        ``IsCoprime.dvd_of_dvd_mul_left, ``mul_dvd_mul_iff_left]),
      (``spacing, [``divisible, ``ZMod.lift, ``ZMod.lift_coe, ``ZMod.lift_injective,
        ``ZMod.intCast_surjective, ``mul_dvd_mul_iff_left]),
      (``cyclic, [``spacing, ``recover]),
      (``collision, [``Arche.CyclicTor.trace, ``mul_left_cancel₀]),
      (``echo, [``collision, ``recover, ``LinearEquiv.ofBijective]),
      (``testReading, [``divisible, ``ZMod.natCast_zmod_val]),
      (``Arche.CyclicTor.swap, [``spacing, ``cyclic, ``testReading])] do
    let value ← match ← getConstInfo decl with
      | .thmInfo info => pure info.value
      | .defnInfo info => pure info.value
      | _ => throwError "expected theorem or construction for {decl}"
    for step in steps do
      unless value.getUsedConstants.contains step do logError m!"{decl} must use {step}"
    for ax in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"
