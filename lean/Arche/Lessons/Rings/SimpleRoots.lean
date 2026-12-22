import Arche.Lessons.RootChoices
import Arche.Lessons.Rings.InseparableShape
noncomputable section
namespace Arche.Multiple
open Polynomial
variable {F E : Type*} [Field F] [Field E] [Algebra F E] {f : F[X]}

theorem orderQuotient [CharZero F] [DecidableEq F] (hf : f ≠ 0) (a : F) :
    let q := f / EuclideanDomain.gcd f f.derivative
    q ≠ 0 ∧ q.rootMultiplicity a = if f.eval a = 0 then 1 else 0 := by
  let d := EuclideanDomain.gcd f f.derivative
  have hd : d ∣ f := EuclideanDomain.gcd_dvd_left _ _
  have dn := ne_zero_of_dvd_ne_zero hf hd
  have e := EuclideanDomain.mul_div_cancel' dn hd
  have nz : d * (f / d) ≠ 0 := by rwa [e]
  have sum := rootMultiplicity_mul (x := a) nz
  rw [e] at sum
  refine ⟨right_ne_zero_of_mul nz,?_⟩
  change (f/d).rootMultiplicity a = _
  split
  next ha =>
    have root : f.IsRoot a := ha
    have pos := (rootMultiplicity_pos hf).mpr root
    have dnz : f.derivative ≠ 0 := derivative_ne_zero.mpr
      (show 0 < f.natDegree from lt_of_lt_of_le (by simp : 0 < (X-C a).natDegree)
        (natDegree_le_of_dvd (dvd_iff_isRoot.mpr root) hf)).ne'
    have r := derivative_rootMultiplicity_of_root root
    have lo : f.derivative.rootMultiplicity a ≤ d.rootMultiplicity a := by
      apply (le_rootMultiplicity_iff dn).mpr
      apply EuclideanDomain.dvd_gcd
      · exact dvd_trans (pow_dvd_pow _ (show f.derivative.rootMultiplicity a ≤ f.rootMultiplicity a by omega))
          (pow_rootMultiplicity_dvd _ _)
      exact pow_rootMultiplicity_dvd _ _
    have up := (le_rootMultiplicity_iff (a := a) dnz).mpr
      (dvd_trans (pow_rootMultiplicity_dvd d a) (EuclideanDomain.gcd_dvd_right _ _))
    omega
  next ha =>
    have z := mt (rootMultiplicity_pos (x:=a) hf).mp ha
    omega

theorem dedup [CharZero F] [DecidableEq F] [DecidableEq E] (hf : f ≠ 0) (a : E) :
    let q := f / EuclideanDomain.gcd f f.derivative
    q.map (algebraMap F E) ≠ 0 ∧
      (q.map (algebraMap F E)).rootMultiplicity a = if aeval a f = 0 then 1 else 0 := by
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  simp only [Polynomial.map_div,← gcd_map,←derivative_map,←eval_map_algebraMap]
  exact orderQuotient (map_ne_zero hf) a

theorem squareFailure :
    let f : (ZMod 2)[X] := X^2
    f.rootMultiplicity 0 = 2 ∧ f.derivative = 0 ∧ f / EuclideanDomain.gcd f f.derivative = 1 := by
  let f : (ZMod 2)[X] := X^2
  have hz : f.derivative = 0 := by unfold f; rw [derivative_X_pow,CharP.cast_eq_zero,C_0,zero_mul]
  have hn : f ≠ 0 := by simp [f]
  refine ⟨by simpa using rootMultiplicity_X_sub_C_pow (0 : ZMod 2) 2,hz,?_⟩
  change f / EuclideanDomain.gcd f f.derivative = 1
  rw [hz,EuclideanDomain.gcd_zero_right,EuclideanDomain.div_self hn]

open Arche.RootChoices
theorem double :
    Irreducible squareTest ∧ ∃ b : Ω, b^2 = algebraMap Base Ω RatFunc.X ∧
      (squareTest.map (algebraMap Base Ω)).rootMultiplicity b = 2 := by
  obtain ⟨b,hb,_⟩ := repeated
  exact ⟨irreducible_X_pow_sub_C_of_prime (by decide) noSquare,b,hb,
    by rw [doubleFactor hb, rootMultiplicity_X_sub_C_pow]⟩

theorem obstruction :
    ∃ b : Ω, b^2 = algebraMap Base Ω RatFunc.X ∧ ∀ q : Base[X], q ≠ 0 → aeval b q = 0 →
      2 ≤ (q.map (algebraMap Base Ω)).rootMultiplicity b := by
  obtain ⟨b,hb,_⟩ := repeated
  refine ⟨b,hb,?_⟩
  intro q hq h
  have hd := Polynomial.map_dvd (algebraMap Base Ω) (minpoly.dvd Base b h)
  rw [(squareMinimum hb).2.1,doubleFactor hb] at hd
  exact (le_rootMultiplicity_iff (map_ne_zero hq)).mpr hd

theorem cubic :
    let f : ℚ[X] := X^3-X^2
    f.derivative = 3*X^2 - 2*X ∧ (X ∣ f ∧ X ∣ f.derivative ∧ ∀ z, z ∣ f → z ∣ f.derivative → z ∣ X) ∧
    f / X = X * (X-1) := by
  let f : ℚ[X] := X^3-X^2
  have e : f.derivative = 3*X^2 - 2*X := by norm_num [f,derivative_X_pow, map_ofNat]
  have b : X * (X * (X-1)) = f := by unfold f;ring
  refine ⟨e,?_,?_⟩
  · change X ∣ f ∧ X ∣ f.derivative ∧ ∀ z, z ∣ f → z ∣ f.derivative → z ∣ X
    rw [e]
    refine ⟨⟨_,b.symm⟩,⟨3*X-2,by ring⟩,?_⟩
    intro z h k
    have u := dvd_add (dvd_mul_of_dvd_right h (-9))
      (dvd_mul_of_dvd_right k (3*X-1))
    have v : z ∣ (2:ℚ[X])*X := by convert u using 1; unfold f; ring
    have h2 : IsUnit (2 : ℚ[X]) := by simpa only [map_ofNat] using (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by decide : (2:ℚ) ≠ 0)))
    exact (h2.dvd_mul_left).mp v
  · change f / X = _
    apply mul_left_cancel₀ (X_ne_zero (R:=ℚ))
    rw [EuclideanDomain.mul_div_cancel' X_ne_zero (show X ∣ f from ⟨_,b.symm⟩),b]

theorem squareDepth :
    let g : Base[X] := X-C RatFunc.X
    expand Base (2^1) g = squareTest ∧ g.Separable ∧
    (∀ n : ℕ, ∀ h : Base[X], expand Base (2^n) h = squareTest → n ≤ 1) ∧
    ∀ a : Ω, aeval a squareTest = 0 →
      (squareTest.map (algebraMap Base Ω)).rootMultiplicity a = 2 := by
  let g : Base[X] := X-C RatFunc.X
  have e : expand Base (2^1) g = squareTest := by simp [g,squareTest]
  obtain ⟨hg,hs⟩ := maximal 2 double.1 e
  have sep := (irreducibleTest hg).mpr (by simp [g])
  refine ⟨e,sep,hs.mp sep,?_⟩
  intro a ha
  simpa only [pow_one] using exactOrder 2 double.1 e (hs.mp sep) a ha
end Arche.Multiple
