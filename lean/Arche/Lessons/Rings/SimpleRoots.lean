import Arche.Lessons.RootChoices
import Arche.Lessons.Rings.InseparableShape
noncomputable section
namespace Arche.Multiple
open Polynomial
variable {F E : Type*} [Field F] [Field E] [Algebra F E] {f : F[X]}

def Greatest (d f : F[X]) : Prop :=
  d ∣ f ∧ d ∣ f.derivative ∧ ∀ z, z ∣ f → z ∣ f.derivative → z ∣ d

theorem orderQuotient [CharZero F] [DecidableEq F] (hf : f ≠ 0) {d : F[X]} (hg : Greatest d f) (a : F) :
    let q := f / d
    q ≠ 0 ∧ q.rootMultiplicity a = if f.eval a = 0 then 1 else 0 := by
  have hd := hg.1
  have dn := ne_zero_of_dvd_ne_zero hf hd
  have e := EuclideanDomain.mul_div_cancel' dn hd
  have nz : d * (f / d) ≠ 0 := by rwa [e]
  have sum := rootMultiplicity_mul (x := a) nz
  rw [e] at sum
  refine ⟨right_ne_zero_of_mul nz,?_⟩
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
      apply hg.2.2
      · exact dvd_trans (pow_dvd_pow _ (show f.derivative.rootMultiplicity a ≤ f.rootMultiplicity a by omega))
          (pow_rootMultiplicity_dvd _ _)
      exact pow_rootMultiplicity_dvd _ _
    have up := (le_rootMultiplicity_iff (a := a) dnz).mpr
      (dvd_trans (pow_rootMultiplicity_dvd d a) hg.2.1)
    omega
  next ha =>
    have z := mt (rootMultiplicity_pos (x:=a) hf).mp ha
    omega

theorem dedup [CharZero F] [DecidableEq E] (hf : f ≠ 0) {d : F[X]} (hg : Greatest d f) (a : E) :
    let q := f / d
    q.map (algebraMap F E) ≠ 0 ∧
      (q.map (algebraMap F E)).rootMultiplicity a = if aeval a f = 0 then 1 else 0 := by
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  classical
  let i := algebraMap F E
  have g : Greatest (d.map i) (f.map i) := by
    refine ⟨Polynomial.map_dvd i hg.1,by rw [derivative_map]; exact Polynomial.map_dvd i hg.2.1,?_⟩
    intro z h k
    rw [derivative_map] at k
    have e := EuclideanDomain.dvd_gcd h k
    rw [gcd_map] at e
    exact e.trans (Polynomial.map_dvd i (hg.2.2 _ (EuclideanDomain.gcd_dvd_left _ _)
      (EuclideanDomain.gcd_dvd_right _ _)))
  simp only [Polynomial.map_div,←eval_map_algebraMap]
  exact orderQuotient (map_ne_zero hf) g a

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
  have irr : Irreducible squareTest := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · simp [squareTest]
    intro x h
    exact noSquare x (sub_eq_zero.mp (by simpa [IsRoot,squareTest] using h))
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap Base Ω RatFunc.X)
    (show 0 < 2 by decide)
  exact ⟨irr,b,hb,
    by rw [doubleFactor hb, rootMultiplicity_X_sub_C_pow]⟩

theorem obstruction :
    ∃ b : Ω, b^2 = algebraMap Base Ω RatFunc.X ∧ ∀ q : Base[X], q ≠ 0 → aeval b q = 0 →
      2 ≤ (q.map (algebraMap Base Ω)).rootMultiplicity b := by
  obtain ⟨irr,b,hb,_⟩ := double
  refine ⟨b,hb,?_⟩
  intro q hq h
  have hd := Polynomial.map_dvd (algebraMap Base Ω) (minpoly.dvd Base b h)
  have mon : squareTest.Monic := monic_X_pow_sub_C _ (by decide)
  have van : aeval b squareTest = 0 := by simp [squareTest,hb]
  rw [← minpoly.eq_of_irreducible_of_monic irr van mon,doubleFactor hb] at hd
  exact (le_rootMultiplicity_iff (map_ne_zero hq)).mpr hd

def CubicClaim : Prop :=
    let f : ℚ[X] := X^3-X^2
    f.derivative = 3*X^2 - 2*X ∧ (X ∣ f ∧ X ∣ f.derivative ∧ ∀ z, z ∣ f → z ∣ f.derivative → z ∣ X) ∧
    f / X = X * (X-1) ∧ 9*f = (3*X-1)*f.derivative-2*X ∧
    f.rootMultiplicity 0 = 2 ∧ f.rootMultiplicity 1 = 1

theorem cubic : CubicClaim := by
  let f : ℚ[X] := X^3-X^2
  have e : f.derivative = 3*X^2 - 2*X := by norm_num [f,derivative_X_pow, map_ofNat]
  have b : X * (X * (X-1)) = f := by unfold f;ring
  refine ⟨e,?_,?_,?_,?_,?_⟩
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

  · change 9*f = (3*X-1)*f.derivative-2*X
    rw [e]; unfold f;ring
  · have nz : X^2 * (X-1) ≠ (0 : ℚ[X]) := mul_ne_zero (by simp) (by
      intro h; have := congrArg (eval 0) h; simp at this)
    have h := mt (rootMultiplicity_pos (x:=0) (right_ne_zero_of_mul nz)).mp
      (show ¬ IsRoot (X-1 : ℚ[X]) 0 by simp [IsRoot])
    change f.rootMultiplicity 0 = 2
    rw [show f = X^2*(X-1) by unfold f;ring,rootMultiplicity_mul nz,
      Nat.eq_zero_of_not_pos h,add_zero]
    simpa using rootMultiplicity_X_sub_C_pow (0 : ℚ) 2
  · change f.rootMultiplicity 1 = 1
    apply (simple (show f ≠ 0 by
      intro h; have := congrArg (eval 2) h; norm_num [f] at this)
      (show IsRoot f 1 by simp [f,IsRoot])).mpr
    rw [e];norm_num

theorem squareDepth :
    let g : Base[X] := X-C RatFunc.X
    expand Base (2^1) g = squareTest ∧ AllSimple g ∧
    (∀ n : ℕ, ∀ h : Base[X], expand Base (2^n) h = squareTest → n ≤ 1) ∧
    ∀ a : Ω, aeval a squareTest = 0 →
      (squareTest.map (algebraMap Base Ω)).rootMultiplicity a = 2 := by
  let g : Base[X] := X-C RatFunc.X
  have e : expand Base (2^1) g = squareTest := by simp [g,squareTest]
  obtain ⟨hg,hs⟩ := maximal 2 double.1 e
  have sep := (irreducibleTest hg).mpr (by simp [g])
  refine ⟨e,(allSimple hg.ne_zero).mp sep,hs.mp sep,?_⟩
  intro a ha
  simpa only [pow_one] using exactOrder 2 double.1 e (hs.mp sep) a ha

def FormulaFailures : Prop :=
  (let f : (ZMod 2)[X] := X^2
   f.rootMultiplicity 0 = 2 ∧ f.derivative = 0 ∧ f / EuclideanDomain.gcd f f.derivative = 1 ∧
   f.eval 0 = 0 ∧ (f / EuclideanDomain.gcd f f.derivative).eval 0 ≠ 0) ∧
  (let f : (ZMod 3)[X] := X^4+X^3
   f.derivative = X^3 ∧ f.derivative ≠ 0 ∧ Greatest (X^3) f ∧ f / X^3 = X+1 ∧
   f.eval 0 = 0 ∧ (f / X^3).eval 0 ≠ 0 ∧ f.rootMultiplicity 0 = 3)

theorem failures : FormulaFailures := by
  constructor
  · obtain ⟨h,z,e⟩ := squareFailure
    exact ⟨h,z,e,by simp,by rw [e];simp⟩
  let f : (ZMod 3)[X] := X^4+X^3
  have hz : (3 : (ZMod 3)[X]) = 0 := by
    exact_mod_cast (CharP.cast_eq_zero (Polynomial (ZMod 3)) 3)
  have h4 : (4 : (ZMod 3)[X]) = 1 := by linear_combination hz
  have e : f.derivative = X^3 := by
    unfold f
    rw [map_add, derivative_X_pow,derivative_X_pow]
    norm_num [map_ofNat]
    rw [h4,hz,one_mul,zero_mul,add_zero]
  have b : X^3 * (X+1) = f := by unfold f;ring
  have hn : (X^3 : (ZMod 3)[X]) ≠ 0 := by simp
  have hd : X^3 ∣ f := ⟨_,b.symm⟩
  have g : Greatest (X^3) f := ⟨hd,by rw [e],fun _ _ h => e ▸ h⟩
  have q : f / X^3 = X+1 := by
    apply mul_left_cancel₀ hn
    rw [EuclideanDomain.mul_div_cancel' hn hd,b]
  refine ⟨e, e.symm ▸ hn,g,q,by simp,?_,?_⟩
  · change (f / X^3).eval 0 ≠ 0
    rw [q]; simp
  · have nz : X^3 * (X+1) ≠ (0 : (ZMod 3)[X]) := by
      exact mul_ne_zero hn (by intro h; have := congrArg (eval 0) h; simp at this)
    have h := mt (rootMultiplicity_pos (x:=0) (right_ne_zero_of_mul nz)).mp
      (show ¬ IsRoot (X+1 : (ZMod 3)[X]) 0 by simp [IsRoot])
    change f.rootMultiplicity 0 = 3
    rw [←b,rootMultiplicity_mul nz, Nat.eq_zero_of_not_pos h,add_zero]
    simpa using rootMultiplicity_X_sub_C_pow (0 : ZMod 3) 3

def Impossible : Prop :=
  ¬ ∃ q : Base[X], q ≠ 0 ∧ ∀ a : Ω, (aeval a q = 0 ↔ aeval a squareTest = 0) ∧
    (aeval a q = 0 → (q.map (algebraMap Base Ω)).rootMultiplicity a = 1)

theorem impossible : Impossible := by
  rintro ⟨q,hq,h⟩
  obtain ⟨b,hb,hd⟩ := obstruction
  have van := (h b).1.mpr (by simp [squareTest,hb])
  have lower := hd q hq van
  rw [(h b).2 van] at lower
  omega

theorem solution [CharZero F] [DecidableEq E] (hf : f ≠ 0) {d : F[X]} (hg : Greatest d f)
    (a : E) :
    ((f/d).map (algebraMap F E) ≠ 0 ∧
      ((f/d).map (algebraMap F E)).rootMultiplicity a = if aeval a f = 0 then 1 else 0) ∧
    CubicClaim ∧ FormulaFailures ∧ Impossible :=
  ⟨dedup hf hg a,cubic,failures,impossible⟩

end Arche.Multiple
