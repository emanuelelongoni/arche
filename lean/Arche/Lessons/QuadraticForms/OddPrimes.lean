import Mathlib
import Arche.Lessons.QuadraticForms.Shared
import Arche.Lessons.Padic.Squares
import Arche.Lessons.Modular.PowerSums

/-! nt.quadratic.formulas.proof, step 2: the Hilbert symbol for an odd prime. -/

namespace Arche.Lessons.QuadraticForms.OddPrimes
open Shared PadicInt Padic.Squares Padic.Hensel MvPolynomial

/-- Signs have only the parity of their exponent. -/
lemma evenPow (e : ℤˣ) (k : ℤ) : e^(2*k) = 1 := by
  rw [zpow_mul,show e^(2:ℤ) = 1 from Int.units_sq e,one_zpow]

lemma oddPow (e : ℤˣ) (k : ℤ) : e^(2*k+1) = e := by rw [zpow_add,evenPow,one_mul,zpow_one]

variable {p : ℕ} [hp : Fact p.Prime]

lemma pNe : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero

lemma unitNe {u : ℤ_[p]} (hu : IsUnit u) : (u : ℚ_[p]) ≠ 0 := by simpa using hu.ne_zero

/-- We may take the exponent `0` for an even exponent. -/
lemma shiftEven (k : ℤ) (u b : ℚ_[p]) : hilb ((p : ℚ_[p])^(2*k)*u) b = hilb u b := by
  rw [show (p : ℚ_[p])^(2*k)*u = u*((p : ℚ_[p])^k)^2 by rw [two_mul,zpow_add₀ pNe]; ring]
  exact sqLeft _ _ (zpow_ne_zero _ pNe)

/-- We may take the exponent `1` for an odd exponent. -/
lemma shiftOdd (k : ℤ) (u b : ℚ_[p]) : hilb ((p : ℚ_[p])^(2*k+1)*u) b = hilb (p*u) b := by
  rw [zpow_add₀ pNe,mul_assoc,zpow_one]
  exact shiftEven k _ b

open Classical in
/-- `(u/p)` is `1` if `u` is a square modulo `p`, and `-1` otherwise. -/
noncomputable def leg (u : ℤ_[p]) : ℤˣ := if IsSquare (toZMod u) then 1 else -1

lemma leg_one {u : ℤ_[p]} : leg u = 1 ↔ IsSquare (toZMod u) := by
  unfold leg; split <;> simp_all

lemma leg_char {u : ℤ_[p]} (hu : IsUnit u) : ((leg u : ℤˣ) : ℤ) = quadraticChar (ZMod p) (toZMod u) := by
  have ne := (unitRed u).mp hu
  by_cases h : IsSquare (toZMod u)
  · rw [leg_one.mpr h,(quadraticChar_one_iff_isSquare ne).mpr h]; rfl
  · rw [show leg u = -1 by unfold leg; rw [ite_eq_right h],quadraticChar_neg_one_iff_not_isSquare.mpr h]; rfl

lemma leg_mul {u w : ℤ_[p]} (hu : IsUnit u) (hw : IsUnit w) : leg (u*w) = leg u * leg w := by
  apply Units.ext
  rw [Units.val_mul,leg_char hu,leg_char hw,leg_char (hu.mul hw),map_mul,map_mul]

lemma leg_neg_one (h : p ≠ 2) : leg (-1 : ℤ_[p]) = (-1)^((p-1)/2) := by
  apply Units.ext
  have o : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left h
  have e := legendreSym.at_neg_one (p := p) h
  rw [legendreSym,ZMod.χ₄_eq_neg_one_pow o] at e
  rw [leg_char isUnit_one.neg,map_neg,map_one,show (p-1)/2 = p/2 by omega]
  simpa using e

/-- A unit is a square in `ℚ_p` exactly if it is one modulo `p`. -/
lemma leg_square (h : p ≠ 2) {u : ℤ_[p]} (hu : IsUnit u) : IsSquare (u : ℚ_[p]) ↔ leg u = 1 := by
  rw [integralSquare u hu,odd h u hu,leg_one]

/-- `ux² + wy² = z²` has a solution modulo `p` that is not zero, by Chevalley and Warning. -/
lemma modular (u w : ZMod p) : ∃ x y z : ZMod p, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ z^2 = u*x^2 + w*y^2 := by
  let f : MvPolynomial (Fin 3) (ZMod p) := C u * X 0^2 + C w * X 1^2 - X 2^2
  have t (c : ZMod p) (i : Fin 3) : (C c * X i^2 : MvPolynomial (Fin 3) (ZMod p)).totalDegree ≤ 2 := by
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C,zero_add]
    exact (totalDegree_pow _ _).trans (by rw [totalDegree_X])
  have deg : f.totalDegree ≤ 2 := by
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans (max_le (t _ _) (t _ _))) ?_)
    simp
  obtain ⟨x,ne,hx⟩ := Modular.PowerSums.chevalley (fun _ : Unit => f)
    (by simpa using Nat.lt_succ_of_le deg) (by simp [f])
  refine ⟨x 0,x 1,x 2,?_,?_⟩
  · by_contra! z
    apply ne; ext i; fin_cases i
    · simp [z.1]
    · simp [z.2.1]
    · simp [z.2.2]
  · have := hx ()
    simp only [f,map_sub,map_add,map_mul,map_pow,eval_C,eval_X] at this
    linear_combination -this

lemma lift (x : ZMod p) : ∃ a : ℤ_[p], toZMod a = x := ⟨x.val,by simp⟩

/-- Keep `y` and `z`, and solve for `x`. -/
lemma solveFirst (h : p ≠ 2) {u w : ℤ_[p]} (hu : IsUnit u) {x y z : ZMod p} (hx : x ≠ 0)
    (e : z^2 = toZMod u*x^2 + toZMod w*y^2) : Solvable (u : ℚ_[p]) w := by
  obtain ⟨b,rfl⟩ := lift y
  obtain ⟨c,rfl⟩ := lift z
  let s := u*(c^2-w*b^2)
  have rs : toZMod s = (toZMod u*x)^2 := by
    simp only [s,map_mul,map_sub,map_pow]; rw [e]; ring
  have us : IsUnit s := (unitRed s).mpr (by
    rw [rs]; exact pow_ne_zero _ (mul_ne_zero ((unitRed u).mp hu) hx))
  obtain ⟨r,hr⟩ := (odd h s us).mpr (by rw [rs,sq]; exact ⟨_,rfl⟩)
  have nr : (r : ℚ_[p]) ≠ 0 := unitNe (isUnit_of_mul_isUnit_left (hr ▸ us))
  have q : (u : ℚ_[p])*((c : ℚ_[p])^2-w*(b : ℚ_[p])^2) = r*r := by exact_mod_cast congrArg ((↑) : ℤ_[p] → ℚ_[p]) hr
  have nu := unitNe hu
  exact ⟨r/u,b,c,by simp [nr,nu],by field_simp; linear_combination q⟩

/-- Exponents `0` and `0`: the symbol of two units is one. -/
lemma units (h : p ≠ 2) {u w : ℤ_[p]} (hu : IsUnit u) (hw : IsUnit w) : hilb (u : ℚ_[p]) w = 1 := by
  obtain ⟨x,y,z,ne,e⟩ := modular (toZMod u) (toZMod w)
  by_cases hx : x ≠ 0
  · exact hilb_one.mpr (solveFirst h hu hx e)
  by_cases hy : y ≠ 0
  · rw [swap]; exact hilb_one.mpr (solveFirst h hw hy (e.trans (add_comm _ _)))
  have hz : z ≠ 0 := by tauto
  obtain ⟨a,rfl⟩ := lift x
  obtain ⟨b,rfl⟩ := lift y
  let s := u*a^2+w*b^2
  have rs : toZMod s = z^2 := by simp only [s,map_mul,map_add,map_pow]; exact e.symm
  have us : IsUnit s := (unitRed s).mpr (by rw [rs]; exact pow_ne_zero _ hz)
  obtain ⟨r,hr⟩ := (odd h s us).mpr (by rw [rs,sq]; exact ⟨_,rfl⟩)
  have nr : (r : ℚ_[p]) ≠ 0 := unitNe (isUnit_of_mul_isUnit_left (hr ▸ us))
  have q : (u : ℚ_[p])*(a : ℚ_[p])^2+w*(b : ℚ_[p])^2 = r*r := by exact_mod_cast congrArg ((↑) : ℤ_[p] → ℚ_[p]) hr
  exact hilb_one.mpr ⟨a,b,r,by simp [nr],by rw [q,sq]⟩

lemma notUnit {x : ℤ_[p]} : ¬ IsUnit x ↔ (p : ℤ_[p]) ∣ x := by rw [unitRed,not_not,red]

/-- If `z² = px² + wy²` has a solution, there is one in which `y` is a unit. -/
lemma unitCoordinate {w : ℤ_[p]} (s : Solvable (p : ℚ_[p]) w) :
    ∃ x y z : ℤ_[p], IsUnit y ∧ z^2 = p*x^2+w*y^2 := by
  obtain ⟨x,y,z,un,e⟩ := primitive s
  have e' : z^2 = p*x^2+w*y^2 := by
    apply PadicInt.coe_inj.mp; push_cast; exact e
  refine ⟨x,y,z,?_,e'⟩
  by_contra n
  obtain ⟨b,rfl⟩ := notUnit.mp n
  have pr : Prime (p : ℤ_[p]) := PadicInt.prime_p
  obtain ⟨c,rfl⟩ : (p : ℤ_[p]) ∣ z := pr.dvd_of_dvd_pow (n := 2) ⟨x^2+w*p*b^2,by rw [e']; ring⟩
  have dx : (p : ℤ_[p]) ∣ x := by
    apply pr.dvd_of_dvd_pow (n := 2)
    refine ⟨c^2-w*b^2,mul_left_cancel₀ pr.ne_zero ?_⟩
    linear_combination -e'
  exact un.elim (notUnit.mpr dx) (·.elim n (notUnit.mpr (dvd_mul_right _ _)))

/-- `(p,w) = (w/p)`. -/
lemma primeUnit (h : p ≠ 2) {w : ℤ_[p]} (hw : IsUnit w) : hilb (p : ℚ_[p]) w = leg w := by
  by_cases l : leg w = 1
  · rw [l,ofSquare _ ((leg_square h hw).mpr l)]
  rw [Int.units_ne_iff_eq_neg.mp l,hilb_neg]
  intro s
  obtain ⟨x,y,z,hy,e⟩ := unitCoordinate s
  apply l
  have ry := (unitRed y).mp hy
  have r := congrArg toZMod e
  simp only [map_add,map_mul,map_pow,map_natCast,CharP.cast_eq_zero,zero_mul,zero_add] at r
  exact leg_one.mpr ⟨toZMod z/toZMod y,by field_simp; linear_combination -r⟩

/-- Exponents `1` and `0`. -/
lemma oneZero (h : p ≠ 2) {u w : ℤ_[p]} (hu : IsUnit u) (hw : IsUnit w) :
    hilb ((p : ℚ_[p])*u) w = leg w := by
  rw [mulLeft _ (unitNe hu) (units h hu hw),primeUnit h hw]

/-- Exponents `1` and `1`: `(pu,pw) = (pu,-p²uw) = (pu,-uw)`. -/
lemma oneOne (h : p ≠ 2) {u w : ℤ_[p]} (hu : IsUnit u) (hw : IsUnit w) :
    hilb ((p : ℚ_[p])*u) (p*w) = (-1)^((p-1)/2) * leg u * leg w := by
  rw [twist (mul_ne_zero pNe (unitNe hu)),
    show -((p : ℚ_[p])*u*(p*w)) = ((-1*u*w : ℤ_[p]) : ℚ_[p])*(p : ℚ_[p])^2 by push_cast; ring,
    sqRight _ _ pNe,oneZero h hu ((isUnit_one.neg.mul hu).mul hw),
    leg_mul (isUnit_one.neg.mul hu) hw,leg_mul isUnit_one.neg hu,leg_neg_one h]

/-- nt.quadratic.formulas.proof, step 2, which is part (a) of the statement. -/
theorem formula (h : p ≠ 2) (α β : ℤ) {u w : ℤ_[p]} (hu : IsUnit u) (hw : IsUnit w) :
    hilb ((p : ℚ_[p])^α*u) ((p : ℚ_[p])^β*w) =
      (-1)^(α*β*((p-1)/2 : ℕ)) * leg u^β * leg w^α := by
  obtain ⟨k,rfl | rfl⟩ := Int.even_or_odd' α <;> obtain ⟨m,rfl | rfl⟩ := Int.even_or_odd' β
  · rw [shiftEven,swap,shiftEven,units h hw hu,evenPow,evenPow,mul_assoc 2,mul_assoc 2,evenPow]; rfl
  · rw [shiftEven,swap,shiftOdd,oneZero h hw hu,evenPow,oddPow,mul_assoc 2,mul_assoc 2,evenPow]; simp
  · rw [shiftOdd,swap,shiftEven,swap,oneZero h hu hw,evenPow,oddPow,mul_left_comm,mul_assoc 2,evenPow]; simp
  · rw [shiftOdd,swap,shiftOdd,swap,oneOne h hu hw,oddPow,oddPow]
    congr 2
    rw [show (2*k+1)*(2*m+1)*(((p-1)/2 : ℕ) : ℤ) = 2*((2*k*m+k+m)*((p-1)/2 : ℕ))+((p-1)/2 : ℕ) by ring,
      zpow_add,evenPow,one_mul,zpow_natCast]

end Arche.Lessons.QuadraticForms.OddPrimes
