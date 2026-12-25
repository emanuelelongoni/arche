import Mathlib
import Arche.Lessons.QuadraticForms.Product

/-! nt.places.quartic-symbol.proof: for a solution of `2y² = x⁴ - 17z⁴` in `ℚ_v` with `y ≠ 0` the symbol
`(y,17)_v` is `-1` exactly for `v = 17`. -/

namespace Arche.Lessons.Places.QuarticSymbol
open PadicInt QuadraticForms QuadraticForms.Shared QuadraticForms.OddPrimes Arche.Lessons.Padic

local instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩

/-- The prime seventeen. -/
abbrev seventeen : Nat.Primes := ⟨17,by norm_num⟩

section Padic
variable {p : ℕ} [hp : Fact p.Prime]

/-- With `(x,y,z)` also `(tx,t²y,tz)` is a solution, with the same symbol. So `x` and `z` may be taken in `ℤ_p`
with a unit among them. -/
lemma normalise {x y z : ℚ_[p]} (h : 2*y^2 = x^4-17*z^4) (hy : y ≠ 0) :
    ∃ (a c : ℤ_[p]) (b : ℚ_[p]), (IsUnit a ∨ IsUnit c) ∧ 2*b^2 = (a : ℚ_[p])^4-17*(c : ℚ_[p])^4 ∧ b ≠ 0 ∧
      hilb y 17 = hilb b 17 := by
  -- `t` is the inverse of the larger one of `x` and `z`
  have key (m : ℚ_[p]) (hm : m ≠ 0) (hx : ‖x‖ ≤ ‖m‖) (hz : ‖z‖ ≤ ‖m‖) (one : x = m ∨ z = m) :
      ∃ (a c : ℤ_[p]) (b : ℚ_[p]), (IsUnit a ∨ IsUnit c) ∧ 2*b^2 = (a : ℚ_[p])^4-17*(c : ℚ_[p])^4 ∧ b ≠ 0 ∧
        hilb y 17 = hilb b 17 := by
    have int {s : ℚ_[p]} (hs : ‖s‖ ≤ ‖m‖) : ‖s*m⁻¹‖ ≤ 1 := by
      rw [norm_mul,norm_inv,← div_eq_mul_inv]; exact div_le_one_of_le₀ hs (norm_nonneg _)
    have unit {s : ℚ_[p]} (hs : ‖s‖ ≤ ‖m‖) (e : s = m) : IsUnit (⟨s*m⁻¹,int hs⟩ : ℤ_[p]) := by
      refine PadicInt.isUnit_iff.mpr ?_
      change ‖s*m⁻¹‖ = 1
      rw [e,mul_inv_cancel₀ hm,norm_one]
    refine ⟨⟨x*m⁻¹,int hx⟩,⟨z*m⁻¹,int hz⟩,y*(m⁻¹)^2,one.imp (unit hx) (unit hz),?_,
      mul_ne_zero hy (pow_ne_zero _ (inv_ne_zero hm)),(sqLeft _ _ (inv_ne_zero hm)).symm⟩
    change 2*(y*(m⁻¹)^2)^2 = (x*m⁻¹)^4-17*(z*m⁻¹)^4
    linear_combination (m⁻¹)^4*h
  have nz : ¬ (x = 0 ∧ z = 0) := by
    rintro ⟨rfl,rfl⟩; exact hy (by simpa using h)
  rcases le_total ‖x‖ ‖z‖ with le | le
  · refine key z (fun e => nz ⟨?_,e⟩) le le_rfl (.inr rfl)
    rw [e,norm_zero] at le; exact norm_le_zero_iff.mp le
  · refine key x (fun e => nz ⟨e,?_⟩) le_rfl le (.inl rfl)
    rw [e,norm_zero] at le; exact norm_le_zero_iff.mp le

lemma intUnit {n : ℕ} (h : Nat.Coprime p n) : IsUnit (n : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff]; exact PadicInt.norm_natCast_eq_one_iff.mpr h

/-- For odd `p` also `y` lies in `ℤ_p`, because `2` is a unit. -/
lemma integral (h2 : p ≠ 2) {a c : ℤ_[p]} {b : ℚ_[p]} (e : 2*b^2 = (a : ℚ_[p])^4-17*(c : ℚ_[p])^4) :
    ∃ y : ℤ_[p], b = y ∧ 2*y^2 = a^4-17*c^4 := by
  have two : ‖(2 : ℚ_[p])‖ = 1 := by
    have := Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes hp.out Nat.prime_two).mpr h2)
    exact_mod_cast this
  have le : ‖b‖^2 ≤ 1 := by
    have : ‖((a^4-17*c^4 : ℤ_[p]) : ℚ_[p])‖ ≤ 1 := (a^4-17*c^4).norm_le_one
    rw [show ((a^4-17*c^4 : ℤ_[p]) : ℚ_[p]) = (a : ℚ_[p])^4-17*(c : ℚ_[p])^4 by push_cast; rfl] at this
    rwa [← e,norm_mul,two,one_mul,norm_pow] at this
  have le' : ‖b‖ ≤ 1 := by
    by_contra n; nlinarith [not_le.mp n]
  exact ⟨⟨b,le'⟩,rfl,by apply PadicInt.coe_inj.mp; push_cast; exact e⟩

/-- Step 2. The sign is `1` for every odd prime `p ≠ 17`. -/
theorem otherPrimes (h2 : p ≠ 2) (h17 : p ≠ 17) {x y z : ℚ_[p]} (h : 2*y^2 = x^4-17*z^4) (hy : y ≠ 0) :
    hilb y 17 = 1 := by
  obtain ⟨a,c,b,un,e,-,sym⟩ := normalise h hy
  obtain ⟨y,rfl,E⟩ := integral h2 e
  have u17 : IsUnit (17 : ℤ_[p]) := by
    exact_mod_cast intUnit (p := p) ((Nat.coprime_primes hp.out (q := 17) (by norm_num)).mpr h17)
  rw [sym,show (17 : ℚ_[p]) = ((17 : ℤ_[p]) : ℚ_[p]) from rfl]
  by_cases uy : IsUnit y
  · exact units h2 uy u17
  -- now `x⁴ ≡ 17z⁴`, so `x` and `z` are units and `17` is a square modulo `p`
  have ry : toZMod y = 0 := by rwa [Squares.unitRed,not_not] at uy
  have m := congrArg toZMod E
  simp only [map_mul,map_sub,map_pow,ry] at m
  have r17 := (Squares.unitRed _).mp u17
  have c0 : toZMod c ≠ 0 := by
    intro c0
    rw [c0] at m
    have a0 : toZMod a = 0 := by simpa using m.symm
    rw [Squares.unitRed,Squares.unitRed] at un
    exact un.elim (· a0) (· c0)
  refine ofSquare _ ((leg_square h2 u17).mpr (leg_one.mpr ⟨toZMod a^2/toZMod c^2,?_⟩))
  field_simp
  linear_combination m

/-- Step 3. The sign is `-1` for `p = 17`. -/
theorem atSeventeen {x y z : ℚ_[17]} (h : 2*y^2 = x^4-17*z^4) (hy : y ≠ 0) : hilb y 17 = -1 := by
  obtain ⟨a,c,b,un,e,-,sym⟩ := normalise h hy
  obtain ⟨y,rfl,E⟩ := integral (by norm_num) e
  have r17 : (17 : ZMod 17) = 0 := by decide
  -- `17` does not divide `x`
  have a0 : toZMod a ≠ 0 := by
    intro a0
    have p17 : Prime (17 : ℤ_[17]) := by exact_mod_cast PadicInt.prime_p (p := 17)
    obtain ⟨a',rfl⟩ : (17 : ℤ_[17]) ∣ a := by exact_mod_cast (Hensel.red a).mp a0
    obtain ⟨y',rfl⟩ : (17 : ℤ_[17]) ∣ y := by
      have d : (17 : ℤ_[17]) ∣ 2*y^2 := ⟨17^3*a'^4-c^4,by linear_combination E⟩
      refine p17.dvd_of_dvd_pow (n := 2) ((p17.dvd_or_dvd d).resolve_left fun d => ?_)
      have := (Hensel.red (p := 17) 2).mpr (by exact_mod_cast d)
      rw [map_ofNat] at this; exact absurd this (by decide)
    have dc : (17 : ℤ_[17]) ∣ c := by
      refine p17.dvd_of_dvd_pow (n := 4) ⟨17^2*a'^4-2*y'^2,mul_left_cancel₀ p17.ne_zero ?_⟩
      linear_combination E
    rw [Squares.unitRed,Squares.unitRed] at un
    exact un.elim (· a0) (· ((Hensel.red c).mpr (by exact_mod_cast dc)))
  have m := congrArg toZMod E
  simp only [map_mul,map_sub,map_pow,map_ofNat] at m
  rw [r17,zero_mul,sub_zero] at m
  have y0 : toZMod y ≠ 0 := by
    intro y0; rw [y0] at m
    exact pow_ne_zero 4 a0 (by simpa using m.symm)
  -- `6y ≡ ±x²`, where `-1` is a square and `6` is not
  have six : 6*toZMod y = toZMod a^2 ∨ 6*toZMod y = -(toZMod a^2) := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    linear_combination m+2*toZMod y^2*r17
  have non : ¬ IsSquare (toZMod y) := by
    rintro ⟨s,hs⟩
    have s0 : s ≠ 0 := by rintro rfl; exact y0 (by simpa using hs)
    have non6 : ∀ t : ZMod 17, t^2 ≠ 6 := by decide
    rcases six with k | k
    · exact non6 (toZMod a/s) (by rw [hs] at k; field_simp; linear_combination -k)
    · have i : (4 : ZMod 17)^2 = -1 := by decide
      exact non6 (4*toZMod a/s) (by rw [hs] at k; field_simp; linear_combination -k+toZMod a^2*i)
  have l : leg y = -1 := Int.units_ne_iff_eq_neg.mp fun l => non (leg_one.mp l)
  rw [sym,swap,show (17 : ℚ_[17]) = ((17 : ℕ) : ℚ_[17]) by norm_num,primeUnit (by norm_num) ((Squares.unitRed y).mpr y0),l]

end Padic

/-- Step 1. The number `17` is a square in `ℝ` and in `ℚ_2`. -/
lemma squareReal : IsSquare (17 : ℝ) := Real.isSquare_iff.mpr (by norm_num)

lemma squareTwo : IsSquare (17 : ℚ_[2]) := by
  have u : IsUnit (17 : ℤ_[2]) := by exact_mod_cast intUnit (p := 2) (n := 17) (by norm_num)
  have := (Squares.integralSquare _ u).mpr ((Squares.two _ u).mpr ⟨2,by norm_num⟩)
  exact_mod_cast this

open Classical in
/-- The sign of every local solution with `y ≠ 0`. -/
theorem sign (v : Place) {x y z : v.Completion} (h : 2*y^2 = x^4-17*z^4) (hy : y ≠ 0) :
    hilb y 17 = if v = .prime seventeen then -1 else 1 := by
  cases v with
  | infinite => rw [ite_eq_right (by simp)]; exact ofSquare (K := ℝ) _ squareReal
  | prime p =>
    by_cases h17 : p = seventeen
    · subst h17
      rw [ite_eq_left rfl]
      exact atSeventeen h hy
    rw [ite_eq_right fun e => h17 (Place.prime.inj e)]
    by_cases h2 : p = Product.two
    · subst h2; exact ofSquare (K := ℚ_[2]) _ squareTwo
    · exact otherPrimes (p := p) (fun e => h2 (Subtype.ext e)) (fun e => h17 (Subtype.ext e)) h hy

/-- The product of the signs is `-1`, whatever solutions one takes. -/
theorem product (x y z : ∀ v : Place, v.Completion) (h : ∀ v, 2*(y v)^2 = (x v)^4-17*(z v)^4) (hy : ∀ v, y v ≠ 0) :
    ∏ᶠ v, hilb (y v) 17 = -1 := by
  classical
  rw [finprod_eq_single (fun v => hilb (y v) 17) (Place.prime seventeen) fun v hv => by
    rw [sign v (h v) (hy v),ite_eq_right hv]]
  rw [sign _ (h _) (hy _),ite_eq_left rfl]

/-- For a rational number `y ≠ 0` the product of the symbols is `1`. -/
theorem rationalProduct {y : ℚ} (hy : y ≠ 0) : ∏ᶠ v : Place, hilb (y : v.Completion) 17 = 1 := by
  have e := (Product.product.1 y 17 hy (by norm_num)).2
  unfold symbol at e
  exact_mod_cast e

/-- `17` is not the fourth power of a rational number. -/
lemma notFourth (r : ℚ) : r^4 ≠ 17 := by
  intro h
  have v := congrArg (padicValRat 17) h
  rw [padicValRat.pow,show (17 : ℚ) = ((17 : ℕ) : ℚ) by norm_num,padicValRat.self (by norm_num)] at v
  omega

/-- Step 4. There is no rational solution. -/
theorem noRational {x y z : ℚ} (h : 2*y^2 = x^4-17*z^4) : (x,y,z) = (0,0,0) := by
  have hy : y = 0 := by
    by_contra hy
    have one := rationalProduct hy
    rw [product (fun v => x) (fun v => y) (fun v => z)
      (fun v => by exact_mod_cast congrArg (Rat.cast : ℚ → v.Completion) h) fun v => Rat.cast_ne_zero.mpr hy] at one
    exact absurd one (by decide)
  subst hy
  have hz : z = 0 := by
    by_contra n
    exact notFourth (x/z) (by field_simp; linear_combination -h)
  subst hz
  have : x = 0 := by simpa using h.symm
  rw [this]

open Classical in
/-- nt.places.quartic-symbol.proof: the signs of the local solutions, their product, the product for a rational
number, and once more that there is no rational solution. -/
theorem quarticSymbol :
    (∀ (v : Place) (x y z : v.Completion), 2*y^2 = x^4-17*z^4 → y ≠ 0 →
      hilb y 17 = if v = .prime seventeen then -1 else 1) ∧
    (∀ x y z : ∀ v : Place, v.Completion, (∀ v, 2*(y v)^2 = (x v)^4-17*(z v)^4) → (∀ v, y v ≠ 0) →
      ∏ᶠ v, hilb (y v) 17 = -1) ∧
    (∀ y : ℚ, y ≠ 0 → ∏ᶠ v : Place, hilb (y : v.Completion) 17 = 1) ∧
    ∀ x y z : ℚ, 2*y^2 = x^4-17*z^4 → (x,y,z) = (0,0,0) :=
  ⟨fun v _ _ _ h hy => sign v h hy,product,fun _ => rationalProduct,fun _ _ _ => noRational⟩

end Arche.Lessons.Places.QuarticSymbol
