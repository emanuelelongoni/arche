import Mathlib
import Arche.Lessons.Places.Shared
import Arche.Lessons.QuadraticForms.Shared

/-! nt.places.quartic.proof: `2y² = x⁴ - 17z⁴` has a solution at every place and no rational one. -/

namespace Arche.Lessons.Places.Quartic
open PadicInt Polynomial Places.Shared QuadraticForms.Shared Arche.Lessons.Padic

/-- The equation of Lind and Reichardt. -/
def Eq {K : Type*} [Field K] (x y z : K) : Prop := 2*y^2 = x^4-17*z^4

/-- It has a solution that is not zero. -/
def Sol (K : Type*) [Field K] : Prop := ∃ x y z : K, (x,y,z) ≠ (0,0,0) ∧ Eq x y z

local instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩

/-! ### Step 1 -/

/-- A product of primes that are squares modulo `17` is a square modulo `17`. -/
lemma squareProduct (n : ℕ) (h0 : n ≠ 0) (h : ∀ q : ℕ, q.Prime → q ∣ n → IsSquare (q : ZMod 17)) :
    IsSquare (n : ZMod 17) := by
  induction n using induction_on_primes with
  | zero => exact absurd rfl h0
  | one => exact ⟨1,by simp⟩
  | prime_mul q n hq ih =>
    rw [Nat.cast_mul]
    exact (h q hq (dvd_mul_right _ _)).mul (ih (by rintro rfl; simp at h0) fun r hr d => h r hr (d.mul_left q))

/-- Integers `x`, `z` without a common prime factor. -/
theorem noInteger {x y z : ℤ} (cop : IsCoprime x z) (h : 2*y^2 = x^4-17*z^4) : False := by
  have p17 : Prime (17 : ℤ) := by norm_num
  -- `17` does not divide `y`
  have ny : ¬ (17 : ℤ) ∣ y := by
    rintro ⟨y',rfl⟩
    obtain ⟨x',rfl⟩ : (17 : ℤ) ∣ x := p17.dvd_of_dvd_pow (n := 4) ⟨2*17*y'^2+z^4,by linear_combination -h⟩
    have dz : (17 : ℤ) ∣ z := by
      refine p17.dvd_of_dvd_pow (n := 4) ⟨17^2*x'^4-2*y'^2,mul_left_cancel₀ p17.ne_zero ?_⟩
      linear_combination h
    exact p17.not_isUnit (cop.isUnit_of_dvd' (dvd_mul_right _ _) dz)
  have y0 : y ≠ 0 := by rintro rfl; exact ny (dvd_zero _)
  -- every prime factor of `y` is a square modulo `17`
  have factors : IsSquare (y.natAbs : ZMod 17) := by
    refine squareProduct _ (Int.natAbs_ne_zero.mpr y0) fun q hq d => ?_
    have dy : (q : ℤ) ∣ y := Int.natCast_dvd.mpr d
    by_cases q2 : q = 2
    · subst q2; exact ⟨6,by decide⟩
    have : Fact q.Prime := ⟨hq⟩
    have q17 : q ≠ 17 := by rintro rfl; exact ny (by exact_mod_cast dy)
    have e : (x : ZMod q)^4 = 17*(z : ZMod q)^4 := by
      have m := congrArg (Int.cast : ℤ → ZMod q) h
      push_cast at m
      rw [(ZMod.intCast_zmod_eq_zero_iff_dvd y q).mpr dy] at m
      linear_combination -m
    have z0 : (z : ZMod q) ≠ 0 := by
      intro z0
      have x0 : (x : ZMod q) = 0 := by rw [z0] at e; simpa using e
      exact (Nat.prime_iff_prime_int.mp hq).not_isUnit (cop.isUnit_of_dvd'
        ((ZMod.intCast_zmod_eq_zero_iff_dvd x q).mp x0) ((ZMod.intCast_zmod_eq_zero_iff_dvd z q).mp z0))
    have s : IsSquare ((17 : ℕ) : ZMod q) :=
      ⟨(x : ZMod q)^2/(z : ZMod q)^2,by push_cast; field_simp; linear_combination -e⟩
    exact (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 17) (q := q) (by norm_num) q2).mpr s
  -- so `y` is a square, since `-1` is one
  have sy : IsSquare (y : ZMod 17) := by
    have neg : IsSquare (-1 : ZMod 17) := ⟨4,by decide⟩
    rcases Int.natAbs_eq y with k | k <;> rw [k]
    · rw [Int.cast_natCast]; exact factors
    · rw [Int.cast_neg,Int.cast_natCast,← neg_one_mul]; exact neg.mul factors
  obtain ⟨c,hc⟩ := sy
  have c0 : c ≠ 0 := by
    rintro rfl
    exact ny (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd y 17).mp (by simpa using hc))
  -- `2c⁴ = x⁴`, but `2` is not a fourth power
  have m := congrArg (Int.cast : ℤ → ZMod 17) h
  push_cast at m
  rw [hc,show (17 : ZMod 17) = 0 by decide] at m
  exact (by decide : ∀ t : ZMod 17, t^4 ≠ 2) (x/c) (by field_simp; linear_combination -m)

/-- Rational numbers `x`, `z` that are not both zero can be multiplied by some `t` to become coprime integers. -/
lemma coprimeMultiple {x z : ℚ} (h : ¬ (x = 0 ∧ z = 0)) :
    ∃ (t : ℚ) (a c : ℤ), t ≠ 0 ∧ t*x = a ∧ t*z = c ∧ IsCoprime a c := by
  have dx : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have dz : (z.den : ℚ) ≠ 0 := by exact_mod_cast z.den_ne_zero
  let A : ℤ := x.num*z.den
  let C : ℤ := z.num*x.den
  have ne : ¬ (A = 0 ∧ C = 0) := by
    rintro ⟨h1,h2⟩
    simp only [A,C,mul_eq_zero,Int.natCast_eq_zero,x.den_ne_zero,z.den_ne_zero,or_false,Rat.num_eq_zero] at h1 h2
    exact h ⟨h1,h2⟩
  have g0 : (Int.gcd A C : ℤ) ≠ 0 := by
    intro e; exact ne (Int.gcd_eq_zero_iff.mp (by exact_mod_cast e))
  obtain ⟨a,ha⟩ := Int.gcd_dvd_left (a := A) (b := C)
  obtain ⟨c,hc⟩ := Int.gcd_dvd_right (a := A) (b := C)
  have g0' : ((Int.gcd A C : ℤ) : ℚ) ≠ 0 := by exact_mod_cast g0
  refine ⟨x.den*z.den/(Int.gcd A C : ℤ),a,c,div_ne_zero (mul_ne_zero dx dz) g0',?_,?_,?_⟩
  · have e : ((Int.gcd A C : ℤ) : ℚ)*a = x.num*z.den := by exact_mod_cast ha.symm
    rw [div_mul_eq_mul_div,div_eq_iff g0']
    linear_combination -e+(z.den : ℚ)*x.mul_den_eq_num
  · have e : ((Int.gcd A C : ℤ) : ℚ)*c = z.num*x.den := by exact_mod_cast hc.symm
    rw [div_mul_eq_mul_div,div_eq_iff g0']
    linear_combination -e+(x.den : ℚ)*z.mul_den_eq_num
  · have b := Int.gcd_eq_gcd_ab A C
    refine ⟨Int.gcdA A C,Int.gcdB A C,mul_left_cancel₀ g0 ?_⟩
    linear_combination -b-Int.gcdA A C*ha-Int.gcdB A C*hc

/-- If `2y²` is an integer, so is `y`. -/
lemma integerOfTwice {y : ℚ} {n : ℤ} (h : 2*y^2 = n) : ∃ m : ℤ, y = m := by
  have d0 : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_ne_zero
  have e : 2*y.num^2 = n*(y.den : ℤ)^2 := by
    have : 2*(y.num : ℚ)^2 = n*(y.den : ℚ)^2 := by rw [← h,← y.mul_den_eq_num]; ring
    exact_mod_cast this
  have cop : IsCoprime ((y.den : ℤ)^2) (y.num^2) :=
    (Int.isCoprime_iff_nat_coprime.mpr (by simpa using y.reduced.symm)).pow
  have d2 : ((y.den : ℤ))^2 ∣ 2 := cop.dvd_of_dvd_mul_right ⟨n,by linear_combination e⟩
  have le := Int.le_of_dvd two_pos d2
  have one : y.den = 1 := by have := y.den_pos; have : (y.den : ℤ) < 2 := by nlinarith
                             omega
  exact ⟨y.num,by rw [← Rat.mul_den_eq_num,one]; simp⟩

/-- Step 1. There is no rational solution. -/
theorem noRational {x y z : ℚ} (h : Eq x y z) : (x,y,z) = (0,0,0) := by
  unfold Eq at h
  by_cases xz : x = 0 ∧ z = 0
  · obtain ⟨rfl,rfl⟩ := xz
    have : y = 0 := by simpa using h
    rw [this]
  exfalso
  obtain ⟨t,a,c,-,ha,hc,cop⟩ := coprimeMultiple xz
  have e : 2*(t^2*y)^2 = ((a^4-17*c^4 : ℤ) : ℚ) := by push_cast; rw [← ha,← hc]; linear_combination t^4*h
  obtain ⟨b,hb⟩ := integerOfTwice e
  rw [hb] at e
  exact noInteger cop (by exact_mod_cast e)

/-! ### Step 2 -/

lemma squareTwo : IsSquare (2 : ZMod 17) := ⟨6,by decide⟩

/-- Where `2` is a square, `(1,1/s,0)` is a solution. -/
lemma ofRootTwo {K : Type*} [Field K] [CharZero K] (h : IsSquare (2 : K)) : Sol K := by
  obtain ⟨s,hs⟩ := h
  have s0 : s ≠ 0 := by rintro rfl; norm_num at hs
  exact ⟨1,1/s,0,by simp,by unfold Eq; field_simp; linear_combination hs⟩

section Padic
variable {p : ℕ} [hp : Fact p.Prime]

lemma toField (x y z : ℤ_[p]) (ne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) (e : 2*y^2 = x^4-17*z^4) : Sol ℚ_[p] := by
  refine ⟨x,y,z,?_,by unfold Eq; exact_mod_cast congrArg ((↑) : ℤ_[p] → ℚ_[p]) e⟩
  simp only [ne_eq,Prod.mk.injEq,PadicInt.coe_eq_zero]; tauto

lemma lift (x : ZMod p) : ∃ a : ℤ_[p], toZMod a = x := ⟨x.val,by simp⟩

lemma unitTwo (h2 : p ≠ 2) : IsUnit (2 : ℤ_[p]) := (Squares.unitRed _).mpr (by rw [map_ofNat]; exact twoNe h2)

/-- If `2` is a square modulo `p`, it is one in `ℚ_p`. -/
lemma rootTwo (h2 : p ≠ 2) (h : IsSquare (2 : ZMod p)) : Sol ℚ_[p] := by
  apply ofRootTwo
  have := (Squares.integralSquare 2 (unitTwo h2)).mpr ((Squares.odd h2 2 (unitTwo h2)).mpr (by rwa [map_ofNat]))
  exact_mod_cast this

/-- For `p = 2` the number `3` is near enough to a fourth root of `17`. -/
lemma twoSol : Sol ℚ_[2] := by
  let f : ℤ_[2][X] := X^4-C 17
  have n2 : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using (PadicInt.norm_p (p := 2))
  have n27 : ‖(27 : ℤ_[2])‖ = 1 := PadicInt.isUnit_iff.mp ((Squares.unitRed _).mpr (by rw [map_ofNat]; decide))
  obtain ⟨x,⟨hx,-⟩,-⟩ := Hensel.newton f 3 (by
    have v : f.eval 3 = 2^6 := by simp [f]; norm_num
    have d : f.derivative.eval 3 = 2^2*27 := by simp [f]; norm_num
    rw [v,d,norm_mul,norm_pow,norm_pow,n2,n27]; norm_num)
  have e : x^4 = 17 := sub_eq_zero.mp (by simpa [f] using hx)
  exact toField x 0 1 (by simp) (by linear_combination -e)

/-! ### Step 3 -/

lemma seventeen (h : p ≠ 17) : (17 : ZMod p) ≠ 0 := by
  have := natZero (p := p) (n := 17) fun q hq d => by
    rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp d]; exact h
  exact_mod_cast this

/-- Step 3. `p ≡ 3` modulo `8`. -/
theorem threeModEight (h : p % 8 = 3) : Sol ℚ_[p] := by
  have h2 : p ≠ 2 := by rintro rfl; simp at h
  have t := twoNe h2
  obtain ⟨u,y,e⟩ := commonValue h2 17 t
  -- one of `u` and `-u` is a square
  obtain ⟨x,hx⟩ : ∃ x : ZMod p, x^4 = 17+2*y^2 := by
    have neg : ¬ IsSquare (-1 : ZMod p) := fun s => ZMod.exists_sq_eq_neg_one_iff.mp s (by omega)
    by_cases s : IsSquare u
    · obtain ⟨x,rfl⟩ := s; exact ⟨x,by rw [← e]; ring⟩
    · obtain ⟨x,hx⟩ := mulNonsquare neg s
      exact ⟨x,by rw [← e]; linear_combination -(x*x-u)*hx⟩
  obtain ⟨a,rfl⟩ := lift x
  obtain ⟨b,rfl⟩ := lift y
  by_cases x0 : toZMod a = 0
  · -- then `y` is not zero, and we solve for `y`
    have y0 : toZMod b ≠ 0 := by
      intro y0
      rw [x0,y0] at hx
      exact seventeen (p := p) (by rintro rfl; simp at h) (by simpa using hx.symm)
    obtain ⟨c,hc,-⟩ := liftRoot 2 2 (a^4-17) b (by simp only [map_mul,map_sub,map_pow,map_ofNat]; linear_combination -hx)
      (by simp [t,y0,map_ofNat])
    exact toField a c 1 (by simp) (by linear_combination hc)
  · have four : ((4 : ℕ) : ZMod p) ≠ 0 := by
      rw [show ((4 : ℕ) : ZMod p) = 2*2 by norm_num]; exact mul_ne_zero t t
    obtain ⟨c,hc,-⟩ := liftRoot 4 1 (17+2*b^2) a (by
      simp only [map_mul,map_add,map_pow,map_ofNat,map_one]; linear_combination hx)
      (by rw [map_one,mul_one]; exact mul_ne_zero four (pow_ne_zero _ x0))
    exact toField c b 1 (by simp) (by linear_combination -hc)

/-! ### Step 4 -/

/-- Step 4. `p ≡ 5` modulo `8`. -/
theorem fiveModEight (h : p % 8 = 5) : Sol ℚ_[p] := by
  have h2 : p ≠ 2 := by rintro rfl; simp at h
  have t := twoNe h2
  have n17 := seventeen (p := p) (by rintro rfl; simp at h)
  have u17 : IsUnit (17 : ℤ_[p]) := (Squares.unitRed _).mpr (by rwa [map_ofNat])
  have neg : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  have non2 : ¬ IsSquare (2 : ZMod p) := fun s => by have := (ZMod.exists_sq_eq_two_iff h2).mp s; omega
  -- if a unit `c` is not a square, then `c = 2e²` with a unit `e`
  have half (c : ℤ_[p]) (hc : ¬ IsSquare (toZMod c)) : ∃ e : ℤ_[p], e ≠ 0 ∧ 2*e^2 = c := by
    obtain ⟨r,hr⟩ := mulNonsquare non2 hc
    have c0 : toZMod c ≠ 0 := by intro z; rw [z] at hc; exact hc IsSquare.zero
    have r0 : r ≠ 0 := by rintro rfl; rw [mul_zero] at hr; exact mul_ne_zero t c0 hr
    obtain ⟨a,ha⟩ := lift (r/2)
    obtain ⟨e,he,re⟩ := liftRoot 2 2 c a (by
      simp only [map_mul,map_pow,map_ofNat]; rw [ha]; field_simp; linear_combination -hr)
      (by simp [t,ha,r0,map_ofNat])
    refine ⟨e,?_,he⟩
    rintro rfl
    rw [map_zero,ha] at re
    exact div_ne_zero r0 t re.symm
  by_cases s17 : IsSquare (17 : ZMod p)
  swap
  · -- `-17/2` is a square
    obtain ⟨y,y0,hy⟩ := half (-17) (by
      rw [map_neg,map_ofNat]
      intro s; exact s17 (by have := neg.mul s; simpa using this))
    exact toField 0 y 1 (by simp) (by linear_combination hy)
  obtain ⟨d,hd⟩ := (Squares.odd h2 17 u17).mpr (by rwa [map_ofNat])
  have ud : IsUnit d := isUnit_of_mul_isUnit_left (hd ▸ u17)
  by_cases sd : IsSquare (toZMod d)
  · obtain ⟨x,hx⟩ := (Squares.odd h2 d ud).mpr sd
    exact toField x 0 1 (by simp) (by linear_combination hd+(d+x*x)*hx)
  · obtain ⟨e,e0,he⟩ := half d sd
    obtain ⟨i,hi⟩ := (Squares.odd h2 (-1) isUnit_one.neg).mpr (by rwa [map_neg,map_one])
    -- `(1+i)⁴ = (2i)² = -4`
    have four : (1+i)^4 = -4 := by linear_combination -(i^2+4*i+5)*hi
    have s17 : 17 = 4*e^4 := by linear_combination hd-(d+2*e^2)*he
    refine toField (e*(1+i)) (2*i*e^2) 1 (by simp) ?_
    linear_combination -e^4*four-8*e^4*hi+s17

end Padic

/-- (a) The equation is solvable at every place. -/
theorem everywhere (v : Place) : Sol v.Completion := by
  cases v with
  | infinite => exact ofRootTwo (K := ℝ) (Real.isSquare_iff.mpr (by norm_num))
  | prime p =>
    change Sol ℚ_[p]
    by_cases h2 : (p : ℕ) = 2
    · obtain ⟨p,hp⟩ := p
      obtain rfl : p = 2 := h2
      exact twoSol
    by_cases h17 : (p : ℕ) = 17
    · obtain ⟨p,hp⟩ := p
      obtain rfl : p = 17 := h17
      exact rootTwo (by norm_num) squareTwo
    have o := p.2.eq_two_or_odd.resolve_left h2
    have c : ((p : ℕ) % 8 = 1 ∨ (p : ℕ) % 8 = 7) ∨ (p : ℕ) % 8 = 3 ∨ (p : ℕ) % 8 = 5 := by omega
    rcases c with c | c | c
    · exact rootTwo h2 ((ZMod.exists_sq_eq_two_iff h2).mpr c)
    · exact threeModEight c
    · exact fiveModEight c

/-! ### Step 5 -/

/-- The system of part (c). -/
def System {K : Type*} [Field K] (x y u w : K) : Prop := 2*y^2 = u^2-17*w^2 ∧ u*w = x^2

/-- A solution of the equation gives one of the system. -/
theorem systemOf {K : Type*} [Field K] [CharZero K] (h : Sol K) :
    ∃ x y u w : K, (x,y,u,w) ≠ (0,0,0,0) ∧ System x y u w := by
  obtain ⟨x,y,z,ne,e⟩ := h
  unfold Eq at e
  refine ⟨x*z,y,x^2,z^2,fun k => ne ?_,by linear_combination e,by ring⟩
  simp only [Prod.mk.injEq,pow_eq_zero_iff two_ne_zero] at k ⊢
  exact ⟨k.2.2.1,k.2.1,k.2.2.2⟩

/-- `2y² = u²` has only the solution zero, and so has `2y² = -17w²`. -/
lemma noRootTwo {y u : ℚ} (h : 2*y^2 = u^2) : y = 0 ∧ u = 0 := by
  have y0 : y = 0 := by
    by_contra n
    refine irrational_sqrt_two ⟨|u/y|,?_⟩
    rw [eq_comm,Real.sqrt_eq_iff_mul_self_eq two_pos.le (by positivity)]
    have : (|u/y|)*(|u/y|) = 2 := by rw [abs_mul_abs_self]; field_simp; linear_combination -h
    exact_mod_cast this.symm
  exact ⟨y0,by rw [y0] at h; simpa using h.symm⟩

/-- The system has no rational solution. -/
theorem noSystem {x y u w : ℚ} (h : System x y u w) : (x,y,u,w) = (0,0,0,0) := by
  obtain ⟨h1,h2⟩ := h
  by_cases w0 : w = 0
  · subst w0
    have x0 : x = 0 := by simpa using h2.symm
    obtain ⟨rfl,rfl⟩ := noRootTwo (y := y) (u := u) (by linear_combination h1)
    rw [x0]
  by_cases u0 : u = 0
  · subst u0
    exact absurd (by nlinarith [sq_nonneg y,sq_nonneg w] : w^2 = 0) (pow_ne_zero 2 w0)
  exfalso
  -- `r = x/w` has `u/w = r²`
  have e : Eq (x/w) (y/w) 1 := by
    have r : u/w = (x/w)^2 := by field_simp; linear_combination h2
    unfold Eq
    rw [show (x/w)^4 = (u/w)^2 by rw [r]; ring]
    field_simp; linear_combination h1
  simpa using noRational e

/-- nt.places.quartic.proof, all three parts. -/
theorem quartic :
    (∀ v : Place, ∃ x y z : v.Completion, (x,y,z) ≠ (0,0,0) ∧ 2*y^2 = x^4-17*z^4) ∧
    (∀ x y z : ℚ, 2*y^2 = x^4-17*z^4 → (x,y,z) = (0,0,0)) ∧
    (∀ v : Place, ∃ x y u w : v.Completion, (x,y,u,w) ≠ (0,0,0,0) ∧ 2*y^2 = u^2-17*w^2 ∧ u*w = x^2) ∧
    (∀ x y u w : ℚ, 2*y^2 = u^2-17*w^2 → u*w = x^2 → (x,y,u,w) = (0,0,0,0)) ∧
    (∃ y u w : ℚ, (y,u,w) ≠ (0,0,0) ∧ 2*y^2 = u^2-17*w^2) ∧
    ∃ x u w : ℚ, (x,u,w) ≠ (0,0,0) ∧ u*w = x^2 :=
  ⟨everywhere,fun _ _ _ h => noRational h,fun v => systemOf (everywhere v),fun _ _ _ _ h k => noSystem ⟨h,k⟩,
    ⟨2,5,1,by simp,by norm_num⟩,⟨1,1,1,by simp,by norm_num⟩⟩

end Arche.Lessons.Places.Quartic
