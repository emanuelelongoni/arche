import Mathlib
import Arche.Lessons.QuadraticForms.Ternary

/-! The problems of the cluster: conics with rational points, and forms in four variables without zeros over
the `p`-adic numbers. -/

namespace Arche.Lessons.QuadraticForms.Exercises
open Shared PadicInt Padic.Squares OddPrimes

/-! ### x.nt.quadratic.conics -/

/-- A solution that is not zero can be divided by the common factor of its coordinates. -/
lemma coprimeSolution {f : ℤ → ℤ → ℤ → Prop} {k : ℕ} (hk : k.Prime)
    (hom : ∀ d x y z, d ≠ 0 → f (d*x) (d*y) (d*z) → f x y z)
    (all : ∀ x y z, f x y z → (k : ℤ) ∣ x ∧ (k : ℤ) ∣ y ∧ (k : ℤ) ∣ z) (x y z : ℤ) (h : f x y z) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have h0 : (k : ℤ) ≠ 0 := by exact_mod_cast hk.ne_zero
  by_contra n
  -- the common factor of a solution
  let g := gcd x (gcd y z)
  have hg : g ≠ 0 := by
    intro e
    obtain ⟨a,b⟩ := (gcd_eq_zero_iff _ _).mp e
    obtain ⟨b,c⟩ := (gcd_eq_zero_iff _ _).mp b
    exact n ⟨a,b,c⟩
  obtain ⟨x',hx⟩ : g ∣ x := gcd_dvd_left _ _
  obtain ⟨y',hy⟩ : g ∣ y := (gcd_dvd_right _ _).trans (gcd_dvd_left _ _)
  obtain ⟨z',hz⟩ : g ∣ z := (gcd_dvd_right _ _).trans (gcd_dvd_right _ _)
  rw [hx,hy,hz] at h
  obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩ := all _ _ _ (hom g _ _ _ hg h)
  have d : g*k ∣ g := dvd_gcd ⟨a,by rw [hx]; ring⟩ (dvd_gcd ⟨b,by rw [hy]; ring⟩ ⟨c,by rw [hz]; ring⟩)
  have one : (k : ℤ) ∣ 1 := by
    rw [← mul_dvd_mul_iff_left hg,mul_one]; exact d
  exact (Nat.prime_iff_prime_int.mp hk).not_dvd_one one

lemma three_dvd {x : ℤ} : (3 : ℤ) ∣ x ↔ (x : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).symm

/-- Step 1 (a). -/
lemma first (x y z : ℤ) (h : 3*x^2+5*y^2 = 7*z^2) : x = 0 ∧ y = 0 ∧ z = 0 := by
  refine coprimeSolution (f := fun x y z => 3*x^2+5*y^2 = 7*z^2) Nat.prime_three (fun d x y z hd e => ?_)
    (fun x y z e => ?_) x y z h
  · exact mul_left_cancel₀ (pow_ne_zero 2 hd) (by linear_combination e)
  · -- `y² ≡ 2z² (mod 3)`, and `2` is not a square modulo `3`
    have m : (y : ZMod 3)^2 = 2*(z : ZMod 3)^2 := by
      have := congrArg (Int.cast : ℤ → ZMod 3) e
      push_cast at this
      have t : (3 : ZMod 3) = 0 := rfl
      linear_combination 5*this+(-5*(x : ZMod 3)^2-8*(y : ZMod 3)^2+11*(z : ZMod 3)^2)*t
    have r := (by decide : ∀ a b : ZMod 3, a^2 = 2*b^2 → a = 0 ∧ b = 0) _ _ m
    obtain ⟨b,rfl⟩ := three_dvd.mpr r.1
    obtain ⟨c,rfl⟩ := three_dvd.mpr r.2
    have hx : (3 : ℤ) ∣ x := Int.prime_three.dvd_of_dvd_pow (n := 2) ⟨7*c^2-5*b^2,by linarith⟩
    exact ⟨hx,dvd_mul_right _ _,dvd_mul_right _ _⟩

/-- Step 1 (c). -/
lemma third (x y z : ℤ) (h : x^2+y^2 = 21*z^2) : x = 0 ∧ y = 0 ∧ z = 0 := by
  refine coprimeSolution (f := fun x y z => x^2+y^2 = 21*z^2) Nat.prime_three (fun d x y z hd e => ?_)
    (fun x y z e => ?_) x y z h
  · exact mul_left_cancel₀ (pow_ne_zero 2 hd) (by linear_combination e)
  · -- `x² ≡ -y² (mod 3)`, and `-1` is not a square modulo `3`
    have m : (x : ZMod 3)^2 = -(y : ZMod 3)^2 := by
      have := congrArg (Int.cast : ℤ → ZMod 3) e
      push_cast at this
      have t : (21 : ZMod 3) = 0 := rfl
      linear_combination this+(z : ZMod 3)^2*t
    have r := (by decide : ∀ a b : ZMod 3, a^2 = -b^2 → a = 0 ∧ b = 0) _ _ m
    obtain ⟨a,rfl⟩ := three_dvd.mpr r.1
    obtain ⟨b,rfl⟩ := three_dvd.mpr r.2
    have hz : (3 : ℤ) ∣ z := by
      have d : (3 : ℤ) ∣ 7*z^2 := ⟨a^2+b^2,by linarith⟩
      exact Int.prime_three.dvd_of_dvd_pow ((Int.prime_three.dvd_or_dvd d).resolve_left (by norm_num))
    exact ⟨dvd_mul_right _ _,dvd_mul_right _ _,hz⟩

/-- A rational number whose residue modulo an odd prime is a square different from zero. -/
lemma squareAt (p : Nat.Primes) (h : (p : ℕ) ≠ 2) {n s : ℤ} (hs : ¬ ((p : ℕ) : ℤ) ∣ s) (e : ((p : ℕ) : ℤ) ∣ n-s^2) :
    IsSquare ((n : ℚ) : ℚ_[p]) := by
  have m : toZMod (n : ℤ_[p]) = (s : ZMod p)^2 := by
    rw [map_intCast,← sub_eq_zero]
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr e
  have hs' : (s : ZMod p) ≠ 0 := fun z => hs ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z)
  have u : IsUnit (n : ℤ_[p]) := (unitRed _).mpr (by rw [m]; exact pow_ne_zero _ hs')
  have := (integralSquare _ u).mpr ((odd h _ u).mpr ⟨s,by rw [m,sq]⟩)
  simpa using this

/-- Step 2: all symbols of `z² = 26x² + 65y²` are one, except perhaps the one at the prime `2`. -/
lemma symbols (v : Place) (hv : v ≠ .prime ⟨2,Nat.prime_two⟩) : symbol v 26 65 = 1 := by
  cases v with
  | infinite => exact Product.symbolInfinite _ (by norm_num)
  | prime p =>
    have h2 : (p : ℕ) ≠ 2 := fun e => hv (congrArg _ (Subtype.ext e))
    have cast (n : ℤ) : (((n : ℚ)) : ℚ_[p]) = n := by simp
    by_cases h5 : (p : ℕ) = 5
    · -- `26 ≡ 1` is a square modulo `5`
      refine ofSquareLeft _ ?_
      have := squareAt p h2 (n := 26) (s := 1) (by rw [h5]; norm_num) (by rw [h5]; norm_num)
      exact_mod_cast this
    by_cases h13 : (p : ℕ) = 13
    · -- `(26,65) = (26,-26·65) = (26,-10)`, and `-10 ≡ 3 ≡ 4²` modulo `13`
      have s := squareAt p h2 (n := -10) (s := 4) (by rw [h13]; norm_num) (by rw [h13]; norm_num)
      rw [symbol_prime,twist (by simp),show -(((26 : ℚ) : ℚ_[p])*((65 : ℚ) : ℚ_[p])) = (((-10 : ℤ) : ℚ) : ℚ_[p])*13^2 by
        push_cast; norm_num,sqRight _ _ (by norm_num)]
      exact ofSquare _ s
    -- at the other odd primes both numbers are units
    have unit {n : ℕ} (hn : ∀ q : ℕ, q.Prime → q ∣ n → q = 2 ∨ q = 5 ∨ q = 13) : ‖((n : ℚ) : ℚ_[p])‖ = 1 := by
      rw [Rat.cast_natCast,Padic.norm_natCast_eq_one_iff]
      exact (Nat.Prime.coprime_iff_not_dvd p.2).mpr fun d => by rcases hn p p.2 d with h | h | h <;> contradiction
    have q26 : ∀ q : ℕ, q.Prime → q ∣ 26 → q = 2 ∨ q = 5 ∨ q = 13 := fun q hq d => by
      rw [show 26 = 2*13 from rfl,hq.dvd_mul,Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
        Nat.prime_dvd_prime_iff_eq hq (by norm_num)] at d; tauto
    have q65 : ∀ q : ℕ, q.Prime → q ∣ 65 → q = 2 ∨ q = 5 ∨ q = 13 := fun q hq d => by
      rw [show 65 = 5*13 from rfl,hq.dvd_mul,Nat.prime_dvd_prime_iff_eq hq Nat.prime_five,
        Nat.prime_dvd_prime_iff_eq hq (by norm_num)] at d; tauto
    exact Product.unitPlace p h2 (by exact_mod_cast unit q26) (by exact_mod_cast unit q65)

/-- Step 2: so the equation (b) has a rational solution. -/
lemma second : ∃ x y z : ℚ, (x,y,z) ≠ (0,0,0) ∧ 2*x^2+5*y^2 = 13*z^2 := by
  obtain ⟨x,y,z,ne,e⟩ := (Ternary.ternary 26 65 (by norm_num) (by norm_num)).2 _ symbols
  refine ⟨x,y,z/13,?_,by linear_combination -e/13⟩
  simpa using ne

/-- x.nt.quadratic.conics.solution: (a) and (c) have only the zero solution. For (b) the local conditions give a
rational solution, and `(2,1,1)` is one. -/
theorem conics :
    (∀ x y z : ℤ, 3*x^2+5*y^2 = 7*z^2 → x = 0 ∧ y = 0 ∧ z = 0) ∧
    ((∀ v, v ≠ .prime ⟨2,Nat.prime_two⟩ → symbol v 26 65 = 1) ∧
      (∃ x y z : ℚ, (x,y,z) ≠ (0,0,0) ∧ 2*x^2+5*y^2 = 13*z^2) ∧ (2 : ℤ)*2^2+5*1^2 = 13*1^2) ∧
    ∀ x y z : ℤ, x^2+y^2 = 21*z^2 → x = 0 ∧ y = 0 ∧ z = 0 :=
  ⟨first,⟨symbols,second,by norm_num⟩,third⟩

/-! ### x.nt.quadratic.four-variables -/

section Padic
variable {p : ℕ} [hp : Fact p.Prime]

/-- The highest power of `p` that divides all coordinates. -/
lemma highestPower {n : ℕ} {v : Fin n → ℚ_[p]} (h : v ≠ 0) :
    ∃ (k : ℤ) (w : Fin n → ℤ_[p]), (∃ i, IsUnit (w i)) ∧ ∀ i, v i = (p : ℚ_[p])^k*w i := by
  have : Nonempty (Fin n) := by
    by_contra e
    rw [not_nonempty_iff] at e
    exact h (Subsingleton.elim _ _)
  obtain ⟨i,hi⟩ := Finite.exists_max (fun i => ‖v i‖)
  have nz : v i ≠ 0 := by
    intro zero
    rw [zero,norm_zero] at hi
    exact h (funext fun j => norm_le_zero_iff.mp (hi j))
  obtain ⟨k,u,hu,e⟩ := Formulas.form (v i) nz
  have pk : (p : ℚ_[p])^k ≠ 0 := zpow_ne_zero _ pNe
  have norm : ‖v i‖ = ‖(p : ℚ_[p])^k‖ := by
    rw [e,norm_mul,show ‖(u : ℚ_[p])‖ = 1 from PadicInt.isUnit_iff.mp hu,mul_one]
  have int (j) : ‖v j/(p : ℚ_[p])^k‖ ≤ 1 := by
    rw [norm_div,← norm]; exact div_le_one_of_le₀ (hi j) (norm_nonneg _)
  refine ⟨k,fun j => ⟨_,int j⟩,⟨i,PadicInt.isUnit_iff.mpr ?_⟩,fun j => ?_⟩
  · change ‖v i/(p : ℚ_[p])^k‖ = 1
    rw [norm_div,← norm,div_self (norm_ne_zero_iff.mpr nz)]
  · change v j = _*(v j/_); field_simp

/-- Step 1: the exponent of `x² - uy²` is even. -/
lemma evenExponent {u : ℤ} (hu : ¬ IsSquare (u : ZMod p)) {x y : ℚ_[p]} (h : (x,y) ≠ (0,0)) :
    ∃ (k : ℤ) (w : ℤ_[p]), IsUnit w ∧ x^2-u*y^2 = (p : ℚ_[p])^(2*k)*w := by
  obtain ⟨k,w,hw,e⟩ := highestPower (v := ![x,y]) (fun z => h (by
    have h0 : x = 0 := congrFun z 0
    have h1 : y = 0 := congrFun z 1
    rw [h0,h1]))
  have e0 : x = _ := e 0
  have e1 : y = _ := e 1
  refine ⟨k,w 0^2-u*w 1^2,(unitRed _).mpr fun z => ?_,?_⟩
  · -- `u` would be a square modulo `p`
    rw [map_sub,map_mul,map_pow,map_pow,map_intCast] at z
    have r1 : toZMod (w 1) = 0 := by
      by_contra n
      exact hu ⟨toZMod (w 0)/toZMod (w 1),by field_simp; linear_combination -z⟩
    have r0 : toZMod (w 0) = 0 := by
      rw [r1] at z; exact pow_eq_zero_iff (two_ne_zero) |>.mp (by linear_combination z)
    obtain ⟨i,hi⟩ := hw
    fin_cases i
    · exact (unitRed _).mp hi r0
    · exact (unitRed _).mp hi r1
  · rw [e0,e1,two_mul,zpow_add₀ pNe]; push_cast; ring

/-- Step 1. The two halves have exponents of different parity. -/
theorem oddPrime {u : ℤ} (hu : ¬ IsSquare (u : ZMod p)) (x y z w : ℚ_[p]) (h : x^2-u*y^2-p*z^2+p*u*w^2 = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
  have e : x^2-u*y^2 = p*(z^2-u*w^2) := by linear_combination h
  by_cases a : (x,y) = (0,0)
  · by_cases b : (z,w) = (0,0)
    · simp only [Prod.mk.injEq] at a b; exact ⟨a.1,a.2,b.1,b.2⟩
    · obtain ⟨k,s,hs,es⟩ := evenExponent hu b
      simp only [Prod.mk.injEq] at a
      rw [es,a.1,a.2] at e
      exact absurd e.symm (by
        simpa using ⟨hp.out.ne_zero,zpow_ne_zero _ pNe,hs.ne_zero⟩)
  · obtain ⟨k,s,hs,es⟩ := evenExponent hu a
    have ne : x^2-u*y^2 ≠ 0 := by rw [es]; exact mul_ne_zero (zpow_ne_zero _ pNe) (unitNe hs)
    by_cases b : (z,w) = (0,0)
    · simp only [Prod.mk.injEq] at b
      rw [b.1,b.2] at e; exact (ne (by rw [e]; ring)).elim
    · obtain ⟨l,t,ht,et⟩ := evenExponent hu b
      have f : Form (x^2-(u : ℚ_[p])*y^2) (2*l+1,t) :=
        ⟨ht,by change _ = (p : ℚ_[p])^(2*l+1)*(t : ℚ_[p]); rw [e,et,zpow_add₀ pNe,zpow_one]; ring⟩
      have := congrArg Prod.fst ((decompose _ ne).unique ⟨hs,es⟩ f : ((2*k,s) : ℤ × ℤ_[p]) = _)
      simp only at this; omega

end Padic

/-- Step 2: the sum of four squares over `ℚ₂`. -/
theorem primeTwo (x y z w : ℚ_[2]) (h : x^2+y^2+z^2+w^2 = 0) : x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
  by_contra n
  obtain ⟨k,v,hv,e⟩ := highestPower (v := ![x,y,z,w]) (fun s => n
    ⟨congrFun s 0,congrFun s 1,congrFun s 2,congrFun s 3⟩)
  have e0 : x = _ := e 0
  have e1 : y = _ := e 1
  have e2 : z = _ := e 2
  have e3 : w = _ := e 3
  have sum : v 0^2+v 1^2+v 2^2+v 3^2 = 0 := by
    apply PadicInt.coe_inj.mp
    push_cast
    refine (mul_eq_zero.mp (?_ : ((2 : ℕ) : ℚ_[2])^k*((2 : ℕ) : ℚ_[2])^k*_ = 0)).resolve_left
      (mul_ne_zero (zpow_ne_zero _ pNe) (zpow_ne_zero _ pNe))
    rw [e0,e1,e2,e3] at h; linear_combination h
  -- squares modulo eight are `0`, `1`, `4`, and `1` for odd numbers
  let f : Fin 3 → ZMod 8 := ![0,1,4]
  have sq (i) : ∃ j, TwoAdic.r (v i)^2 = f j ∧ (IsUnit (v i) → j = 1) := by
    rw [TwoAdic.rUnit]
    exact (by decide : ∀ a : ZMod 8, ∃ j, a^2 = (![0,1,4] : Fin 3 → ZMod 8) j ∧
      (a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7 → j = 1)) _
  choose j hj odd using sq
  have m : f (j 0)+f (j 1)+f (j 2)+f (j 3) = 0 := by
    rw [← hj,← hj,← hj,← hj]
    simpa [TwoAdic.r] using congrArg TwoAdic.r sum
  -- if some variable is odd, all four are, and then the sum is four
  have none := (by decide : ∀ a b c d : Fin 3, (![0,1,4] : Fin 3 → ZMod 8) a+(![0,1,4] : Fin 3 → ZMod 8) b
    +(![0,1,4] : Fin 3 → ZMod 8) c+(![0,1,4] : Fin 3 → ZMod 8) d = 0 → a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1 ∧ d ≠ 1) _ _ _ _ m
  obtain ⟨i,hi⟩ := hv
  have := odd i hi
  fin_cases i <;> simp_all

/-- x.nt.quadratic.four-variables.solution: `x² - uy² - pz² + puw²` for odd `p`, and the sum of four squares for
`p = 2`, have only the zero solution. -/
theorem fourVariables :
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ u : ℤ, ¬ IsSquare (u : ZMod p) → ∀ x y z w : ℚ_[p],
      x^2-u*y^2-p*z^2+p*u*w^2 = 0 → x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0) ∧
    ∀ x y z w : ℚ_[2], x^2+y^2+z^2+w^2 = 0 → x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 :=
  ⟨fun _ _ _ _ hu => oddPrime hu,primeTwo⟩

end Arche.Lessons.QuadraticForms.Exercises
