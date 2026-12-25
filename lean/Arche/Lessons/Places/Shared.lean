import Mathlib
import Arche.Lessons.QuadraticForms.OddPrimes

/-! Facts that several files on places use: Hensel's lemma for a simple root modulo `p`, and the count of
remainders that gives a common value of `x²` and `c + d·y²`. -/

namespace Arche.Lessons.Places.Shared
open Polynomial PadicInt Arche.Lessons.Padic

section Count
variable {p : ℕ} [hp : Fact p.Prime]

open Finset in
/-- There are at least `(p+1)/2` values `c + d·x²`. -/
lemma manyValues (c : ZMod p) {d : ZMod p} (hd : d ≠ 0) :
    p ≤ 2*(univ.image fun x : ZMod p => c+d*x^2).card := by
  classical
  have h := card_le_mul_card_image (f := fun x : ZMod p => c+d*x^2) univ 2 (by
    intro b hb
    obtain ⟨a,-,rfl⟩ := mem_image.mp hb
    refine (card_le_card (t := {a,-a}) ?_).trans card_le_two
    intro x hx
    simp only [mem_filter,mem_univ,true_and,add_right_inj] at hx
    simpa using sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ hd hx))
  rwa [card_univ,ZMod.card] at h

open Finset in
/-- For odd `p` the remainders `x²` and the remainders `c + d·y²` cannot all be different. -/
lemma commonValue (h : p ≠ 2) (c : ZMod p) {d : ZMod p} (hd : d ≠ 0) : ∃ x y : ZMod p, x^2 = c+d*y^2 := by
  classical
  by_contra! n
  have dis : Disjoint (univ.image fun x : ZMod p => 0+1*x^2) (univ.image fun y : ZMod p => c+d*y^2) := by
    rw [disjoint_left]
    intro z hz hz'
    obtain ⟨x,-,rfl⟩ := mem_image.mp hz
    obtain ⟨y,-,e⟩ := mem_image.mp hz'
    exact n x y (by rw [e]; ring)
  have k := card_le_univ ((univ.image fun x : ZMod p => 0+1*x^2) ∪ univ.image fun y : ZMod p => c+d*y^2)
  rw [card_union_of_disjoint dis,ZMod.card] at k
  have k1 := manyValues (p := p) 0 one_ne_zero
  have k2 := manyValues c hd
  have := hp.out.eq_two_or_odd
  omega

end Count

section Squares
variable {p : ℕ} [hp : Fact p.Prime]

/-- The product of two remainders that are not squares is a square. -/
lemma mulNonsquare {a b : ZMod p} (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) : IsSquare (a*b) := by
  have na : a ≠ 0 := by rintro rfl; exact ha IsSquare.zero
  have nb : b ≠ 0 := by rintro rfl; exact hb IsSquare.zero
  rw [← quadraticChar_one_iff_isSquare (mul_ne_zero na nb),map_mul,quadraticChar_neg_one_iff_not_isSquare.mpr ha,
    quadraticChar_neg_one_iff_not_isSquare.mpr hb]
  norm_num

end Squares

section Lift
variable {p : ℕ} [hp : Fact p.Prime]

/-- Hensel's lemma for `a·Xⁿ - c`: a root modulo `p` at which the derivative `n·a·xⁿ⁻¹` is not zero. -/
lemma liftRoot (n : ℕ) (a c x : ℤ_[p]) (h : toZMod (a*x^n) = toZMod c)
    (hd : (n : ZMod p)*toZMod a*toZMod x^(n-1) ≠ 0) : ∃ b : ℤ_[p], a*b^n = c ∧ toZMod b = toZMod x := by
  obtain ⟨b,⟨hb,e⟩,-⟩ := (Hensel.simple (C a*X^n-C c) x (by simpa [sub_eq_zero] using h) (by
    have : toZMod ((C a*X^n-C c).derivative.eval x) = (n : ZMod p)*toZMod a*toZMod x^(n-1) := by
      simp [derivative_X_pow]; ring
    rwa [this])).2
  exact ⟨b,by simpa [sub_eq_zero] using hb,e⟩

/-- An integer is zero modulo `p` exactly if `p` divides it. -/
lemma natZero {n : ℕ} (h : ∀ q : ℕ, q.Prime → q ∣ n → p ≠ q) : ((n : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff]
  exact fun d => h p hp.out d rfl

lemma twoNe (h : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  have := natZero (p := p) (n := 2) fun q hq d => by
    rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp d]; exact h
  exact_mod_cast this

/-- An integral number whose remainder is not zero is not zero in `ℚ_p`. -/
lemma coeNe {b : ℤ_[p]} (h : toZMod b ≠ 0) : (b : ℚ_[p]) ≠ 0 := by
  intro e
  exact h (by rw [PadicInt.coe_eq_zero.mp e,map_zero])

end Lift

end Arche.Lessons.Places.Shared
