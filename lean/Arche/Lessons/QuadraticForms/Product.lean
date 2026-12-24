import Mathlib
import Arche.Lessons.QuadraticForms.Formulas

/-! nt.quadratic.product.proof: Hilbert's product formula and quadratic reciprocity. -/

namespace Arche.Lessons.QuadraticForms.Product
open Shared PadicInt Padic.Squares OddPrimes TwoAdic Function

/-- Step 1. The symbol is one at every odd prime at which both numbers are units. -/
lemma unitPlace (p : Nat.Primes) (h : (p : ℕ) ≠ 2) {a b : ℚ} (ha : ‖(a : ℚ_[p])‖ = 1) (hb : ‖(b : ℚ_[p])‖ = 1) :
    symbol (.prime p) a b = 1 :=
  units h (u := ⟨a,ha.le⟩) (w := ⟨b,hb.le⟩) (PadicInt.isUnit_iff.mpr ha) (PadicInt.isUnit_iff.mpr hb)

lemma symbolMul (v : Place) {a a' b : ℚ} (ha : a ≠ 0) (ha' : a' ≠ 0) (hb : b ≠ 0) :
    symbol v (a*a') b = symbol v a b * symbol v a' b := by
  unfold symbol; rw [Rat.cast_mul]
  exact Formulas.mul v (Rat.cast_ne_zero.mpr ha) (Rat.cast_ne_zero.mpr ha') (Rat.cast_ne_zero.mpr hb)

lemma symbolSwap (v : Place) (a b : ℚ) : symbol v a b = symbol v b a := swap _ _

lemma symbolInfinite {a : ℚ} (b : ℚ) (ha : 0 < a) : symbol .infinite a b = 1 :=
  ofSquareLeft _ (Real.isSquare_iff.mpr (Rat.cast_nonneg.mpr ha.le))

/-- Only finitely many symbols differ from one, and the product of all of them is one. -/
def Good (a b : ℚ) : Prop := (mulSupport fun v => symbol v a b).Finite ∧ ∏ᶠ v, symbol v a b = 1

lemma Good.swap {a b : ℚ} (h : Good a b) : Good b a := by
  unfold Good at *; simpa only [symbolSwap _ b a] using h

lemma Good.mul {a a' b : ℚ} (ha : a ≠ 0) (ha' : a' ≠ 0) (hb : b ≠ 0) (h : Good a b) (h' : Good a' b) :
    Good (a*a') b := by
  unfold Good
  simp only [symbolMul _ ha ha' hb]
  exact ⟨(h.1.union h'.1).subset (mulSupport_mul _ _),by rw [finprod_mul_distrib h.1 h'.1,h.2,h'.2,one_mul]⟩

lemma Good.inv {a b : ℚ} (ha : a ≠ 0) (h : Good a b) : Good a⁻¹ b := by
  have e (v : Place) : symbol v a⁻¹ b = symbol v a b := by
    have n : (a : v.Completion) ≠ 0 := Rat.cast_ne_zero.mpr ha
    unfold symbol
    rw [Rat.cast_inv,show (a : v.Completion)⁻¹ = a*((a : v.Completion)⁻¹)^2 by field_simp]
    exact sqLeft _ _ (inv_ne_zero n)
  unfold Good at *; simpa only [e] using h

/-- Every rational number different from `0` is a product of `-1`, primes and their inverses. -/
lemma generate {P : ℚ → Prop} (one : P 1) (neg : P (-1)) (prime : ∀ p : ℕ, p.Prime → P p)
    (mul : ∀ a b : ℚ, a ≠ 0 → b ≠ 0 → P a → P b → P (a*b)) (inv : ∀ a : ℚ, a ≠ 0 → P a → P a⁻¹)
    (a : ℚ) (ha : a ≠ 0) : P a := by
  have nat (n : ℕ) : n ≠ 0 → P n := by
    induction n using induction_on_primes with
    | zero => simp
    | one => simpa using one
    | prime_mul p n hp ih =>
      intro h
      have hn : n ≠ 0 := by rintro rfl; simp at h
      rw [Nat.cast_mul]
      exact mul _ _ (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hn) (prime p hp) (ih hn)
  have int (n : ℤ) (h : n ≠ 0) : P n := by
    obtain ⟨m,rfl | rfl⟩ := n.eq_nat_or_neg
    · exact_mod_cast nat m (by simpa using h)
    · have hm : m ≠ 0 := by simpa using h
      have := mul (-1) m (by norm_num) (by exact_mod_cast hm) neg (nat m hm)
      simpa using this
  have hd : ((a.den : ℕ) : ℚ) ≠ 0 := by exact_mod_cast a.den_ne_zero
  have hn : ((a.num : ℤ) : ℚ) ≠ 0 := by exact_mod_cast Rat.num_ne_zero.mpr ha
  rw [← Rat.num_div_den a,div_eq_mul_inv]
  exact mul _ _ hn (inv_ne_zero hd) (int _ (Rat.num_ne_zero.mpr ha)) (inv _ hd (nat _ a.den_ne_zero))

open Classical in
/-- A finite set of places that contains all symbols different from one. -/
lemma covers {a b : ℚ} (S : Finset Place) (h : ∀ v ∉ S, symbol v a b = 1) :
    (mulSupport fun v => symbol v a b).Finite ∧ ∏ᶠ v, symbol v a b = ∏ v ∈ S, symbol v a b := by
  have sub : (mulSupport fun v => symbol v a b) ⊆ (S : Set Place) := by
    intro v hv; by_contra n; exact hv (h v n)
  exact ⟨S.finite_toSet.subset sub,finprod_eq_prod_of_mulSupport_subset _ sub⟩

section Pairs
/-- The place two. -/
abbrev two : Nat.Primes := ⟨2,Nat.prime_two⟩

lemma ne_two (p : Nat.Primes) (h : (p : ℕ) ≠ 2) : p ≠ two := fun e => h (congrArg Subtype.val e)

lemma normOne (l p : Nat.Primes) (h : l ≠ p) : ‖(((p : ℕ) : ℚ) : ℚ_[l])‖ = 1 := by
  rw [Rat.cast_natCast,Padic.norm_natCast_eq_one_iff]
  exact (Nat.coprime_primes l.2 p.2).mpr fun e => h (Subtype.ext e)

lemma normNeg (l : Nat.Primes) : ‖((-1 : ℚ) : ℚ_[l])‖ = 1 := by simp

lemma legUnit {p : ℕ} [Fact p.Prime] {n : ℤ} (h : ‖((n : ℚ) : ℚ_[p])‖ = 1) : IsUnit (n : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff,← PadicInt.norm_coe]; simpa using h

/-- The symbol `(p,n)` at `p` is the Legendre symbol. -/
lemma atPrime (p : Nat.Primes) (h : (p : ℕ) ≠ 2) {n : ℤ} (hn : ‖((n : ℚ) : ℚ_[p])‖ = 1) :
    ((symbol (.prime p) ((p : ℕ) : ℚ) n : ℤˣ) : ℤ) = legendreSym p n := by
  have e := primeUnit h (legUnit hn)
  rw [symbol_prime,Rat.cast_natCast,Rat.cast_intCast,show ((n : ℤ) : ℚ_[p]) = ((n : ℤ_[p]) : ℚ_[p]) by simp,e,
    leg_char (legUnit hn),legendreSym,map_intCast]

lemma atTwo {m n : ℤ} (hm : ‖((m : ℚ) : ℚ_[2])‖ = 1) (hn : ‖((n : ℚ) : ℚ_[2])‖ = 1) :
    symbol (.prime two) m n = (-1)^(eps m*eps n) := by
  have e := unitUnit (legUnit hm) (legUnit hn)
  change hilb ((m : ℚ) : ℚ_[2]) ((n : ℚ) : ℚ_[2]) = _
  rw [Rat.cast_intCast,Rat.cast_intCast]
  simpa using e

lemma twoAtTwo {n : ℤ} (hn : ‖((n : ℚ) : ℚ_[2])‖ = 1) : symbol (.prime two) 2 n = (-1)^omega n := by
  have e := twoUnit (legUnit hn)
  change hilb ((2 : ℚ) : ℚ_[2]) ((n : ℚ) : ℚ_[2]) = _
  rw [Rat.cast_intCast]
  simpa using e

lemma remainder (n : ℕ) : r (n : ℤ_[2]) = ((n % 8 : ℕ) : ZMod 8) := by
  rw [r,map_natCast]; exact (ZMod.natCast_mod n 8).symm

lemma signEps {p : ℕ} (h : p % 2 = 1) : (-1 : ℤˣ)^eps (p : ℤ_[2]) = (-1)^((p-1)/2) := by
  rw [epsVal,remainder]
  have c : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases c with c | c | c | c <;> rw [c]
  · rw [show (p-1)/2 = 2*(2*(p/8)) by omega,pow_mul,Int.units_sq,one_pow]; decide
  · rw [show (p-1)/2 = 2*(2*(p/8))+1 by omega,pow_succ,pow_mul]; simp; decide
  · rw [show (p-1)/2 = 2*(2*(p/8)+1) by omega,pow_mul,Int.units_sq,one_pow]; decide
  · rw [show (p-1)/2 = 2*(2*(p/8)+1)+1 by omega,pow_succ,pow_mul]; simp; decide

lemma signOmega {p : ℕ} (h : p % 2 = 1) : (-1 : ℤˣ)^omega (p : ℤ_[2]) = (-1)^((p^2-1)/8) := by
  rw [omegaVal,remainder]
  obtain ⟨k,c,hk,hc⟩ : ∃ k c : ℕ, p = 8*k+c ∧ (c = 1 ∨ c = 3 ∨ c = 5 ∨ c = 7) := ⟨p/8,p%8,by omega,by omega⟩
  rcases hc with rfl | rfl | rfl | rfl <;> subst hk
  · rw [show ((8*k+1)^2-1)/8 = 2*(4*k^2+k) by ring_nf; omega,pow_mul,show (8*k+1)%8 = 1 by omega,Int.units_sq,one_pow]; decide
  · rw [show ((8*k+3)^2-1)/8 = 2*(4*k^2+3*k)+1 by ring_nf; omega,pow_succ,pow_mul,show (8*k+3)%8 = 3 by omega]; simp; decide
  · rw [show ((8*k+5)^2-1)/8 = 2*(4*k^2+5*k+1)+1 by ring_nf; omega,pow_succ,pow_mul,show (8*k+5)%8 = 5 by omega]; simp; decide
  · rw [show ((8*k+7)^2-1)/8 = 2*(4*k^2+7*k+3) by ring_nf; omega,pow_mul,show (8*k+7)%8 = 7 by omega,Int.units_sq,one_pow]; decide

variable (p q : Nat.Primes)

lemma oddOf {p : Nat.Primes} (h : (p : ℕ) ≠ 2) : (p : ℕ) % 2 = 1 := p.2.eq_two_or_odd.resolve_left h

/-- The pair `(-1,p)`: the symbols that can differ from one are those at `p` and `2`. -/
lemma pairNeg (h : (p : ℕ) ≠ 2) :
    (mulSupport fun v => symbol v (-1) ((p : ℕ) : ℚ)).Finite ∧
    ((∏ᶠ v, symbol v (-1) ((p : ℕ) : ℚ) : ℤˣ) : ℤ) = legendreSym p (-1) * (-1)^(((p : ℕ)-1)/2) := by
  classical
  obtain ⟨f,e⟩ := covers (a := -1) (b := ((p : ℕ) : ℚ)) {.prime p,.prime two} (by
    intro v hv
    cases v with
    | infinite => rw [symbolSwap]; exact symbolInfinite _ (by exact_mod_cast p.2.pos)
    | prime l =>
      simp only [Finset.mem_insert,Finset.mem_singleton,Place.prime.injEq,not_or] at hv
      exact unitPlace l (fun e => hv.2 (Subtype.ext e)) (normNeg l) (normOne l p hv.1))
  refine ⟨f,?_⟩
  rw [e,Finset.prod_pair (by simpa using ne_two p h),Units.val_mul]
  congr 1
  · rw [symbolSwap]; exact_mod_cast atPrime p h (n := -1) (by simp)
  · have t := atTwo (m := -1) (n := (p : ℕ)) (by simp) (by exact_mod_cast normOne two p (ne_two p h).symm)
    have s : eps ((-1 : ℤ) : ℤ_[2]) = 1 := by
      rw [epsVal,show r ((-1 : ℤ) : ℤ_[2]) = 7 by rw [r,map_intCast]; decide]; decide
    rw [s,one_mul] at t
    have t' := t.trans (by exact_mod_cast signEps (oddOf h))
    push_cast at t'
    rw [t']; simp

/-- The pair `(2,p)`. -/
lemma pairTwo (h : (p : ℕ) ≠ 2) :
    (mulSupport fun v => symbol v 2 ((p : ℕ) : ℚ)).Finite ∧
    ((∏ᶠ v, symbol v 2 ((p : ℕ) : ℚ) : ℤˣ) : ℤ) = legendreSym p 2 * (-1)^(((p : ℕ)^2-1)/8) := by
  classical
  obtain ⟨f,e⟩ := covers (a := 2) (b := ((p : ℕ) : ℚ)) {.prime p,.prime two} (by
    intro v hv
    cases v with
    | infinite => exact symbolInfinite _ (by norm_num)
    | prime l =>
      simp only [Finset.mem_insert,Finset.mem_singleton,Place.prime.injEq,not_or] at hv
      exact unitPlace l (fun e => hv.2 (Subtype.ext e)) (by exact_mod_cast normOne l two hv.2) (normOne l p hv.1))
  refine ⟨f,?_⟩
  rw [e,Finset.prod_pair (by simpa using ne_two p h),Units.val_mul]
  congr 1
  · rw [symbolSwap]; exact_mod_cast atPrime p h (n := 2) (by exact_mod_cast normOne p two (ne_two p h))
  · have t := twoAtTwo (n := (p : ℕ)) (by exact_mod_cast normOne two p (ne_two p h).symm)
    have t' := t.trans (by exact_mod_cast signOmega (oddOf h))
    push_cast at t'
    rw [t']; simp

/-- The pair `(p,q)` of different odd primes. -/
lemma pairOdd (hp : (p : ℕ) ≠ 2) (hq : (q : ℕ) ≠ 2) (ne : p ≠ q) :
    (mulSupport fun v => symbol v ((p : ℕ) : ℚ) ((q : ℕ) : ℚ)).Finite ∧
    ((∏ᶠ v, symbol v ((p : ℕ) : ℚ) ((q : ℕ) : ℚ) : ℤˣ) : ℤ) =
      legendreSym p (q : ℕ) * (legendreSym q (p : ℕ) * (-1)^(((p : ℕ)-1)/2*(((q : ℕ)-1)/2))) := by
  classical
  obtain ⟨f,e⟩ := covers (a := ((p : ℕ) : ℚ)) (b := ((q : ℕ) : ℚ)) {.prime p,.prime q,.prime two} (by
    intro v hv
    cases v with
    | infinite => exact symbolInfinite _ (by exact_mod_cast p.2.pos)
    | prime l =>
      simp only [Finset.mem_insert,Finset.mem_singleton,Place.prime.injEq,not_or] at hv
      exact unitPlace l (fun e => hv.2.2 (Subtype.ext e)) (normOne l p hv.1) (normOne l q hv.2.1))
  refine ⟨f,?_⟩
  rw [e,Finset.prod_insert (by simpa using ⟨ne,ne_two p hp⟩),Finset.prod_pair (by simpa using ne_two q hq),
    Units.val_mul,Units.val_mul]
  congr 2
  · exact_mod_cast atPrime p hp (n := (q : ℕ)) (by exact_mod_cast normOne p q ne)
  · rw [symbolSwap]; exact_mod_cast atPrime q hq (n := (p : ℕ)) (by exact_mod_cast normOne q p ne.symm)
  · have t := atTwo (m := (p : ℕ)) (n := (q : ℕ)) (by exact_mod_cast normOne two p (ne_two p hp).symm)
      (by exact_mod_cast normOne two q (ne_two q hq).symm)
    have s : (-1 : ℤˣ)^(eps ((p : ℕ) : ℤ_[2])*eps ((q : ℕ) : ℤ_[2])) = (-1)^(((p : ℕ)-1)/2*(((q : ℕ)-1)/2)) := by
      rw [zpow_mul,signEps (oddOf hp),← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,signEps (oddOf hq),
        zpow_natCast,← pow_mul,mul_comm]
    have t' := t.trans (by exact_mod_cast s)
    push_cast at t'
    rw [t']; simp

end Pairs

/-- `(-1,-1)`: the symbols at `∞` and `2` are `-1`, and the others are `1`. -/
lemma negNeg : Good (-1) (-1) := by
  classical
  obtain ⟨f,e⟩ := covers (a := -1) (b := -1) {.infinite,.prime two} (by
    intro v hv
    cases v with
    | infinite => simp at hv
    | prime l =>
      simp only [Finset.mem_insert,Finset.mem_singleton,Place.prime.injEq,not_or] at hv
      exact unitPlace l (fun e => hv.2 (Subtype.ext e)) (normNeg l) (normNeg l))
  refine ⟨f,?_⟩
  rw [e,Finset.prod_pair (by simp)]
  have i : symbol .infinite (-1) (-1) = -1 := (real ((-1 : ℚ) : ℝ) ((-1 : ℚ) : ℝ)).mpr (by norm_num)
  have s : eps ((-1 : ℤ) : ℤ_[2]) = 1 := by
    rw [epsVal,show r ((-1 : ℤ) : ℤ_[2]) = 7 by rw [r,map_intCast]; decide]; decide
  have t := atTwo (m := -1) (n := -1) (by simp) (by simp)
  rw [s] at t
  push_cast at t
  rw [i,t]; decide

/-- `(-1,2)`: all symbols are `1`, since `1 = -1+2`. -/
lemma negTwo : Good (-1) 2 := by
  have h (v : Place) : symbol v (-1) 2 = 1 := hilb_one.mpr ⟨1,1,1,by simp,by push_cast; norm_num⟩
  unfold Good; simp [h]

/-- Step 2 with the known laws: the pairs of `-1` and primes. -/
lemma negPrime (p : Nat.Primes) : Good (-1) ((p : ℕ) : ℚ) := by
  by_cases h : (p : ℕ) = 2
  · rw [h]; exact_mod_cast negTwo
  obtain ⟨f,e⟩ := pairNeg p h
  refine ⟨f,Units.ext ?_⟩
  rw [e,legendreSym.at_neg_one h,ZMod.χ₄_eq_neg_one_pow (oddOf h),show ((p : ℕ)-1)/2 = (p : ℕ)/2 by
    have := oddOf h; omega,← mul_pow]
  simp

/-- The rule for two in the form of the statement. -/
lemma ruleTwo (p : Nat.Primes) (h : (p : ℕ) ≠ 2) : legendreSym p 2 = (-1)^(((p : ℕ)^2-1)/8) := by
  have s : (((-1 : ℤˣ)^omega ((p : ℕ) : ℤ_[2]) : ℤˣ) : ℤ) = (-1)^(((p : ℕ)^2-1)/8) := by
    rw [signOmega (oddOf h)]; simp
  rw [← s,legendreSym.at_two h,ZMod.χ₈_nat_eq_if_mod_eight,ite_eq_right (by have := oddOf h; omega),omegaVal,remainder]
  have c : (p : ℕ) % 8 = 1 ∨ (p : ℕ) % 8 = 3 ∨ (p : ℕ) % 8 = 5 ∨ (p : ℕ) % 8 = 7 := by have := oddOf h; omega
  rcases c with c | c | c | c <;> rw [c] <;> decide

lemma twoPrime (p : Nat.Primes) (h : (p : ℕ) ≠ 2) : Good 2 ((p : ℕ) : ℚ) := by
  obtain ⟨f,e⟩ := pairTwo p h
  refine ⟨f,Units.ext ?_⟩
  rw [e,ruleTwo p h,← mul_pow]; simp

lemma primePrime (p q : Nat.Primes) (ne : p ≠ q) : Good ((p : ℕ) : ℚ) ((q : ℕ) : ℚ) := by
  by_cases hp : (p : ℕ) = 2
  · rw [hp]; exact_mod_cast twoPrime q fun h => ne (Subtype.ext (hp.trans h.symm))
  by_cases hq : (q : ℕ) = 2
  · rw [hq]; exact_mod_cast (twoPrime p hp).swap
  obtain ⟨f,e⟩ := pairOdd p q hp hq ne
  refine ⟨f,Units.ext ?_⟩
  have l := legendreSym.quadratic_reciprocity hp hq fun h => ne (Subtype.ext h)
  rw [e,← mul_assoc,mul_comm (legendreSym p _),l,show ((p : ℕ)-1)/2 = (p : ℕ)/2 by have := oddOf hp; omega,
    show ((q : ℕ)-1)/2 = (q : ℕ)/2 by have := oddOf hq; omega,← mul_pow]
  simp

/-- `(p,p) = (p,-1)`. -/
lemma primeSelf (p : Nat.Primes) : Good ((p : ℕ) : ℚ) ((p : ℕ) : ℚ) := by
  have n : ((p : ℕ) : ℚ) ≠ 0 := by exact_mod_cast p.2.ne_zero
  have e (v : Place) : symbol v ((p : ℕ) : ℚ) ((p : ℕ) : ℚ) = symbol v ((p : ℕ) : ℚ) (-1) := by
    have n' : (((p : ℕ) : ℚ) : v.Completion) ≠ 0 := Rat.cast_ne_zero.mpr n
    unfold symbol
    rw [twist n',show -((((p : ℕ) : ℚ) : v.Completion)*((p : ℕ) : ℚ)) = ((-1 : ℚ) : v.Completion)*(((p : ℕ) : ℚ) : v.Completion)^2 by
      push_cast; ring,sqRight _ _ n']
  unfold Good; simp only [e]
  exact (negPrime p).swap

lemma goodOne (b : ℚ) : Good 1 b := by
  have h (v : Place) : symbol v 1 b = 1 := ofSquareLeft _ ⟨1,by simp⟩
  unfold Good; simp [h]

/-- Step 1: it is enough to look at `-1` and primes. -/
theorem good (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) : Good a b := by
  refine generate (P := fun a => Good a b) (goodOne b) ?_ ?_ (fun _ _ h k => Good.mul h k hb) (fun _ h => Good.inv h) a ha
  · refine Good.swap (generate (P := fun b => Good b (-1)) (goodOne _) negNeg (fun p hp => (negPrime ⟨p,hp⟩).swap)
      (fun _ _ h k => Good.mul h k (by norm_num)) (fun _ h => Good.inv h) b hb)
  · intro p hp
    refine Good.swap (generate (P := fun b => Good b p) (goodOne _) (negPrime ⟨p,hp⟩) ?_
      (fun _ _ h k => Good.mul h k (by exact_mod_cast hp.ne_zero)) (fun _ h => Good.inv h) b hb)
    intro q hq
    by_cases e : q = p
    · subst e; exact primeSelf ⟨q,hq⟩
    · exact primePrime ⟨q,hq⟩ ⟨p,hp⟩ fun h => e (congrArg Subtype.val h)

lemma signSelf (n : ℕ) : ((-1 : ℤ)^n)*(-1)^n = 1 := by rw [← mul_pow]; simp

/-- The product formula implies the laws. Only the local computations `pairOdd`, `pairNeg` and `pairTwo` are used. -/
theorem converse (h : ∀ a b : ℚ, a ≠ 0 → b ≠ 0 → ∏ᶠ v, symbol v a b = 1) :
    (∀ p q : Nat.Primes, (p : ℕ) ≠ 2 → (q : ℕ) ≠ 2 → p ≠ q →
      legendreSym q (p : ℕ) * legendreSym p (q : ℕ) = (-1)^(((p : ℕ)-1)/2*(((q : ℕ)-1)/2))) ∧
    ∀ p : Nat.Primes, (p : ℕ) ≠ 2 → legendreSym p (-1) = (-1)^(((p : ℕ)-1)/2) ∧
      legendreSym p 2 = (-1)^(((p : ℕ)^2-1)/8) := by
  have cancel {x : ℤ} {n : ℕ} (e : 1 = x*(-1)^n) : x = (-1)^n := by
    linear_combination -(-1)^n*e-x*signSelf n
  have n (p : Nat.Primes) : ((p : ℕ) : ℚ) ≠ 0 := by exact_mod_cast p.2.ne_zero
  refine ⟨fun p q hp hq ne => cancel ?_,fun p hp => ⟨cancel ?_,cancel ?_⟩⟩
  · have e := (pairOdd p q hp hq ne).2
    rw [h _ _ (n p) (n q)] at e
    rw [mul_comm (legendreSym q _),mul_assoc]; exact e
  · have e := (pairNeg p hp).2
    rwa [h _ _ (by norm_num) (n p)] at e
  · have e := (pairTwo p hp).2
    rwa [h _ _ (by norm_num) (n p)] at e

/-- nt.quadratic.product.proof: all but finitely many symbols are one, the product of all symbols is one, and
conversely the product formula implies the law of quadratic reciprocity and its two additions. -/
theorem product :
    (∀ a b : ℚ, a ≠ 0 → b ≠ 0 → {v | symbol v a b ≠ 1}.Finite ∧ ∏ᶠ v, symbol v a b = 1) ∧
    ((∀ a b : ℚ, a ≠ 0 → b ≠ 0 → ∏ᶠ v, symbol v a b = 1) →
      (∀ p q : Nat.Primes, (p : ℕ) ≠ 2 → (q : ℕ) ≠ 2 → p ≠ q →
        legendreSym q (p : ℕ) * legendreSym p (q : ℕ) = (-1)^(((p : ℕ)-1)/2*(((q : ℕ)-1)/2))) ∧
      ∀ p : Nat.Primes, (p : ℕ) ≠ 2 → legendreSym p (-1) = (-1)^(((p : ℕ)-1)/2) ∧
        legendreSym p 2 = (-1)^(((p : ℕ)^2-1)/8)) :=
  ⟨good,converse⟩

end Arche.Lessons.QuadraticForms.Product
