import Mathlib
import Arche.Lessons.Places.Shared
import Arche.Lessons.QuadraticForms.Product

/-! x.nt.places.one-place.solution: `x² + y² = 3z²` fails exactly at `2` and `3`, `x² + y² + z² = 7w²` fails
only at `2`, and no equation `z² = ax² + by²` fails only at `3`. -/

namespace Arche.Lessons.Places.OnePlace
open PadicInt Places.Shared QuadraticForms QuadraticForms.Shared Arche.Lessons.Padic

/-- The first equation has a solution that is not zero. -/
def First (K : Type*) [Field K] : Prop := ∃ x y z : K, (x,y,z) ≠ (0,0,0) ∧ x^2+y^2 = 3*z^2

/-- The second equation has a solution that is not zero. -/
def Second (K : Type*) [Field K] : Prop := ∃ x y z w : K, (x,y,z,w) ≠ (0,0,0,0) ∧ x^2+y^2+z^2 = 7*w^2

section Padic
variable {p : ℕ} [hp : Fact p.Prime]

/-- Finitely many numbers that are not all zero can be multiplied by some `t` such that they lie in `ℤ_p` and not
all are divisible by `p`. -/
lemma primitiveMultiple {n : ℕ} {v : Fin n → ℚ_[p]} (ne : v ≠ 0) :
    ∃ (t : ℚ_[p]) (w : Fin n → ℤ_[p]), (∀ i, (w i : ℚ_[p]) = t*v i) ∧ ∃ i, toZMod (w i) ≠ 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  have : Nonempty (Fin n) := ⟨j⟩
  obtain ⟨i,hi⟩ := Finite.exists_max (fun i => ‖v i‖)
  have pos : v i ≠ 0 := norm_pos_iff.mp ((norm_pos_iff.mpr hj).trans_le (hi j))
  have int (l) : ‖(v i)⁻¹*v l‖ ≤ 1 := by
    rw [norm_mul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr pos),mul_one]; exact hi l
  refine ⟨(v i)⁻¹,fun l => ⟨_,int l⟩,fun l => rfl,i,(Squares.unitRed _).mp (PadicInt.isUnit_iff.mpr ?_)⟩
  change ‖(v i)⁻¹*v i‖ = 1
  rw [inv_mul_cancel₀ pos,norm_one]

lemma divisible {x : ℤ_[p]} (h : toZMod x = 0) : ∃ y, x = p*y := (Hensel.red x).mp h

lemma firstIntegral (h : First ℚ_[p]) : ∃ x y z : ℤ_[p], x^2+y^2 = 3*z^2 ∧
    ¬ (toZMod x = 0 ∧ toZMod y = 0 ∧ toZMod z = 0) := by
  obtain ⟨x,y,z,ne,e⟩ := h
  obtain ⟨t,w,hw,i,hi⟩ := primitiveMultiple (v := ![x,y,z]) (fun k => ne (by
    rw [show x = 0 from congrFun k 0,show y = 0 from congrFun k 1,show z = 0 from congrFun k 2]))
  refine ⟨w 0,w 1,w 2,?_,?_⟩
  · apply PadicInt.coe_inj.mp
    push_cast
    rw [hw 0,hw 1,hw 2]
    change (t*x)^2+(t*y)^2 = 3*(t*z)^2
    linear_combination t^2*e
  · rintro ⟨h0,h1,h2⟩
    fin_cases i
    · exact hi h0
    · exact hi h1
    · exact hi h2

/-- Step 1. In `ℚ_3`: squares modulo `3` are `0` and `1`. -/
theorem firstThree : ¬ First ℚ_[3] := by
  intro h
  obtain ⟨x,y,z,e,n⟩ := firstIntegral h
  have m := congrArg toZMod e
  simp only [map_add,map_mul,map_pow,map_ofNat] at m
  obtain ⟨x0,y0⟩ := (by decide : ∀ x y z : ZMod 3, x^2+y^2 = 3*z^2 → x = 0 ∧ y = 0) _ _ _ m
  obtain ⟨a,rfl⟩ := divisible x0
  obtain ⟨b,rfl⟩ := divisible y0
  push_cast at e
  have k : z^2 = 3*(a^2+b^2) := by
    refine mul_left_cancel₀ (show (3 : ℤ_[3]) ≠ 0 by norm_num) ?_
    linear_combination -e
  have k' := congrArg toZMod k
  simp only [map_add,map_mul,map_pow,map_ofNat] at k'
  exact n ⟨x0,y0,(by decide : ∀ z c : ZMod 3, z^2 = 3*c → z = 0) _ _ k'⟩

/-- An element of `ℤ_2` is even if its remainder modulo `2ⁿ⁺¹` is. -/
lemma evenOf {n : ℕ} {x : ℤ_[2]} (h : ZMod.castHom (dvd_pow_self 2 n.succ_ne_zero) (ZMod 2) (toZModPow (n+1) x) = 0) :
    toZMod x = 0 := by
  obtain ⟨k,hk⟩ : ∃ k : ℕ, toZModPow (n+1) x = (k : ZMod (2^(n+1))) := ⟨_,(ZMod.natCast_zmod_val _).symm⟩
  rw [hk,map_natCast] at h
  have d : (2 : ℤ_[2])^(n+1) ∣ x-k := by
    have := (Hensel.modPow (p := 2) (n+1) x k).mp (by rw [hk,map_natCast])
    exact_mod_cast this
  have d' : ((2 : ℕ) : ℤ_[2]) ∣ x-k := by exact_mod_cast (dvd_pow_self _ n.succ_ne_zero).trans d
  rw [(Hensel.residue x k).mpr d',map_natCast,h]

/-- Step 1. In `ℚ_2`: `x² + y² + z² ≡ 0` modulo `4`. -/
theorem firstTwo : ¬ First ℚ_[2] := by
  intro h
  obtain ⟨x,y,z,e,n⟩ := firstIntegral h
  have m := congrArg (toZModPow 2) e
  simp only [map_add,map_mul,map_pow,map_ofNat] at m
  obtain ⟨x0,y0,z0⟩ := (by decide : ∀ x y z : ZMod (2^2), x^2+y^2 = 3*z^2 →
    ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero 1)) (ZMod 2) x = 0 ∧
    ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero 1)) (ZMod 2) y = 0 ∧
    ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero 1)) (ZMod 2) z = 0) _ _ _ m
  exact n ⟨evenOf x0,evenOf y0,evenOf z0⟩

/-- For odd `p` and `c` not zero modulo `p` there are `x`, `y` in `ℤ_p`, not both zero, with `x² + y² = c`. -/
lemma sumTwoSquares (h : p ≠ 2) (c : ℤ_[p]) (hc : toZMod c ≠ 0) : ∃ x y : ℤ_[p], x^2+y^2 = c := by
  have t := twoNe h
  obtain ⟨x,y,e⟩ := commonValue h (toZMod c) (d := -1) (neg_ne_zero.mpr one_ne_zero)
  obtain ⟨a,ha⟩ : ∃ a : ℤ_[p], toZMod a = x := ⟨x.val,by simp⟩
  obtain ⟨b,hb⟩ : ∃ b : ℤ_[p], toZMod b = y := ⟨y.val,by simp⟩
  by_cases x0 : x = 0
  · have y0 : y ≠ 0 := by
      rintro rfl; rw [x0] at e; exact hc (by simpa using e.symm)
    obtain ⟨r,hr,-⟩ := liftRoot 2 1 (c-a^2) b (by
      simp only [map_mul,map_sub,map_pow,map_one,ha,hb]; linear_combination e) (by simp [t,hb,y0])
    exact ⟨a,r,by linear_combination hr⟩
  · obtain ⟨r,hr,-⟩ := liftRoot 2 1 (c-b^2) a (by
      simp only [map_mul,map_sub,map_pow,map_one,ha,hb]; linear_combination e) (by simp [t,ha,x0])
    exact ⟨r,b,by linear_combination hr⟩

/-- Step 1, `p ≥ 5`. -/
theorem firstOther (h2 : p ≠ 2) (h3 : p ≠ 3) : First ℚ_[p] := by
  have r3 : toZMod (3 : ℤ_[p]) ≠ 0 := by
    have := natZero (p := p) (n := 3) fun q hq d => by
      rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp d]; exact h3
    rw [map_ofNat]; exact_mod_cast this
  obtain ⟨x,y,e⟩ := sumTwoSquares h2 3 r3
  exact ⟨x,y,1,by simp,by rw [one_pow,mul_one]; exact_mod_cast congrArg ((↑) : ℤ_[p] → ℚ_[p]) e⟩

/-- Step 2. In `ℚ_2`: four squares with a sum that is `0` modulo `8` are all even. -/
theorem secondTwo : ¬ Second ℚ_[2] := by
  rintro ⟨x,y,z,w,ne,e⟩
  obtain ⟨t,v,hv,i,hi⟩ := primitiveMultiple (v := ![x,y,z,w]) (fun k => ne (by
    rw [show x = 0 from congrFun k 0,show y = 0 from congrFun k 1,show z = 0 from congrFun k 2,
      show w = 0 from congrFun k 3]))
  have e' : v 0^2+v 1^2+v 2^2 = 7*v 3^2 := by
    apply PadicInt.coe_inj.mp
    push_cast
    rw [hv 0,hv 1,hv 2,hv 3]
    change (t*x)^2+(t*y)^2+(t*z)^2 = 7*(t*w)^2
    linear_combination t^2*e
  have m := congrArg (toZModPow 3) e'
  simp only [map_add,map_mul,map_pow,map_ofNat] at m
  -- a square modulo `8` is `0`, `1` or `4`, and `1` exactly for odd numbers
  let o : ZMod (2^3) → ZMod 2 := ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero 2)) (ZMod 2)
  have sq : ∀ a : ZMod (2^3), (o a = 0 ∧ (a^2 = 0 ∨ a^2 = 4)) ∨ (o a ≠ 0 ∧ a^2 = 1) := by decide
  -- if one is odd, then the number of odd ones is `4`, and the sum is `4`
  have all : ∀ a b c d : ZMod (2^3), a^2+b^2+c^2 = 7*d^2 → o a = 0 ∧ o b = 0 ∧ o c = 0 ∧ o d = 0 := by
    intro a b c d s
    rcases sq a with ⟨a0,a1 | a1⟩ | ⟨a0,a1⟩ <;> rcases sq b with ⟨b0,b1 | b1⟩ | ⟨b0,b1⟩ <;>
      rcases sq c with ⟨c0,c1 | c1⟩ | ⟨c0,c1⟩ <;> rcases sq d with ⟨d0,d1 | d1⟩ | ⟨d0,d1⟩ <;>
      first
      | exact ⟨a0,b0,c0,d0⟩
      | (rw [a1,b1,c1,d1] at s; exact absurd s (by decide))
  obtain ⟨h0,h1,h2,h3⟩ := all _ _ _ _ m
  fin_cases i
  · exact hi (evenOf h0)
  · exact hi (evenOf h1)
  · exact hi (evenOf h2)
  · exact hi (evenOf h3)

/-- Step 3. For odd `p` there is a solution with `z = 1` and `w = 0`. -/
theorem secondOdd (h : p ≠ 2) : Second ℚ_[p] := by
  obtain ⟨x,y,e⟩ := sumTwoSquares h (-1) (by simp)
  refine ⟨x,y,1,0,by simp,?_⟩
  have e' : (x : ℚ_[p])^2+(y : ℚ_[p])^2 = -1 := by exact_mod_cast congrArg ((↑) : ℤ_[p] → ℚ_[p]) e
  rw [e']; norm_num

end Padic

lemma firstReal : First ℝ :=
  ⟨Real.sqrt 3,0,1,by simp,by rw [Real.sq_sqrt (by norm_num)]; norm_num⟩

lemma secondReal : Second ℝ :=
  ⟨Real.sqrt 7,0,0,1,by simp,by rw [Real.sq_sqrt (by norm_num)]; norm_num⟩

/-- The place three. -/
abbrev three : Nat.Primes := ⟨3,Nat.prime_three⟩

/-- Part (a), step 1. -/
theorem first (v : Place) : ¬ First v.Completion ↔ v = .prime Product.two ∨ v = .prime three := by
  cases v with
  | infinite =>
    simp only [reduceCtorEq,or_self,iff_false,not_not]
    exact firstReal
  | prime p =>
    rw [Place.prime.injEq,Place.prime.injEq]
    constructor
    · intro h
      by_contra! n
      exact h (firstOther (p := p) (fun e => n.1 (Subtype.ext e)) (fun e => n.2 (Subtype.ext e)))
    · rintro (rfl | rfl)
      · exact firstTwo
      · exact firstThree

/-- Part (b), steps 2 and 3. -/
theorem second (v : Place) : ¬ Second v.Completion ↔ v = .prime Product.two := by
  cases v with
  | infinite =>
    simp only [reduceCtorEq,iff_false,not_not]
    exact secondReal
  | prime p =>
    rw [Place.prime.injEq]
    constructor
    · intro h
      by_contra n
      exact h (secondOdd (p := p) fun e => n (Subtype.ext e))
    · rintro rfl
      exact secondTwo

/-- Part (c), step 4: the product of the symbols is one, so exactly one of them cannot be `-1`. -/
theorem third : ¬ ∃ a b : ℚ, a ≠ 0 ∧ b ≠ 0 ∧
    ∀ v : Place, ¬ Solvable (a : v.Completion) b ↔ v = .prime three := by
  rintro ⟨a,b,ha,hb,h⟩
  have e := (Product.product.1 a b ha hb).2
  have at3 : symbol (.prime three) a b = -1 := hilb_neg.mpr ((h _).mpr rfl)
  rw [finprod_eq_single (fun v => symbol v a b) (Place.prime three) fun v hv =>
    hilb_one.mpr (not_not.mp fun n => hv ((h v).mp n)),at3] at e
  exact absurd e (by decide)

/-- x.nt.places.one-place.solution -/
theorem solution :
    (∀ v : Place, (¬ ∃ x y z : v.Completion, (x,y,z) ≠ (0,0,0) ∧ x^2+y^2 = 3*z^2) ↔
      v = .prime Product.two ∨ v = .prime three) ∧
    (∀ v : Place, (¬ ∃ x y z w : v.Completion, (x,y,z,w) ≠ (0,0,0,0) ∧ x^2+y^2+z^2 = 7*w^2) ↔
      v = .prime Product.two) ∧
    ¬ ∃ a b : ℚ, a ≠ 0 ∧ b ≠ 0 ∧
      ∀ v : Place, (¬ ∃ x y z : v.Completion, (x,y,z) ≠ (0,0,0) ∧ z^2 = a*x^2+b*y^2) ↔ v = .prime three :=
  ⟨first,second,third⟩

end Arche.Lessons.Places.OnePlace
