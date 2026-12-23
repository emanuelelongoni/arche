import Mathlib
import Arche.Lessons.QuadraticForms.OddPrimes

/-! nt.quadratic.formulas.proof, step 3: the Hilbert symbol for the prime two. -/

namespace Arche.Lessons.QuadraticForms.TwoAdic
open Shared PadicInt Padic.Squares OddPrimes

/-- The remainder modulo eight. -/
noncomputable abbrev r (u : ℤ_[2]) : ZMod 8 := toZModPow 3 u

open Classical in
/-- `ε(u) = 0` for `u ≡ 1 (mod 4)` and `1` otherwise. -/
noncomputable def eps (u : ℤ_[2]) : ℤ := if (4 : ℤ_[2]) ∣ u-1 then 0 else 1

open Classical in
/-- `ω(u) = 0` for `u ≡ ±1 (mod 8)` and `1` otherwise. -/
noncomputable def omega (u : ℤ_[2]) : ℤ := if (8 : ℤ_[2]) ∣ u-1 ∨ (8 : ℤ_[2]) ∣ u+1 then 0 else 1

lemma coeTwo : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := rfl
lemma coeFour : ((4 : ℤ_[2]) : ℚ_[2]) = 4 := rfl

lemma eight (x : ℤ_[2]) : (8 : ℤ_[2]) ∣ x ↔ r x = 0 := by
  have h : r x = 0 ↔ x ∈ RingHom.ker (toZModPow (p := 2) 3) := Iff.rfl
  rw [h,ker_toZModPow,Ideal.mem_span_singleton]
  norm_num

lemma rUnit {u : ℤ_[2]} : IsUnit u ↔ r u = 1 ∨ r u = 3 ∨ r u = 5 ∨ r u = 7 := by
  constructor
  · intro h
    exact (by decide : ∀ a b : ZMod 8, a*b = 1 → a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7) (r u) (r ↑h.unit⁻¹)
      (by rw [← map_mul,h.mul_val_inv,map_one])
  · intro h
    by_contra n
    obtain ⟨v,rfl⟩ := notUnit.mp n
    simp only [r,map_mul,map_natCast] at h
    exact (by decide : ∀ a : ZMod 8, ¬ (((2:ℕ) : ZMod 8)*a = 1 ∨ ((2:ℕ) : ZMod 8)*a = 3 ∨
      ((2:ℕ) : ZMod 8)*a = 5 ∨ ((2:ℕ) : ZMod 8)*a = 7)) _ h

lemma four (u : ℤ_[2]) : (4 : ℤ_[2]) ∣ u-1 ↔ r u = 1 ∨ r u = 5 := by
  have e : (4 : ℤ_[2]) ∣ u-1 ↔ (8 : ℤ_[2]) ∣ 2*(u-1) := by
    rw [show (8 : ℤ_[2]) = 2*4 by norm_num,mul_dvd_mul_iff_left (by norm_num)]
  rw [e,eight,r,map_mul,map_sub,map_ofNat,map_one]
  exact (by decide : ∀ a : ZMod 8, 2*(a-1) = 0 ↔ a = 1 ∨ a = 5) _

lemma epsVal (u : ℤ_[2]) : eps u = if r u = 1 ∨ r u = 5 then 0 else 1 := by
  classical unfold eps; exact if_congr (four u) rfl rfl

lemma omegaVal (u : ℤ_[2]) : omega u = if r u = 1 ∨ r u = 7 then 0 else 1 := by
  classical
  unfold omega; refine if_congr ?_ rfl rfl
  rw [eight,eight,r,r,map_sub,map_add,map_one]
  exact (by decide : ∀ a : ZMod 8, a-1 = 0 ∨ a+1 = 0 ↔ a = 1 ∨ a = 7) _

/-- A number that is `1` modulo eight is the square of a number that is not zero. -/
lemma root {s : ℤ_[2]} (h : r s = 1) : ∃ c : ℚ_[2], c ≠ 0 ∧ c^2 = s := by
  have hu := rUnit.mpr (.inl h)
  obtain ⟨c,hc⟩ := (two s hu).mpr ((eight _).mpr (by rw [r,map_sub,map_one]; exact sub_eq_zero.mpr h))
  refine ⟨c,unitNe (isUnit_of_mul_isUnit_left (hc ▸ hu)),?_⟩
  rw [hc]; push_cast; ring

/-- If `u ≡ 1 (mod 8)`, `u` is a square. -/
lemma one {u : ℤ_[2]} (h : r u = 1) (b : ℚ_[2]) : hilb (u : ℚ_[2]) b = 1 := by
  obtain ⟨c,_,hc⟩ := root h
  exact ofSquareLeft _ ⟨c,by rw [← hc,sq]⟩

/-- If `u ≡ 5 (mod 8)`, then `u+4w ≡ 1 (mod 8)` is a square. -/
lemma five {u w : ℤ_[2]} (h : r u = 5) (hw : IsUnit w) : hilb (u : ℚ_[2]) w = 1 := by
  have e : r (u+4*w) = 1 := by
    rw [r,map_add,map_mul,map_ofNat]; change r u+4*r w = 1; rw [h]
    exact (by decide : ∀ a : ZMod 8, a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7 → 5+4*a = 1) _ (rUnit.mp hw)
  obtain ⟨c,nc,hc⟩ := root e
  exact hilb_one.mpr ⟨1,2,c,by simp,by rw [hc]; push_cast [coeTwo,coeFour]; ring⟩

/-- If `u ≡ w ≡ 3 (mod 4)`, a solution would satisfy `x²+y²+z² ≡ 0 (mod 4)`. -/
lemma three {u w : ℤ_[2]} (hu : r u = 3 ∨ r u = 7) (hw : r w = 3 ∨ r w = 7) :
    hilb (u : ℚ_[2]) w = -1 := by
  rw [hilb_neg]
  intro s
  obtain ⟨x,y,z,un,e⟩ := primitive s
  have e' : z^2 = u*x^2+w*y^2 := by apply PadicInt.coe_inj.mp; push_cast; exact e
  have sum : 2*(r x^2+r y^2+r z^2) = 0 := by
    have t := congrArg (fun a => 2*r a) e'
    simp only [r,map_add,map_mul,map_pow] at t
    have hu' : 2*r u = -2 := (by decide : ∀ a : ZMod 8, a = 3 ∨ a = 7 → 2*a = -2) _ hu
    have hw' : 2*r w = -2 := (by decide : ∀ a : ZMod 8, a = 3 ∨ a = 7 → 2*a = -2) _ hw
    linear_combination t+r x^2*hu'+r y^2*hw'
  rw [rUnit,rUnit,rUnit] at un
  revert un sum
  generalize r x = a; generalize r y = b; generalize r z = c
  revert a b c; decide

lemma cases {u : ℤ_[2]} (hu : IsUnit u) : (r u = 1 ∨ r u = 5) ∨ (r u = 3 ∨ r u = 7) := by
  have := rUnit.mp hu; tauto

/-- Exponents `0` and `0`. -/
lemma unitUnit {u w : ℤ_[2]} (hu : IsUnit u) (hw : IsUnit w) :
    hilb (u : ℚ_[2]) w = (-1)^(eps u*eps w) := by
  rcases cases hu with h | h
  · rw [show eps u = 0 by rw [epsVal,ite_eq_left h],zero_mul,zpow_zero]
    exact h.elim (one · _) (five · hw)
  rcases cases hw with k | k
  · rw [show eps w = 0 by rw [epsVal,ite_eq_left k],mul_zero,zpow_zero,swap]
    exact k.elim (one · _) (five · hu)
  have no (a : ZMod 8) (ha : a = 3 ∨ a = 7) : ¬ (a = 1 ∨ a = 5) := by revert a; decide
  rw [three h k,epsVal,epsVal,ite_eq_right (no _ h),ite_eq_right (no _ k)]; rfl

/-- `(2,w) = 1` exactly if `w ≡ ±1 (mod 8)`. -/
lemma twoUnit {w : ℤ_[2]} (hw : IsUnit w) : hilb (2 : ℚ_[2]) w = (-1)^omega w := by
  rw [omegaVal]
  split
  · rename_i h
    rw [zpow_zero]
    rcases h with h | h
    · rw [swap]; exact one h _
    have e : r (2+w) = 1 := by
      rw [r,map_add,map_ofNat]; change 2+r w = 1; rw [h]; decide
    obtain ⟨c,_,hc⟩ := root e
    exact hilb_one.mpr ⟨1,1,c,by simp,by rw [hc]; push_cast [coeTwo,coeFour]; ring⟩
  · rename_i h
    rw [zpow_one,hilb_neg]
    intro s
    obtain ⟨x,y,z,hy,e⟩ := unitCoordinate (p := 2) (by exact_mod_cast s)
    have t := congrArg r e
    simp only [r,map_add,map_mul,map_pow,map_natCast] at t
    have y1 : r y^2 = 1 :=
      (by decide : ∀ a : ZMod 8, a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7 → a^2 = 1) _ (rUnit.mp hy)
    change r z^2 = _*r x^2+r w*r y^2 at t
    rw [y1,mul_one] at t
    exact h ((by decide : ∀ a b c : ZMod 8, a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7 → c^2 = ((2:ℕ) : ZMod 8)*b^2+a →
      a = 1 ∨ a = 7) _ _ _ (rUnit.mp hw) t)

/-- Exponents `1` and `0`. If `(2,w) = (u,w) = -1`, then `2u+w ≡ 1 (mod 8)`. -/
lemma twoTimes {u w : ℤ_[2]} (hu : IsUnit u) (hw : IsUnit w) :
    hilb ((2 : ℚ_[2])*u) w = (-1)^omega w * (-1)^(eps u*eps w) := by
  rw [← twoUnit hw,← unitUnit hu hw]
  by_cases a : hilb (u : ℚ_[2]) w = 1
  · rw [mulLeft _ (unitNe hu) a,a,mul_one]
  by_cases b : hilb (2 : ℚ_[2]) w = 1
  · rw [mul_comm (2 : ℚ_[2]),mulLeft _ (by norm_num) b,b,one_mul]
  rw [Int.units_ne_iff_eq_neg.mp a,Int.units_ne_iff_eq_neg.mp b]
  have hw3 : r w = 3 := by
    have o : ¬ (r w = 1 ∨ r w = 7) := fun h => b (by rw [twoUnit hw,omegaVal,ite_eq_left h,zpow_zero])
    have f : ¬ (r w = 1 ∨ r w = 5) := fun h => a (by
      rw [unitUnit hu hw,epsVal w,ite_eq_left h,mul_zero,zpow_zero])
    have := rUnit.mp hw; tauto
  have hu3 : r u = 3 ∨ r u = 7 := (cases hu).resolve_left fun h => a (by
    rw [unitUnit hu hw,epsVal u,ite_eq_left h,zero_mul,zpow_zero])
  have e : r (2*u+w) = 1 := by
    rw [r,map_add,map_mul,map_ofNat]; change 2*r u+r w = 1; rw [hw3]
    exact (by decide : ∀ a : ZMod 8, a = 3 ∨ a = 7 → 2*a+3 = 1) _ hu3
  obtain ⟨c,_,hc⟩ := root e
  exact hilb_one.mpr ⟨1,1,c,by simp,by rw [hc]; push_cast [coeTwo,coeFour]; ring⟩

/-- `ε(-uw) ≡ 1+ε(u)+ε(w)` and `ω(-uw) ≡ ω(u)+ω(w)` modulo two, as they are used. -/
lemma parity {u w : ℤ_[2]} (hu : IsUnit u) (hw : IsUnit w) :
    (-1 : ℤˣ)^omega (-1*u*w) * (-1)^(eps u*eps (-1*u*w)) =
      (-1)^(eps u*eps w) * (-1)^omega w * (-1)^omega u := by
  have e : r (-1*u*w) = -r u*r w := by simp [r]
  rw [epsVal,epsVal,epsVal,omegaVal,omegaVal,omegaVal,e]
  rcases rUnit.mp hu with h | h | h | h <;> rcases rUnit.mp hw with k | k | k | k <;> rw [h,k] <;> decide

/-- Exponents `1` and `1`: `(2u,2w) = (2u,-uw)`. -/
lemma twoTwo {u w : ℤ_[2]} (hu : IsUnit u) (hw : IsUnit w) :
    hilb ((2 : ℚ_[2])*u) (2*w) = (-1)^(eps u*eps w) * (-1)^omega w * (-1)^omega u := by
  rw [twist (mul_ne_zero two_ne_zero (unitNe hu)),
    show -((2 : ℚ_[2])*u*(2*w)) = ((-1*u*w : ℤ_[2]) : ℚ_[2])*2^2 by push_cast; ring,
    sqRight _ _ two_ne_zero,twoTimes hu ((isUnit_one.neg.mul hu).mul hw),parity hu hw]

/-- nt.quadratic.formulas.proof, step 3, which is part (b) of the statement. -/
theorem formula (α β : ℤ) {u w : ℤ_[2]} (hu : IsUnit u) (hw : IsUnit w) :
    hilb ((2 : ℚ_[2])^α*u) ((2 : ℚ_[2])^β*w) =
      (-1)^(eps u*eps w + α*omega w + β*omega u) := by
  have se (k : ℤ) (u b : ℚ_[2]) : hilb ((2 : ℚ_[2])^(2*k)*u) b = hilb u b := by exact_mod_cast shiftEven (p := 2) k u b
  have so (k : ℤ) (u b : ℚ_[2]) : hilb ((2 : ℚ_[2])^(2*k+1)*u) b = hilb (2*u) b := by exact_mod_cast shiftOdd (p := 2) k u b
  rw [zpow_add,zpow_add,mul_comm α,mul_comm β,zpow_mul _ (omega w),zpow_mul _ (omega u)]
  obtain ⟨k,rfl | rfl⟩ := Int.even_or_odd' α <;> obtain ⟨m,rfl | rfl⟩ := Int.even_or_odd' β
  · rw [se,swap,se,swap,unitUnit hu hw,evenPow,evenPow,mul_one,mul_one]
  · rw [se,swap,so,twoTimes hw hu,evenPow,oddPow,mul_one,mul_comm,mul_comm (eps w)]
  · rw [so,swap,se,swap,twoTimes hu hw,evenPow,oddPow,mul_one,mul_comm]
  · rw [so,swap,so,swap,twoTwo hu hw,oddPow,oddPow]

end Arche.Lessons.QuadraticForms.TwoAdic
