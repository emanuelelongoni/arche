import Arche.Lessons.QuadraticForms.Local

/-! Claim m2, "What each place demands". -/

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevNtQuadraticHasseMinkowskiOneNewPrime1.LocalValues

open Arche.Lessons.QuadraticForms Shared OddPrimes TwoAdic Diagonal
open Arche.Lessons.Padic PadicInt

variable {K : Type*} [Field K]

/-- A common value of the two halves, with coefficients a and b on the right. -/
def both (a b t : K) : Prop :=
  (∃ x y : K, x^2 + y^2 = t) ∧ (∃ z w : K, a*z^2 + b*w^2 = t)

private lemma scale {a b t : K} (h : both a b t) (s : K) : both a b (t*s^2) := by
  obtain ⟨⟨x,y,h⟩,⟨z,w,k⟩⟩ := h
  exact ⟨⟨x*s,y*s,by rw [← h]; ring⟩,⟨z*s,w*s,by rw [← k]; ring⟩⟩

private lemma reverse (a b t : K) : both a b t ↔ both b a t := by
  unfold both
  apply and_congr_right
  intro _
  constructor <;> rintro ⟨x,y,h⟩ <;> exact ⟨y,x, by rw [add_comm]; exact h⟩

variable {p : ℕ} [Fact p.Prime]

private lemma binary {a b t : ℚ_[p]} (ha : a ≠ 0) (hb : b ≠ 0) (ht : t ≠ 0) :
    (∃ x y, a*x^2+b*y^2 = t) ↔ hilb t (-(a*b)) = hilb a b := by
  rw [← Local.binaryValue ha hb ht]
  constructor
  · rintro ⟨x,y,h⟩
    exact ⟨![x,y], by rw [pairValue,h]⟩
  · rintro ⟨v,h⟩
    rw [diag_apply,Fin.sum_univ_two] at h
    exact ⟨v 0,v 1,h⟩

private lemma symbols {a b t : ℚ_[p]} (ha : a ≠ 0) (hb : b ≠ 0) (ht : t ≠ 0) :
    both a b t ↔ hilb t (-1) = 1 ∧ hilb t (-(a*b)) = hilb a b := by
  have one := binary (a := 1) (b := 1) one_ne_zero one_ne_zero ht
  rw [ofSquare (1 : ℚ_[p]) IsSquare.one] at one
  simp only [one_mul] at one
  rw [both,one,binary ha hb ht]

/-- For p = 3 or 7 the first form forces even valuation. The second then
identifies the unit's square class with that of its unit coefficient. -/
private lemma oddPlace (hp : p ≠ 2) (hm : leg (-1 : ℤ_[p]) = -1)
    {b : ℤ_[p]} (hb : IsUnit b) (t : ℚ_[p]) (ht : t ≠ 0) :
    both (p : ℚ_[p]) b t ↔ ∃ s : ℚ_[p], t = b*s^2 := by
  have hn := unitNe hb
  have neq : (-1 : ℚ_[p]) = ((-1 : ℤ_[p]) : ℚ_[p]) := by simp
  constructor
  · intro h
    obtain ⟨h₁,h₂⟩ := (symbols pNe hn ht).mp h
    obtain ⟨α,u,hu,rfl⟩ := Formulas.form t ht
    obtain ⟨k,rfl | rfl⟩ := Int.even_or_odd' α
    · rw [shiftEven,swap,show -((p : ℚ_[p])*b) = p*((-b : ℤ_[p]) : ℚ_[p]) by
          push_cast; ring, oneZero hp hb.neg hu,primeUnit hp hb] at h₂
      have hs : Sim (u : ℚ_[p]) b := by
        rw [sim_iff_mul hn, ← PadicInt.coe_mul,leg_square hp (hu.mul hb),leg_mul hu hb,
          h₂,← sq,Int.units_sq]
      obtain ⟨s,_,e⟩ := hs.exists (unitNe hu) hn
      exact ⟨(p : ℚ_[p])^k*s,by rw [e,two_mul,zpow_add₀ pNe]; ring⟩
    · rw [shiftOdd,neq,oneZero hp hu isUnit_one.neg,hm] at h₁
      exact absurd h₁ (by decide)
  · rintro ⟨s,rfl⟩
    apply scale
    rw [symbols pNe hn hn,neq,units hp hb isUnit_one.neg,swap,
      show -((p : ℚ_[p])*b) = p*((-b : ℤ_[p]) : ℚ_[p]) by push_cast; ring,
      oneZero hp hb.neg hb,primeUnit hp hb]
    exact ⟨rfl,rfl⟩

lemma threePlace (t : ℚ_[3]) (ht : t ≠ 0) : both 3 7 t ↔ IsSquare t := by
  have h7 : IsUnit (7 : ℤ_[3]) := by rw [Squares.unitRed,map_ofNat]; decide
  have h := oddPlace (p := 3) (by decide) (by rw [leg_neg_one (by decide)]; decide) h7 t ht
  have sq7 : IsSquare ((7 : ℤ_[3]) : ℚ_[3]) := by
    rw [leg_square (by decide) h7,leg_one,map_ofNat]
    exact ⟨1,by decide⟩
  obtain ⟨a,ha⟩ := sq7
  have na := unitNe h7
  rw [ha] at na
  have nz := left_ne_zero_of_mul na
  change both (↑(3 : ℕ)) (↑(7 : ℤ_[3])) t ↔ IsSquare t
  rw [h,ha]
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨a*s,by ring⟩
  · rintro ⟨s,rfl⟩
    exact ⟨s/a,by field_simp⟩

local instance prime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

lemma sevenPlace (t : ℚ_[7]) (ht : t ≠ 0) : both 3 7 t ↔ ∃ s, t = 3*s^2 := by
  rw [reverse]
  exact oddPlace (p := 7) (by decide) (by rw [leg_neg_one (by decide)]; decide)
    (b := 3) (by rw [Squares.unitRed,map_ofNat]; decide) t ht

lemma twoSufficient (t : ℚ_[2]) (h : (∃ s, t = 2*s^2) ∨ ∃ s, t = 10*s^2) : both 3 7 t := by
  rcases h with ⟨s,rfl⟩ | ⟨s,rfl⟩
  · obtain ⟨c,hc,e⟩ := root (s := 17) (by rw [r,map_ofNat]; decide)
    change c^2 = 17 at e
    apply scale
    exact ⟨⟨1,1,by norm_num⟩,⟨3/c,1/c,by field_simp; linear_combination -2*e⟩⟩
  · exact scale ⟨⟨3,1,by norm_num⟩,⟨1,1,by norm_num⟩⟩ s

lemma twoPlace (t : ℚ_[2]) (ht : t ≠ 0) :
    both 3 7 t ↔ (∃ s, t = 2*s^2) ∨ ∃ s, t = 10*s^2 := by
  refine ⟨fun h => ?_,twoSufficient t⟩
  obtain ⟨h₁,h₂⟩ := (symbols (by norm_num) (by norm_num) ht).mp h
  have ha : hilb (3 : ℚ_[2]) 7 = -1 :=
    TwoAdic.three (u := 3) (w := 7) (.inl (by rw [r,map_ofNat])) (.inr (by rw [r,map_ofNat]))
  rw [ha,show -(3*7 : ℚ_[2]) = -1 * 21 by norm_num,
    Local.mulSecond ht (by norm_num) (by norm_num),h₁,one_mul] at h₂
  obtain ⟨α,u,hu,rfl⟩ := Formulas.form t ht
  obtain ⟨k,rfl | rfl⟩ := Int.even_or_odd' α
  · rw [shiftEven,swap] at h₂
    have e : hilb (21 : ℚ_[2]) u = 1 :=
      TwoAdic.five (u := 21) (by rw [r,map_ofNat]; decide) hu
    exact absurd (e.symm.trans h₂) (by decide)
  · rw [shiftOdd] at h₁
    have h2 : hilb (2 : ℚ_[2]) (-1) = 1 :=
      hilb_one.mpr ⟨1,1,1,by simp,by norm_num⟩
    change hilb ((2 : ℚ_[2])*u) (-1) = 1 at h₁
    rw [mul_comm,mulLeft _ two_ne_zero h2] at h₁
    have v : r u = 1 ∨ r u = 5 := by
      refine (TwoAdic.cases hu).resolve_right (fun hr => ?_)
      have e := TwoAdic.three (w := -1) hr (.inr (by rw [r,map_neg,map_one]; decide))
      exact absurd (h₁.symm.trans e) (by decide)
    change (∃ s : ℚ_[2], 2^(2*k+1)*u = 2*s^2) ∨ ∃ s : ℚ_[2], 2^(2*k+1)*u = 10*s^2
    rw [zpow_add₀ two_ne_zero,two_mul,zpow_add₀ two_ne_zero,zpow_one]
    rcases v with v | v
    · obtain ⟨c,_,e⟩ := root v
      exact .inl ⟨2^k*c,by rw [← e]; ring⟩
    · have h5 : r (u*5) = 1 := by
        rw [r,map_mul,map_ofNat]
        change r u * 5 = 1
        rw [v]; decide
      obtain ⟨c,_,e⟩ := root h5
      push_cast at e
      change c^2 = (u : ℚ_[2])*5 at e
      exact .inr ⟨2^k*c/5,by linear_combination -(2/5 : ℚ_[2])*(2^k)^2*e⟩

private lemma realPlace (t : ℝ) (ht : t ≠ 0) : both 3 7 t ↔ 0 < t := by
  constructor
  · rintro ⟨⟨x,y,rfl⟩,_⟩
    exact lt_of_le_of_ne (by positivity) (Ne.symm ht)
  · intro h
    exact ⟨⟨Real.sqrt t,0,by simp [Real.sq_sqrt h.le]⟩,
      ⟨Real.sqrt (t/3),0,by rw [Real.sq_sqrt (by positivity)];ring⟩⟩

/-- An odd valuation (here exactly one) prevents the first half taking t. -/
private lemma obstruct (hp : p ≠ 2) (hm : leg (-1 : ℤ_[p]) = -1)
    {u : ℤ_[p]} (hu : IsUnit u) : ¬ both 3 7 ((p : ℚ_[p])*u) := by
  intro h
  have hh := ((symbols (by norm_num) (by norm_num) (mul_ne_zero pNe (unitNe hu))).mp h).1
  have h' := oneZero hp hu isUnit_one.neg
  rw [hm] at h'
  exact absurd (hh.symm.trans h') (by decide)

private lemma exclusions (n : ℕ) (hn : n ∈ [1,2,3,6,7,14,21,42]) :
    ¬ (both 3 7 (n : ℚ_[2]) ∧ both 3 7 (n : ℚ_[3]) ∧
       both 3 7 (n : ℚ_[7]) ∧ both 3 7 (n : ℝ)) := by
  have c3 (u : ℕ) (h : (u : ZMod 3) ≠ 0) : ¬ both 3 7 (3*(u : ℚ_[3])) :=
    obstruct (p := 3) (by decide) (by rw [leg_neg_one (by decide)]; decide)
      (u := u) (by rw [Squares.unitRed,map_natCast];exact h)
  have c7 (u : ℕ) (h : (u : ZMod 7) ≠ 0) : ¬ both 3 7 (7*(u : ℚ_[7])) :=
    obstruct (p := 7) (by decide) (by rw [leg_neg_one (by decide)]; decide)
      (u := u) (by rw [Squares.unitRed,map_natCast];exact h)
  rintro ⟨h₂,h₃,h₇,_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num at h₂ h₃ h₇
  · have e := ((symbols (by norm_num) (by norm_num) one_ne_zero).mp h₂).2
    rw [ofSquareLeft _ IsSquare.one] at e
    have ha : hilb (3 : ℚ_[2]) 7 = -1 :=
      TwoAdic.three (u := 3) (w := 7) (.inl (by rw [r,map_ofNat])) (.inr (by rw [r,map_ofNat]))
    exact absurd (e.trans ha) (by decide)
  · have h : IsSquare ((2 : ℤ_[3]) : ℚ_[3]) := (threePlace 2 (by norm_num)).mp h₃
    have hu : IsUnit (2 : ℤ_[3]) := by rw [Squares.unitRed,map_ofNat]; decide
    rw [leg_square (by decide) hu,leg_one,map_ofNat] at h
    obtain ⟨x,hx⟩ := h
    exact (by decide : ∀ a : ZMod 3, 2 ≠ a*a) x hx
  · exact c3 1 (by decide) (by norm_num;exact h₃)
  · exact c3 2 (by decide) (by norm_num;exact h₃)
  · exact c7 1 (by decide) (by norm_num;exact h₇)
  · exact c7 2 (by decide) (by norm_num;exact h₇)
  · exact c3 7 (by decide) (by norm_num;exact h₃)
  · exact c3 14 (by decide) (by norm_num;exact h₃)

/-- All four local tests and the failure of every squarefree positive product of 2, 3 and 7. -/
theorem certificate :
    (∀ t : ℚ_[3], t ≠ 0 → (both 3 7 t ↔ IsSquare t)) ∧
    (∀ t : ℚ_[7], t ≠ 0 → (both 3 7 t ↔ ∃ s, t = 3*s^2)) ∧
    (∀ t : ℚ_[2], t ≠ 0 → (both 3 7 t ↔ (∃ s, t = 2*s^2) ∨ ∃ s, t = 10*s^2)) ∧
    (∀ t : ℝ, t ≠ 0 → (both 3 7 t ↔ 0 < t)) ∧
    ∀ n : ℕ, n ∈ [1,2,3,6,7,14,21,42] →
      ¬ (both 3 7 (n : ℚ_[2]) ∧ both 3 7 (n : ℚ_[3]) ∧
         both 3 7 (n : ℚ_[7]) ∧ both 3 7 (n : ℝ)) :=
  ⟨threePlace,sevenPlace,twoPlace,realPlace,exclusions⟩

end Arche.Lessons.Astra.ClaimsDevNtQuadraticHasseMinkowskiOneNewPrime1.LocalValues
