import Mathlib
import Arche.Lessons.QuadraticForms.TwoAdic

/-! nt.quadratic.formulas.proof, step 4, and the whole statement. -/

namespace Arche.Lessons.QuadraticForms.Formulas
open Shared PadicInt Padic.Squares OddPrimes TwoAdic

/-- `ε` is additive modulo two. -/
lemma epsAdd {u w : ℤ_[2]} (hu : IsUnit u) (hw : IsUnit w) :
    (-1 : ℤˣ)^eps (u*w) = (-1)^eps u * (-1)^eps w := by
  have e : r (u*w) = r u*r w := map_mul _ _ _
  rw [epsVal,epsVal,epsVal,e]
  rcases rUnit.mp hu with h | h | h | h <;> rcases rUnit.mp hw with k | k | k | k <;> rw [h,k] <;> decide

/-- `ω` is additive modulo two. -/
lemma omegaAdd {u w : ℤ_[2]} (hu : IsUnit u) (hw : IsUnit w) :
    (-1 : ℤˣ)^omega (u*w) = (-1)^omega u * (-1)^omega w := by
  have e : r (u*w) = r u*r w := map_mul _ _ _
  rw [omegaVal,omegaVal,omegaVal,e]
  rcases rUnit.mp hu with h | h | h | h <;> rcases rUnit.mp hw with k | k | k | k <;> rw [h,k] <;> decide

section Padic
variable {p : ℕ} [hp : Fact p.Prime]

lemma form (x : ℚ_[p]) (hx : x ≠ 0) : ∃ (α : ℤ) (u : ℤ_[p]), IsUnit u ∧ x = (p : ℚ_[p])^α*u := by
  obtain ⟨⟨α,u⟩,h,_⟩ := decompose x hx
  exact ⟨α,u,h⟩

/-- Step 4: the formulas are multiplicative. -/
theorem padicMul {a a' b : ℚ_[p]} (ha : a ≠ 0) (ha' : a' ≠ 0) (hb : b ≠ 0) :
    hilb (a*a') b = hilb a b * hilb a' b := by
  obtain ⟨α,u,hu,rfl⟩ := form a ha
  obtain ⟨α',u',hu',rfl⟩ := form a' ha'
  obtain ⟨β,w,hw,rfl⟩ := form b hb
  rw [show (p : ℚ_[p])^α*u*((p : ℚ_[p])^α'*u') = (p : ℚ_[p])^(α+α')*((u*u' : ℤ_[p]) : ℚ_[p]) by
    rw [zpow_add₀ pNe]; push_cast; ring]
  by_cases h : p = 2
  · subst h
    have f (α β : ℤ) {u w : ℤ_[2]} (hu : IsUnit u) (hw : IsUnit w) := by
      have := TwoAdic.formula α β hu hw
      rwa [zpow_add,zpow_add,mul_comm α,mul_comm β,zpow_mul _ (omega w),zpow_mul _ (omega u),zpow_mul,
        show (2 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) from rfl] at this
    rw [f _ _ (hu.mul hu') hw,f _ _ hu hw,f _ _ hu' hw,epsAdd hu hu',omegaAdd hu hu',zpow_add,mul_zpow,mul_zpow]
    simp only [mul_assoc,mul_left_comm]
  · rw [OddPrimes.formula h _ _ (hu.mul hu') hw,OddPrimes.formula h _ _ hu hw,OddPrimes.formula h _ _ hu' hw,
      leg_mul hu hu',mul_zpow,zpow_add,show (α+α')*β*(((p-1)/2 : ℕ) : ℤ) =
        α*β*((p-1)/2 : ℕ)+α'*β*((p-1)/2 : ℕ) by ring,zpow_add]
    simp only [mul_assoc,mul_left_comm]

/-- Step 4, last claim: a number that is not a square has the symbol `-1` with some other number. -/
theorem padicWitness {a : ℚ_[p]} (ha : a ≠ 0) (sq : ¬ IsSquare a) : ∃ b : ℚ_[p], b ≠ 0 ∧ hilb a b = -1 := by
  obtain ⟨α,u,hu,rfl⟩ := form a ha
  have crit := criterion _ ha (α,u) ⟨hu,rfl⟩
  by_cases h : p = 2
  · subst h
    have f (α β : ℤ) {u w : ℤ_[2]} (hu : IsUnit u) (hw : IsUnit w) := by
      have := TwoAdic.formula α β hu hw
      rwa [show (2 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) from rfl] at this
    obtain ⟨k,rfl | rfl⟩ := Int.even_or_odd' α
    · have n1 : r u ≠ 1 := fun h => sq (crit.mpr ⟨⟨k,two_mul k⟩,
        (two u hu).mpr ((eight _).mpr (by rw [r,map_sub,map_one]; exact sub_eq_zero.mpr h))⟩)
      by_cases o : omega u = 1
      · refine ⟨((2 : ℕ) : ℚ_[2])^(1:ℤ)*((1 : ℤ_[2]) : ℚ_[2]),by simp,?_⟩
        rw [f _ _ hu isUnit_one,o,zpow_add,zpow_add,mul_assoc 2,evenPow,epsVal 1,
          ite_eq_left (.inl (map_one _))]
        simp
      · have r7 : r u = 7 := by
          rw [omegaVal] at o
          by_contra n
          exact o (ite_eq_right (by tauto))
        refine ⟨((2 : ℕ) : ℚ_[2])^(0:ℤ)*((-1 : ℤ_[2]) : ℚ_[2]),by simp,?_⟩
        have m : r (-1) = 7 := by rw [r,map_neg,map_one]; decide
        rw [f _ _ hu isUnit_one.neg,zpow_add,zpow_add,mul_assoc 2,evenPow,epsVal,epsVal,r7,m]
        simp; decide
    · have r5 : r 5 = 5 := by rw [r,map_ofNat]
      have u5 : IsUnit (5 : ℤ_[2]) := rUnit.mpr (.inr (.inr (.inl r5)))
      refine ⟨((2 : ℕ) : ℚ_[2])^(0:ℤ)*((5 : ℤ_[2]) : ℚ_[2]),mul_ne_zero (by simp) (unitNe u5),?_⟩
      rw [f _ _ hu u5,epsVal 5,omegaVal 5,r5,ite_eq_left (.inr rfl),ite_eq_right (by decide),mul_zero,zero_add,
        mul_one,zero_mul,add_zero,oddPow]
  · obtain ⟨k,rfl | rfl⟩ := Int.even_or_odd' α
    · have l : leg u = -1 := Int.units_ne_iff_eq_neg.mp fun l => sq
        (crit.mpr ⟨⟨k,two_mul k⟩,(odd h u hu).mpr (leg_one.mp l)⟩)
      refine ⟨(p : ℚ_[p])^(1:ℤ)*((1 : ℤ_[p]) : ℚ_[p]),by simp [hp.out.ne_zero],?_⟩
      rw [OddPrimes.formula h _ _ hu isUnit_one,l,evenPow,mul_assoc 2,mul_assoc 2,evenPow]; rfl
    · obtain ⟨x,hx⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
      obtain ⟨b,rfl⟩ := lift x
      have ub : IsUnit b := (unitRed b).mpr (by intro z; rw [z] at hx; exact hx (IsSquare.zero))
      have l : leg b = -1 := Int.units_ne_iff_eq_neg.mp fun l => hx (leg_one.mp l)
      refine ⟨(p : ℚ_[p])^(0:ℤ)*(b : ℚ_[p]),by simpa using ub.ne_zero,?_⟩
      rw [OddPrimes.formula h _ _ hu ub,l,oddPow]; simp

end Padic

/-- Step 4 for `v = ∞`. -/
theorem realMul {a a' b : ℝ} (ha : a ≠ 0) (ha' : a' ≠ 0) (hb : b ≠ 0) :
    hilb (a*a') b = hilb a b * hilb a' b := by
  have s (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (n : ¬ (x < 0 ∧ y < 0)) : hilb x y = 1 := by
    by_contra h; exact n ((real x y).mp (Int.units_ne_iff_eq_neg.mp h))
  have q := mul_ne_zero ha ha'
  rcases lt_or_gt_of_ne hb with b0 | b0
  · rcases lt_or_gt_of_ne ha with h | h <;> rcases lt_or_gt_of_ne ha' with k | k
    · rw [s _ _ q hb (fun x => absurd (mul_pos_of_neg_of_neg h k) x.1.not_gt),(real _ _).mpr ⟨h,b0⟩,
        (real _ _).mpr ⟨k,b0⟩]; rfl
    · rw [(real _ _).mpr ⟨mul_neg_of_neg_of_pos h k,b0⟩,(real _ _).mpr ⟨h,b0⟩,s _ _ ha' hb (fun x => absurd k x.1.not_gt)]; rfl
    · rw [(real _ _).mpr ⟨mul_neg_of_pos_of_neg h k,b0⟩,(real _ _).mpr ⟨k,b0⟩,s _ _ ha hb (fun x => absurd h x.1.not_gt)]; rfl
    · rw [s _ _ q hb (fun x => absurd (mul_pos h k) x.1.not_gt),s _ _ ha hb (fun x => absurd h x.1.not_gt),
        s _ _ ha' hb (fun x => absurd k x.1.not_gt)]; rfl
  · have n (x : ℝ) : ¬ (x < 0 ∧ b < 0) := fun h => absurd b0 h.2.not_gt
    rw [s _ _ q hb (n _),s _ _ ha hb (n _),s _ _ ha' hb (n _)]; rfl

/-- nt.quadratic.formulas.proof (c), multiplicativity at every place. -/
theorem mul (v : Place) {a a' b : v.Completion} (ha : a ≠ 0) (ha' : a' ≠ 0) (hb : b ≠ 0) :
    hilb (a*a') b = hilb a b * hilb a' b := by
  cases v with
  | prime p => exact padicMul (p := p) ha ha' hb
  | infinite => exact realMul ha ha' hb

/-- nt.quadratic.formulas.proof (c), a partner with symbol `-1` at every place. -/
theorem witness (v : Place) {a : v.Completion} (ha : a ≠ 0) (sq : ¬ IsSquare a) :
    ∃ b : v.Completion, b ≠ 0 ∧ hilb a b = -1 := by
  cases v with
  | prime p => exact padicWitness (p := p) ha sq
  | infinite =>
    refine ⟨(-1 : ℝ),(by norm_num : (-1 : ℝ) ≠ 0),(real _ _).mpr ⟨?_,by norm_num⟩⟩
    exact not_le.mp fun h => sq (Real.isSquare_iff.mpr h)

/-- nt.quadratic.formulas.proof: the formula for odd primes, the formula for the prime two, multiplicativity
and the partner with symbol `-1` at every place. -/
theorem formulas :
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (α β : ℤ) (u w : ℤ_[p]), IsUnit u → IsUnit w →
      hilb ((p : ℚ_[p])^α*u) ((p : ℚ_[p])^β*w) = (-1)^(α*β*((p-1)/2 : ℕ)) * leg u^β * leg w^α) ∧
    (∀ (α β : ℤ) (u w : ℤ_[2]), IsUnit u → IsUnit w →
      hilb ((2 : ℚ_[2])^α*u) ((2 : ℚ_[2])^β*w) = (-1)^(eps u*eps w + α*omega w + β*omega u)) ∧
    ∀ v : Place,
      (∀ a a' b : v.Completion, a ≠ 0 → a' ≠ 0 → b ≠ 0 → hilb (a*a') b = hilb a b * hilb a' b) ∧
      ∀ a : v.Completion, a ≠ 0 → ¬ IsSquare a → ∃ b : v.Completion, b ≠ 0 ∧ hilb a b = -1 :=
  ⟨fun _ _ h α β _ _ hu hw => OddPrimes.formula h α β hu hw,fun α β _ _ hu hw => TwoAdic.formula α β hu hw,
    fun v => ⟨fun _ _ _ ha ha' hb => mul v ha ha' hb,fun _ ha sq => witness v ha sq⟩⟩

end Arche.Lessons.QuadraticForms.Formulas
