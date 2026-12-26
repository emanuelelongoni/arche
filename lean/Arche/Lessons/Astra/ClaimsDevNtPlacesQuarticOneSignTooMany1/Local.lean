import Arche.Lessons.Places.Quartic

namespace Arche.Lessons.Astra.ClaimsDevNtPlacesQuarticOneSignTooMany1.Local

open PadicInt Arche.Lessons.Padic Arche.Lessons.Places.Shared
open Arche.Lessons.Places.Quartic (seventeen lift)

variable {p : ℕ} [Fact p.Prime]

/-- Retain the integral coordinates of the two Hensel lifts in Quartic.threeModEight. -/
private lemma integral (h2 : p ≠ 2) (h17 : p ≠ 17) (neg : ¬ IsSquare (-1 : ZMod p)) :
    ∃ x y : ℤ_[p], x^4 - 17 = 2*y^2 := by
  have t := twoNe h2
  obtain ⟨u,y,e⟩ := commonValue h2 17 t
  obtain ⟨x,hx⟩ : ∃ x : ZMod p, x^4 = 17 + 2*y^2 := by
    by_cases s : IsSquare u
    · obtain ⟨x,rfl⟩ := s
      exact ⟨x, by rw [← e]; ring⟩
    · obtain ⟨x,hx⟩ := mulNonsquare neg s
      exact ⟨x, by rw [← e]; linear_combination -(x*x-u)*hx⟩
  obtain ⟨a,rfl⟩ := lift x
  obtain ⟨b,rfl⟩ := lift y
  by_cases x0 : toZMod a = 0
  · have y0 : toZMod b ≠ 0 := by
      intro y0
      rw [x0,y0] at hx
      exact seventeen h17 (by simpa using hx.symm)
    obtain ⟨c,hc,-⟩ := liftRoot 2 2 (a^4-17) b
      (by simp only [map_mul,map_sub,map_pow,map_ofNat]; linear_combination -hx)
      (by simp [t,y0,map_ofNat])
    exact ⟨a,c,hc.symm⟩
  · have four : ((4 : ℕ) : ZMod p) ≠ 0 := by
      rw [show ((4 : ℕ) : ZMod p) = 2*2 by norm_num]
      exact mul_ne_zero t t
    obtain ⟨c,hc,-⟩ := liftRoot 4 1 (17+2*b^2) a
      (by simp only [map_mul,map_add,map_pow,map_ofNat,map_one]; linear_combination hx)
      (by rw [map_one,mul_one]; exact mul_ne_zero four (pow_ne_zero _ x0))
    exact ⟨c,b,by linear_combination hc⟩

/-- Two nonsquares have square product. Lift a root of 2c divided by 2. -/
private lemma half (h2 : p ≠ 2) (non2 : ¬ IsSquare (2 : ZMod p))
    (c : ℤ_[p]) (hc : ¬ IsSquare (toZMod c)) :
    ∃ e : ℤ_[p], IsUnit e ∧ 2*e^2 = c := by
  have t := twoNe h2
  obtain ⟨r,hr⟩ := mulNonsquare non2 hc
  have c0 : toZMod c ≠ 0 := by intro z; rw [z] at hc; exact hc IsSquare.zero
  have r0 : r ≠ 0 := by rintro rfl; rw [mul_zero] at hr; exact mul_ne_zero t c0 hr
  obtain ⟨a,ha⟩ := lift (r/2)
  obtain ⟨e,he,re⟩ := liftRoot 2 2 c a
    (by simp only [map_mul,map_pow,map_ofNat]; rw [ha]; field_simp; linear_combination -hr)
    (by simp [t,ha,r0,map_ofNat])
  exact ⟨e,(Squares.unitRed e).mpr (by rw [re,ha]; exact div_ne_zero r0 t),he⟩

/-- Every place says yes (m2). The factor e can be taken to be a p-adic unit.
The displayed solution works for either choice of the square root of -1. -/
theorem certificate (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) (h17 : p ≠ 17)
    (non2 : ¬ IsSquare (2 : ZMod p)) :
    (¬ IsSquare (-1 : ZMod p) → ∃ x y : ℤ_[p], x^4 - 17 = 2*y^2) ∧
    (IsSquare (-1 : ZMod p) →
      (¬ IsSquare (17 : ZMod p) → IsSquare (-17/2 : ℚ_[p])) ∧
      (∃ i : ℚ_[p], i^2 = -1) ∧
      ∀ d : ℚ_[p], d^2 = 17 → ¬ IsSquare d →
        ∃ e : ℤ_[p], IsUnit e ∧ d = 2*(e : ℚ_[p])^2 ∧
          ∀ i : ℚ_[p], i^2 = -1 →
            ((1+i)*(e : ℚ_[p]))^4 - 17 = 2*(2*i*(e : ℚ_[p])^2)^2) := by
  refine ⟨integral h2 h17, fun neg => ⟨?_,?_,?_⟩⟩
  · intro non17
    obtain ⟨y,-,hy⟩ := half h2 non2 (-17) (by
      rw [map_neg,map_ofNat]
      intro s
      exact non17 (by have := neg.mul s; simpa using this))
    have h : 2*(y : ℚ_[p])^2 = -17 := by
      exact_mod_cast congrArg ((↑) : ℤ_[p] → ℚ_[p]) hy
    exact ⟨y,by field_simp; linear_combination -h⟩
  · obtain ⟨i,hi⟩ := (Squares.odd h2 (-1) isUnit_one.neg).mpr (by rwa [map_neg,map_one])
    refine ⟨i,?_⟩
    have h : (i : ℚ_[p])^2 = -1 := by
      rw [sq]
      exact_mod_cast congrArg ((↑) : ℤ_[p] → ℚ_[p]) hi.symm
    exact h
  · intro d hd nd
    have u17 : IsUnit (17 : ℤ_[p]) := (Squares.unitRed _).mpr (by
      rw [map_ofNat]; exact seventeen h17)
    have n : ‖d‖^2 = 1 := by
      rw [← norm_pow,hd]
      have h := PadicInt.isUnit_iff.mp u17
      rw [← PadicInt.norm_coe] at h
      exact_mod_cast h
    have nd1 : ‖d‖ = 1 := by nlinarith [norm_nonneg d]
    let c := d.lift nd1.le
    have uc : IsUnit c := PadicInt.isUnit_iff.mpr nd1
    have nc : ¬ IsSquare (toZMod c) := fun s =>
      nd ((Squares.integralSquare c uc).mpr ((Squares.odd h2 c uc).mpr s))
    obtain ⟨e,ue,he⟩ := half h2 non2 c nc
    have de : d = 2*(e : ℚ_[p])^2 := by
      change (c : ℚ_[p]) = _
      exact_mod_cast congrArg ((↑) : ℤ_[p] → ℚ_[p]) he.symm
    refine ⟨e,ue,de,?_⟩
    intro i hi
    have four : (1+i)^4 = -4 := by linear_combination (i^2+4*i+5)*hi
    rw [de] at hd
    rw [mul_pow,four]
    linear_combination hd - 8*(e : ℚ_[p])^4*hi

end Arche.Lessons.Astra.ClaimsDevNtPlacesQuarticOneSignTooMany1.Local
