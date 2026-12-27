import Arche.Lessons.Astra.ClaimsDevNtQuadraticHasseMinkowskiOneNewPrime1.LocalValues
import Arche.Lessons.QuadraticForms.Exercises

namespace Arche.Lessons.Astra.ClaimsDevNtQuadraticHasseMinkowskiOneNewPrime1.Prime

open Arche.Lessons.QuadraticForms Shared
open LocalValues

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

def Fits (l : ℕ) := l.Prime ∧ l % 4 = 1 ∧ l % 3 = 2 ∧ l % 7 ∈ [3,5,6]

private theorem at2 (l : ℕ) (h : l % 4 = 1) : both 3 7 (2*(l : ℚ_[2])) := by
  apply twoSufficient
  have sq1 (n : ℕ) (hn : n % 8 = 1) : ∃ c : ℚ_[2], c^2 = n := by
    obtain ⟨c,_,e⟩ := TwoAdic.root (s := (n : ℤ_[2])) (by
      rw [TwoAdic.r,map_natCast]
      exact ZMod.val_injective 8 (by rw [ZMod.val_natCast]; exact hn))
    exact ⟨c, by simpa using e⟩
  rcases (show l % 8 = 1 ∨ l % 8 = 5 by omega) with h1 | h5
  · obtain ⟨c,hc⟩ := sq1 l h1
    exact .inl ⟨c,by rw [hc]⟩
  · obtain ⟨c,hc⟩ := sq1 (5*l) (by omega)
    push_cast at hc
    exact .inr ⟨c/5,by linear_combination -(2/5 : ℚ_[2])*hc⟩

private theorem at3 (l : ℕ) (h : l % 3 = 2) : both 3 7 (2*(l : ℚ_[3])) := by
  have hl : l ≠ 0 := by omega
  apply (threePlace _ (by positivity)).mpr
  have hs := Exercises.squareAt ⟨3,Nat.prime_three⟩ (by decide)
    (n := 2*l) (s := 1) (by norm_num) (by norm_num; omega)
  simpa using hs

private theorem at7 (l : ℕ) (h : l % 7 ∈ [3,5,6]) : both 3 7 (2*(l : ℚ_[7])) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  have hl : l ≠ 0 := by omega
  apply (sevenPlace _ (by positivity)).mpr
  have hs : IsSquare (6*(l : ℚ_[7])) := by
    have help (s : ℤ) (hs : ¬7 ∣ s) (e : 7 ∣ 6*(l : ℤ) - s^2) :
        IsSquare (6*(l : ℚ_[7])) := by
      have := Exercises.squareAt ⟨7,by decide⟩ (by decide) (n := 6*l) (s := s) hs e
      simpa using this
    rcases h with h | h | h
    · exact help 2 (by norm_num) (by norm_num; omega)
    · exact help 3 (by norm_num) (by norm_num; omega)
    · exact help 1 (by norm_num) (by norm_num; omega)
  obtain ⟨c,hc⟩ := hs.exists_sq
  exact ⟨c/3, by linear_combination hc/3⟩

private theorem toSymbol {K : Type*} [Field K] (t : K) (nt : t ≠ 0) (h : both 3 7 t) :
    hilb t t = 1 ∧ hilb (3*t) (7*t) = 1 := by
  obtain ⟨⟨x,y,hxy⟩,⟨z,w,hzw⟩⟩ := h
  exact ⟨hilb_one.mpr ⟨x,y,t,by simp [nt],by linear_combination -t*hxy⟩,
    hilb_one.mpr ⟨z,w,t,by simp [nt],by linear_combination -t*hzw⟩⟩

private theorem away (l : ℕ) (h : Fits l) (v : Place) (hv : v ≠ .prime ⟨l,h.1⟩) :
    symbol v (2*l) (2*l) = 1 ∧ symbol v (3*(2*l)) (7*(2*l)) = 1 := by
  have hl := h.1.pos
  cases v with
  | infinite => exact ⟨Product.symbolInfinite _ (by positivity), Product.symbolInfinite _ (by positivity)⟩
  | prime p =>
    have hp := p.2
    have ne : (p : ℕ) ≠ l := fun e => hv (congrArg _ (Subtype.ext e))
    by_cases h2 : (p : ℕ) = 2
    · rw [show p = ⟨2,Nat.prime_two⟩ from Subtype.ext h2]
      change hilb ((2*(l : ℚ) : ℚ) : ℚ_[2]) ((2*(l : ℚ) : ℚ) : ℚ_[2]) = 1 ∧ hilb ((3*(2*(l : ℚ)) : ℚ) : ℚ_[2]) ((7*(2*(l : ℚ)) : ℚ) : ℚ_[2]) = 1
      push_cast
      exact toSymbol _ (by positivity) (at2 l h.2.1)
    by_cases h3 : (p : ℕ) = 3
    · rw [show p = ⟨3,Nat.prime_three⟩ from Subtype.ext h3]
      change hilb ((2*(l : ℚ) : ℚ) : ℚ_[3]) ((2*(l : ℚ) : ℚ) : ℚ_[3]) = 1 ∧ hilb ((3*(2*(l : ℚ)) : ℚ) : ℚ_[3]) ((7*(2*(l : ℚ)) : ℚ) : ℚ_[3]) = 1
      push_cast
      exact toSymbol _ (by positivity) (at3 l h.2.2.1)
    by_cases h7 : (p : ℕ) = 7
    · rw [show p = ⟨7,by decide⟩ from Subtype.ext h7]
      change hilb ((2*(l : ℚ) : ℚ) : ℚ_[7]) ((2*(l : ℚ) : ℚ) : ℚ_[7]) = 1 ∧ hilb ((3*(2*(l : ℚ)) : ℚ) : ℚ_[7]) ((7*(2*(l : ℚ)) : ℚ) : ℚ_[7]) = 1
      push_cast
      exact toSymbol _ (by positivity) (at7 l h.2.2.2)
    have u (a : ℕ) (ha : a.Prime) (hne : (p : ℕ) ≠ a) : ‖(a : ℚ_[p])‖ = 1 :=
      Padic.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr fun d =>
        hne ((Nat.prime_dvd_prime_iff_eq hp ha).mp d))
    have u2 : ‖(2 : ℚ_[p])‖ = 1 := by exact_mod_cast u 2 Nat.prime_two h2
    have u3 : ‖(3 : ℚ_[p])‖ = 1 := by exact_mod_cast u 3 Nat.prime_three h3
    have u7 : ‖(7 : ℚ_[p])‖ = 1 := by exact_mod_cast u 7 (by decide) h7
    have ul := u l h.1 ne
    constructor <;> apply Product.unitPlace p h2 <;>
      simp only [Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast,norm_mul,u2,u3,u7,ul,mul_one]

theorem certificate :
    (∀ l : ℕ, Fits l →
      (∃ x y s : ℚ, (x,y,s) ≠ (0,0,0) ∧ x^2+y^2 = 2*l*s^2) ∧
      (∃ z w s : ℚ, (z,w,s) ≠ (0,0,0) ∧ 3*z^2+7*w^2 = 2*l*s^2)) ∧
    Fits 5 ∧ Fits 17 ∧ (∀ l : ℕ, l ≤ 17 → Fits l → l = 5 ∨ l = 17) ∧
    (3 : ℚ)^2+1^2 = 10 ∧ (10 : ℚ) = 3+7 := by
  refine ⟨?_, by unfold Fits; decide, by unfold Fits; decide, ?_, by norm_num, by norm_num⟩
  · intro l h
    have hl := h.1.pos
    let t : ℚ := 2*l
    have ht : t ≠ 0 := by unfold t; positivity
    obtain ⟨x,y,u,nu,eu⟩ := (Ternary.ternary t t ht ht).2 (.prime ⟨l,h.1⟩)
      (fun v hv => (away l h v hv).1)
    obtain ⟨z,w,r,nr,er⟩ := (Ternary.ternary (3*t) (7*t) (by positivity) (by positivity)).2
      (.prime ⟨l,h.1⟩) (fun v hv => (away l h v hv).2)
    refine ⟨⟨x,y,u/t,by simpa [ht] using nu,?_⟩,⟨z,w,r/t,by simpa [ht] using nr,?_⟩⟩
    · change x^2+y^2 = t*(u/t)^2
      field_simp
      linear_combination -eu
    · change 3*z^2+7*w^2 = t*(r/t)^2
      field_simp
      linear_combination -er
  · intro l hl
    interval_cases l <;> unfold Fits <;> decide

end Arche.Lessons.Astra.ClaimsDevNtQuadraticHasseMinkowskiOneNewPrime1.Prime
