import Mathlib
namespace Arche.Lessons.Astra.ClaimsReadingAProof1.Division

theorem twelve : (4 : ℤ) ∣ 12 ∧ (6 : ℤ) ∣ 12 ∧ ¬ (24 : ℤ) ∣ 12 := by decide

theorem composite :
    2*3*5*7*11*13+1 = (30031:ℕ) ∧ (30031:ℕ) = 59*509 ∧ ¬ Nat.Prime 30031 := by
  refine ⟨rfl,rfl,?_⟩
  intro h
  have := h.eq_one_or_self_of_dvd 59 (by decide)
  omega

theorem together (a b c : ℤ) (only : ∀ d : ℤ, d ∣ a → d ∣ b → d = 1 ∨ d = -1)
    (ha : a ∣ c) (hb : b ∣ c) : a*b ∣ c := by
  have common := only _ (Int.gcd_dvd_left a b) (Int.gcd_dvd_right a b)
  exact IsCoprime.mul_dvd (Int.isCoprime_iff_gcd_eq_one.mpr (by omega)) ha hb

theorem consecutive (n : ℤ) :
    (Even n ∨ Even (n+1)) ∧ (3 ∣ n ∨ 3 ∣ n+1 ∨ 3 ∣ n+2) ∧
    2 ∣ n*(n+1)*(n+2) ∧ 3 ∣ n*(n+1)*(n+2) ∧ 6 ∣ n*(n+1)*(n+2) := by
  have h : 2 ∣ n ∨ 2 ∣ n+1 := by omega
  have g : 3 ∣ n ∨ 3 ∣ n+1 ∨ 3 ∣ n+2 := by omega
  have h2 : 2 ∣ n*(n+1)*(n+2) := by
    apply dvd_mul_of_dvd_left
    exact h.elim (fun d => dvd_mul_of_dvd_left d _) (fun d => dvd_mul_of_dvd_right d _)
  have h3 : 3 ∣ n*(n+1)*(n+2) := by
    rcases g with d|d|d
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _
    · exact dvd_mul_of_dvd_right d _
  refine ⟨by simpa only [even_iff_two_dvd] using h,g,h2,h3,?_⟩
  exact IsCoprime.mul_dvd (show IsCoprime (2:ℤ) 3 from ⟨-1,1,by norm_num⟩) h2 h3

end Arche.Lessons.Astra.ClaimsReadingAProof1.Division
