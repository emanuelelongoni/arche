import Mathlib
namespace Arche.Lessons.Astra.ClaimsToAlgebra1.Dice
open Polynomial
noncomputable section

def ordinary : ℤ[X] := X + X^2 + X^3 + X^4 + X^5 + X^6
def small : ℤ[X] := X + 2*X^2 + 2*X^3 + X^4
def large : ℤ[X] := X + X^3 + X^4 + X^5 + X^6 + X^8

private def P := cyclotomic 2 ℤ
private def Q := cyclotomic 3 ℤ
private def R := cyclotomic 6 ℤ

private lemma splitPair {a b p q : ℤ[X]} (hp : Prime p)
    (ha : ¬ (p.eval 1)^2 ∣ a.eval 1) (hb : ¬ (p.eval 1)^2 ∣ b.eval 1)
    (he : a*b = (p*q)^2) :
    ∃ c d, a = p*c ∧ b = p*d ∧ c*d = q^2 := by
  have h : p^2 ∣ a*b := by rw [he, mul_pow]; exact dvd_mul_right _ _
  have h' {f : ℤ[X]} (hd : p^2 ∣ f) : (p.eval 1)^2 ∣ f.eval 1 := by
    obtain ⟨r, rfl⟩ := hd
    simp [eval_mul, eval_pow]
  have hac : p ∣ a := by
    by_contra hn
    exact hb (h' (hp.pow_dvd_of_dvd_mul_left 2 hn h))
  have hbd : p ∣ b := by
    by_contra hn
    exact ha (h' (hp.pow_dvd_of_dvd_mul_right 2 hn h))
  obtain ⟨c, rfl⟩ := hac
  obtain ⟨d, rfl⟩ := hbd
  refine ⟨c, d, rfl, rfl, mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero) ?_⟩
  linear_combination he

private lemma residual {a b : ℤ[X]} (ha : a.eval 1 = 1) (he : a*b = R^2) :
    ∃ n ≤ 2, a = R^n ∧ b = R^(2-n) := by
  have hp : Prime R := (cyclotomic.irreducible (by decide : 0 < 6)).prime
  obtain ⟨n,hn, u, hu⟩ := (dvd_prime_pow hp 2).mp (show a ∣ R^2 from ⟨b, he.symm⟩)
  obtain ⟨r,_,hr⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [← hr] at hu
  have hR : R.eval 1 = 1 := by norm_num [R, cyclotomic_six]
  have hv := congrArg (eval (1 : ℤ)) hu
  simp [eval_mul, eval_pow, hR, ha] at hv
  rw [hv, map_one, mul_one] at hu
  refine ⟨n, hn, hu, mul_left_cancel₀ (pow_ne_zero n hp.ne_zero) ?_⟩
  rw [← pow_add, Nat.add_sub_of_le hn, ← he, hu]

theorem examplePair : small.eval 0 = 0 ∧ large.eval 0 = 0 ∧ small.eval 1 = 6 ∧
    large.eval 1 = 6 ∧ small * large = ordinary^2 := by
  norm_num [small, large, ordinary]
  ring

theorem certificate (a b : ℤ[X]) (ha : a.eval 0 = 0) (hb : b.eval 0 = 0)
    (ha' : a.eval 1 = 6) (hb' : b.eval 1 = 6) (h : a*b = ordinary^2) :
    (a = ordinary ∧ b = ordinary) ∨ (a = small ∧ b = large) ∨ (a = large ∧ b = small) := by
  have h₀ : ordinary = X * (P * (Q * R)) := by
    unfold ordinary P Q R
    rw [cyclotomic_two, cyclotomic_three, cyclotomic_six]
    ring
  obtain ⟨c, rfl⟩ := (X_dvd_iff (f := a)).mpr (by rw [coeff_zero_eq_eval_zero]; exact ha)
  obtain ⟨d, rfl⟩ := (X_dvd_iff (f := b)).mpr (by rw [coeff_zero_eq_eval_zero]; exact hb)
  simp only [eval_mul, eval_X, one_mul] at ha' hb'
  have he : c*d = (P * (Q * R))^2 := by
    rw [h₀] at h
    apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R := ℤ)))
    linear_combination h
  have hp : Prime P := (cyclotomic.irreducible (by decide : 0 < 2)).prime
  have hq : Prime Q := (cyclotomic.irreducible (by decide : 0 < 3)).prime
  have hP : P.eval 1 = 2 := by norm_num [P, cyclotomic_two]
  have hQ : Q.eval 1 = 3 := by norm_num [Q, cyclotomic_three]
  obtain ⟨e, f, rfl, rfl, he'⟩ := splitPair hp (by rw [hP, ha']; decide)
    (by rw [hP, hb']; decide) he
  rw [eval_mul, hP] at ha' hb'
  obtain ⟨g, j, rfl, rfl, he''⟩ := splitPair hq (by rw [hQ]; omega) (by rw [hQ]; omega) he'
  rw [eval_mul, hQ] at ha'
  obtain ⟨n, hn, rfl, rfl⟩ := residual (by omega) he''
  have h₁ : X * (P * (Q * R^0)) = small := by
    simp only [P, Q, small, cyclotomic_two, cyclotomic_three]
    ring
  have h₂ : X * (P * (Q * R^2)) = large := by
    simp only [P, Q, R, large, cyclotomic_two, cyclotomic_three, cyclotomic_six]
    ring
  interval_cases n
  · exact Or.inr (Or.inl ⟨h₁,h₂⟩)
  · exact Or.inl (by simp [h₀])
  · exact Or.inr (Or.inr ⟨h₂,h₁⟩)

end
end Arche.Lessons.Astra.ClaimsToAlgebra1.Dice
