import Mathlib

namespace Arche.Lessons.Astra.TreatisesNew.Squares

inductive Ends : ℕ → ℕ → ℕ → Prop
  | stop (a) : Ends a 0 a
  | cut {a b d} : 0 < b → Ends b (a % b) d → Ends a b d

theorem arithmetic (a b : ℕ) :
    Ends a b (a.gcd b) ∧ (∃ x y : ℤ, (a.gcd b : ℤ) = a*x + b*y) ∧
    (∀ p : ℕ, p.Prime → p ∣ a*b → p ∣ a ∨ p ∣ b) ∧
    (a ≠ 0 → ∃ l : List ℕ, l.prod = a ∧ (∀ p ∈ l, Nat.Prime p) ∧
      ∀ m : List ℕ, m.prod = a → (∀ p ∈ m, Nat.Prime p) → m.Perm l) := by
  refine ⟨?_, ⟨_, _, Nat.gcd_eq_gcd_ab a b⟩, fun _ hp => hp.dvd_mul.mp, fun ha =>
    ⟨_, Nat.prod_primeFactorsList ha, fun _ h => Nat.prime_of_mem_primeFactorsList h,
      fun _ h hp => Nat.primeFactorsList_unique h hp⟩⟩
  induction b, a using Nat.gcd.induction with
  | H0 a => simpa using Ends.stop a
  | H1 b a hb ih =>
    rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
    exact Ends.cut hb ih

open Real

theorem digits :
    (3 + 1 / (7 + 1 / (15 + 1 / (1 : ℝ)))) = 355/113 ∧
    ∃ x : ℝ, 292 < x ∧ x < 293 ∧
      π = 3 + 1 / (7 + 1 / (15 + 1 / (1 + 1 / x))) ∧ |π - 355/113| < 0.0000003 := by
  have l := pi_gt_d20
  have u := pi_lt_d20
  have h : 0 < 355 - 113*π := by linarith
  have t : 0 < 106*π - 333 := by linarith
  refine ⟨by norm_num, (106*π-333)/(355-113*π), (lt_div_iff₀ h).mpr (by linarith),
    (div_lt_iff₀ h).mpr (by linarith), ?_, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  have h₁ : 0 < 22 - 7*π := by linarith
  have h₂ : 0 < π - 3 := by linarith
  have a : 1 + 1 / ((106*π-333)/(355-113*π)) = (22-7*π)/(106*π-333) := by field_simp; ring
  have b : 15 + 1 / ((22-7*π)/(106*π-333)) = (π-3)/(22-7*π) := by field_simp; ring
  have c : 7 + 1 / ((π-3)/(22-7*π)) = 1/(π-3) := by field_simp; ring
  rw [a,b,c,one_div_one_div]
  ring

theorem error (p q r s x : ℝ) (hq : 0 < q) (hs : 0 ≤ s) (hx : 0 < x)
    (det : |p*s-r*q| = 1) :
    |(x*p+r)/(x*q+s) - p/q| ≤ 1/(x*q^2) := by
  have e : (x*p+r)/(x*q+s) - p/q = -(p*s-r*q)/(q*(x*q+s)) := by
    field_simp
    ring
  rw [e, abs_div, abs_neg, det, abs_of_pos (by positivity : 0 < q*(x*q+s))]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith [mul_nonneg hq.le hs])

end Arche.Lessons.Astra.TreatisesNew.Squares
