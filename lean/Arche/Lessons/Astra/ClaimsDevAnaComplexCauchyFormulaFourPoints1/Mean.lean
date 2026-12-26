import Arche.Lessons.ComplexAnalysis.Analytic
import Arche.Lessons.Next.CxPlane.RootsOfUnity


namespace Arche.Lessons.Astra.ClaimsDevAnaComplexCauchyFormulaFourPoints1.Mean

open Arche.Lessons.Next.CxPlane.RootsOfUnity
open Arche.Lessons.ComplexAnalysis.Analytic
open Metric Finset
noncomputable section

def avg (n : ℕ) (f : ℂ → ℂ) := (∑ w ∈ Ω n, f w) / (n:ℂ)

lemma monomial {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ∑ w ∈ Ω n, w^k = if n ∣ k then (n:ℂ) else 0 := by
  have e (w : ℂ) (hw : w ∈ Ω n) : w^k = w^(k % n) := by
    calc
      _ = w^(k % n + n*(k/n)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,(mem_Ω hn w).mp hw,one_pow,mul_one]
  rw [sum_congr rfl e]
  split_ifs with h
  · simp [Nat.mod_eq_zero_of_dvd h,card_Ω hn]
  · have h₀ : 0 < k % n := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero h)
    have h₁ := Nat.mod_lt k hn
    simpa using sum_zpow hn (m := (k % n : ℕ)) (by rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast h₀) (by rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast h₁)

lemma extract {n : ℕ} (hn : 0 < n) {f : ℂ → ℂ} {a : ℕ → ℂ}
    (h : ∀ w ∈ Ω n, HasSum (fun k => a k * w^k) (f w)) :
    HasSum (fun j => a ((j+1)*n)) (avg n f - a 0) := by
  have step : HasSum (fun k => if n ∣ k then a k else 0) (avg n f) := by
    refine ((hasSum_sum (s := Ω n) h).div_const (n:ℂ)).congr_fun ?_
    intro k
    rw [← mul_sum,monomial hn]
    split_ifs <;> simp [hn.ne']
  have inj : Function.Injective (fun j : ℕ => j*n) := fun _ _ e => Nat.eq_of_mul_eq_mul_right hn e
  have sub : HasSum (fun j => a (j*n)) (avg n f) := by
    have e := (inj.hasSum_iff (f := fun k => if n ∣ k then a k else 0) (by
      intro k hk
      exact ite_eq_right fun ⟨j,hj⟩ => hk ⟨j,(Nat.mul_comm _ _).trans hj.symm⟩)).mpr step
    simpa [Function.comp_def] using e
  simpa using (hasSum_nat_add_iff' 1).mpr sub


end Arche.Lessons.Astra.ClaimsDevAnaComplexCauchyFormulaFourPoints1.Mean
