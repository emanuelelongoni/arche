import Arche.Lessons.Astra.AnaDensityAnalysis3.Coins

open MeasureTheory Filter Topology
open Arche.Lessons.Statistics.SharedB
open Arche.Lessons.Astra.AnaDensityAnalysis3 Coins

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureRadonNikodymWhichCoin1.Ratio

variable {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

def ratio (n k : ℕ) : ℝ := (6/5)^k * (4/5)^(n-k)

lemma multiply (a : Coin P (1/2)) {n : ℕ} (e : Fin n → Fin 2) :
    P.real (word toss e) * ratio n (ones e) = (3/5)^ones e * (2/5)^(n-ones e) := by
  rw [word_prob a,ratio,show (1:ℝ)-1/2 = 1/2 by norm_num,mul_mul_mul_comm,
    ← mul_pow, ← mul_pow]
  norm_num

theorem one (a : Coin P (1/2)) (b : Coin Q (3/5)) (e : Fin 10 → Fin 2) :
    Q.real (word toss e) = ((6/5)^ones e * (4/5)^(10-ones e)) * P.real (word toss e) := by
  rw [mul_comm,word_prob b,show (1:ℝ)-3/5 = 2/5 by norm_num]
  exact (multiply a e).symm

lemma ratio_eq {n k : ℕ} (h : k ≤ n) :
    ratio n k = (2:ℝ)^n * (3/5)^k * (1-3/5)^(n-k) := by
  rw [ratio,show (6:ℝ)/5 = 2*(3/5) by norm_num,show (4:ℝ)/5 = 2*(1-3/5) by norm_num,
    mul_pow,mul_pow,mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le h,mul_assoc]

theorem four (a : Coin P (1/2)) :
    (∀ᵐ ω ∂P, Tendsto (fun n => ratio n (ones (start n ω))) atTop (𝓝 0)) ∧
    (∀ n, (∫ ω, ratio n (ones (start n ω)) ∂P) = 1) := by
  constructor
  · filter_upwards [law a] with ω hw
    exact (Asymptotic.decay (p := 3/5) (by norm_num) (by norm_num) (by norm_num)
      (fun n => ones (start n ω)) (fun _ => ones_le _) hw).congr
        (fun _ => (ratio_eq (ones_le _)).symm)
  · intro n
    refine (expand (P := P) mt (fun e : Fin n → Fin 2 => ratio n (ones e))).trans ?_
    simp only [multiply a]
    rw [group n (fun k => (3/5)^k * (2/5)^(n-k)),
      Fin.sum_univ_eq_sum_range (fun k => (n.choose k : ℝ) * ((3/5)^k * (2/5)^(n-k)))]
    conv_rhs => rw [← one_pow n (M := ℝ), show (1:ℝ) = 3/5 + 2/5 by norm_num, add_pow]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _

end Arche.Lessons.Astra.ClaimsDevAnaMeasureRadonNikodymWhichCoin1.Ratio
