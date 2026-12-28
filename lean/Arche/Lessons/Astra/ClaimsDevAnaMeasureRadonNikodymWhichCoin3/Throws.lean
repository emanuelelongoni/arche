import Arche.Lessons.Astra.AnaDensityAnalysis3.Coins
import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureRadonNikodymWhichCoin3.Throws

open MeasureTheory Filter Topology Real
open Arche.Lessons.Statistics.SharedB
open Arche.Lessons.Astra.AnaDensityAnalysis3 Coins

noncomputable def likelihood (p : ℝ) (n k : ℕ) :=
  (2*p)^k * (2*(1-p))^(n-k)

private lemma strict {x : ℝ} (hx : 0 < x) (hne : x ≠ 1/2) :
    x - 1/2 < x * log (2*x) := by
  have e := log_lt_sub_one_of_pos (show 0 < (2*x)⁻¹ by positivity)
    (by intro h; rw [inv_eq_one] at h; apply hne; linarith)
  rw [log_inv] at e
  have cancel : x * (2*x)⁻¹ = 1/2 := by field_simp
  linarith [mul_lt_mul_of_pos_left e hx]

theorem certificate {p : ℝ} (hp : 0 < p) (hl : p < 1) (hne : p ≠ 1/2)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    (Coin P (1/2) →
      (∀ᵐ ω ∂P, Tendsto (fun n => likelihood p n (ones (start n ω))) atTop (𝓝 0)) ∧
      (∀ n, (∫ ω, likelihood p n (ones (start n ω)) ∂P) = 1)) ∧
    (Coin P p →
      ∀ᵐ ω ∂P, Tendsto (fun n => likelihood p n (ones (start n ω))) atTop atTop) := by
  have hq := sub_pos.mpr hl
  constructor
  · intro fair
    constructor
    · filter_upwards [law fair] with ω hw
      refine (Asymptotic.decay hp hl hne (fun n => ones (start n ω))
        (fun _ => ones_le _) hw).congr fun n => ?_
      dsimp [likelihood]
      rw [mul_pow,mul_pow,mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le (ones_le _),mul_assoc]
    · intro n
      have mass (e : Fin n → Fin 2) :
          P.real (word toss e) * likelihood p n (ones e) = p^ones e * (1-p)^(n-ones e) := by
        rw [word_prob fair,likelihood,show (1:ℝ)-1/2 = 1/2 by norm_num,
          mul_mul_mul_comm, ← mul_pow, ← mul_pow]
        simp
      refine (expand (P := P) Coins.mt (fun e : Fin n → Fin 2 => likelihood p n (ones e))).trans ?_
      simp only [mass]
      rw [group n (fun k => p^k * (1-p)^(n-k)),
        Fin.sum_univ_eq_sum_range (fun k => (n.choose k : ℝ) * (p^k * (1-p)^(n-k)))]
      conv_rhs => rw [← one_pow n (M := ℝ), show (1:ℝ) = p + (1-p) by ring, add_pow]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · intro biased
    filter_upwards [law biased] with ω hw
    let rate (x : ℝ) := x * log (2*p) + (1-x) * log (2*(1-p))
    have pos : 0 < rate p := by
      unfold rate
      linarith [strict hp hne,strict hq (by intro h; apply hne; linarith)]
    have freq : Tendsto (fun n => Coins.average n ω) atTop (𝓝 p) := hw
    have lim : Tendsto (fun n => rate (Coins.average n ω)) atTop (𝓝 (rate p)) :=
      (show Continuous rate by unfold rate; fun_prop).continuousAt.tendsto.comp freq
    refine (Real.tendsto_exp_atTop.comp (lim.pos_mul_atTop pos
      (tendsto_natCast_atTop_atTop (R := ℝ)))).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have nn : 0 < (n : ℝ) := by exact_mod_cast hn
    change exp (rate (Coins.average n ω) * n) = likelihood p n (ones (start n ω))
    have e : rate (Coins.average n ω) * n = log (likelihood p n (ones (start n ω))) := by
      unfold likelihood
      rw [log_mul (by positivity) (by positivity),log_pow,log_pow,Nat.cast_sub (ones_le _)]
      unfold rate Coins.average
      field_simp
    rw [e,exp_log (by unfold likelihood; positivity)]
end Arche.Lessons.Astra.ClaimsDevAnaMeasureRadonNikodymWhichCoin3.Throws
