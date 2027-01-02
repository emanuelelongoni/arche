import Arche.Lessons.Astra.ClaimsDevAnaFourierGibbsGettingWorse2.Peak
import Arche.Lessons.Astra.ClaimsDevAnaFourierGibbsGettingWorse2.Sums
import Arche.Lessons.Astra.ClaimsDevAnaFourierGibbsGettingWorse2.Taylor
open Real Finset
open Arche.Lessons.FourierPointwise Gibbs Kernel
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierGibbsGettingWorse2.Height
open Sums
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000
def height (n : ℕ) := s n (1/(2*((n:ℝ)+1)))
def total7 (n : ℕ) := π^0 / ((n:ℝ)+1)^1 / 1 * P0 n -
    π^2 / ((n:ℝ)+1)^3 / 6 * P2 n +
    π^4 / ((n:ℝ)+1)^5 / 120 * P4 n -
    π^6 / ((n:ℝ)+1)^7 / 5040 * P6 n +
    π^8 / ((n:ℝ)+1)^9 / 362880 * P8 n -
    π^10 / ((n:ℝ)+1)^11 / 39916800 * P10 n +
    π^12 / ((n:ℝ)+1)^13 / 6227020800 * P12 n

def term7 (n k : ℕ) := π^0 / ((n:ℝ)+1)^1 / 1 * ((k:ℝ)+1)^0 -
    π^2 / ((n:ℝ)+1)^3 / 6 * ((k:ℝ)+1)^2 +
    π^4 / ((n:ℝ)+1)^5 / 120 * ((k:ℝ)+1)^4 -
    π^6 / ((n:ℝ)+1)^7 / 5040 * ((k:ℝ)+1)^6 +
    π^8 / ((n:ℝ)+1)^9 / 362880 * ((k:ℝ)+1)^8 -
    π^10 / ((n:ℝ)+1)^11 / 39916800 * ((k:ℝ)+1)^10 +
    π^12 / ((n:ℝ)+1)^13 / 6227020800 * ((k:ℝ)+1)^12

lemma add7 (n : ℕ) : total7 n = ∑ k ∈ range n, term7 n k := by
  simp only [total7,term7,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,sum0,sum2,sum4,sum6,sum8,sum10,sum12]

def total8 (n : ℕ) := π^0 / ((n:ℝ)+1)^1 / 1 * P0 n -
    π^2 / ((n:ℝ)+1)^3 / 6 * P2 n +
    π^4 / ((n:ℝ)+1)^5 / 120 * P4 n -
    π^6 / ((n:ℝ)+1)^7 / 5040 * P6 n +
    π^8 / ((n:ℝ)+1)^9 / 362880 * P8 n -
    π^10 / ((n:ℝ)+1)^11 / 39916800 * P10 n +
    π^12 / ((n:ℝ)+1)^13 / 6227020800 * P12 n -
    π^14 / ((n:ℝ)+1)^15 / 1307674368000 * P14 n

def term8 (n k : ℕ) := π^0 / ((n:ℝ)+1)^1 / 1 * ((k:ℝ)+1)^0 -
    π^2 / ((n:ℝ)+1)^3 / 6 * ((k:ℝ)+1)^2 +
    π^4 / ((n:ℝ)+1)^5 / 120 * ((k:ℝ)+1)^4 -
    π^6 / ((n:ℝ)+1)^7 / 5040 * ((k:ℝ)+1)^6 +
    π^8 / ((n:ℝ)+1)^9 / 362880 * ((k:ℝ)+1)^8 -
    π^10 / ((n:ℝ)+1)^11 / 39916800 * ((k:ℝ)+1)^10 +
    π^12 / ((n:ℝ)+1)^13 / 6227020800 * ((k:ℝ)+1)^12 -
    π^14 / ((n:ℝ)+1)^15 / 1307674368000 * ((k:ℝ)+1)^14

lemma add8 (n : ℕ) : total8 n = ∑ k ∈ range n, term8 n k := by
  simp only [total8,term8,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,sum0,sum2,sum4,sum6,sum8,sum10,sum12,sum14]

lemma estimate (n : ℕ) : total8 n ≤ height n ∧ height n ≤ total7 n := by
  rw [height,s,sines,Finset.sum_div,add8,add7]
  constructor
  · refine sum_le_sum fun k _ => ?_
    have h := (Taylor.bounds (π*((k:ℝ)+1)/(n+1)) (by positivity)).1
    rw [show 2*π*((k:ℝ)+1)*(1/(2*(n+1))) = π*(k+1)/(n+1) by field_simp,
      ← div_mul_eq_div_div, le_div_iff₀ (by positivity)]
    unfold term8
    apply le_trans _ h
    apply le_of_eq
    generalize (n:ℝ)+1 = x
    generalize (k:ℝ)+1 = y
    simp only [div_pow]
    ring
  · refine sum_le_sum fun k _ => ?_
    have h := (Taylor.bounds (π*((k:ℝ)+1)/(n+1)) (by positivity)).2
    rw [show 2*π*((k:ℝ)+1)*(1/(2*(n+1))) = π*(k+1)/(n+1) by field_simp,
      ← div_mul_eq_div_div, div_le_iff₀ (by positivity)]
    unfold term7
    apply le_trans h
    apply le_of_eq
    generalize (n:ℝ)+1 = x
    generalize (k:ℝ)+1 = y
    simp only [div_pow]
    ring

lemma b100 : 0.5845 < height 100 ∧ height 100 < 0.5846 := by
  have lo (i : ℕ) : (3.141592:ℝ)^i ≤ π^i := by gcongr; exact pi_gt_d6.le
  have hi (i : ℕ) : π^i ≤ (3.141593:ℝ)^i := by gcongr; exact pi_lt_d6.le
  constructor
  · refine lt_of_lt_of_le ?_ (estimate 100).1
    norm_num [total8,P0,P2,P4,P6,P8,P10,P12,P14]
    linarith only [hi 2,lo 4,hi 6,lo 8,hi 10,lo 12,hi 14]
  · refine lt_of_le_of_lt (estimate 100).2 ?_
    norm_num [total7,P0,P2,P4,P6,P8,P10,P12]
    linarith only [lo 2,hi 4,lo 6,hi 8,lo 10,hi 12]

lemma b800 : 0.5888 < height 800 ∧ height 800 < 0.5889 := by
  have lo (i : ℕ) : (3.141592:ℝ)^i ≤ π^i := by gcongr; exact pi_gt_d6.le
  have hi (i : ℕ) : π^i ≤ (3.141593:ℝ)^i := by gcongr; exact pi_lt_d6.le
  constructor
  · refine lt_of_lt_of_le ?_ (estimate 800).1
    norm_num [total8,P0,P2,P4,P6,P8,P10,P12,P14]
    linarith only [hi 2,lo 4,hi 6,lo 8,hi 10,lo 12,hi 14]
  · refine lt_of_le_of_lt (estimate 800).2 ?_
    norm_num [total7,P0,P2,P4,P6,P8,P10,P12]
    linarith only [lo 2,hi 4,lo 6,hi 8,lo 10,hi 12]

def pos (n : ℕ) := 1/(2*((n:ℝ)+1))
def firstTop (n : ℕ) : Prop :=
  IsGreatest (Set.range (s n)) (height n) ∧
  StrictMonoOn (s n) (Set.Icc 0 (pos n)) ∧
  StrictAntiOn (s n) (Set.Icc (pos n) (1/(2*n+1)))

theorem certificate :
    firstTop 100 ∧ firstTop 800 ∧
    pos 100 / pos 800 = 801/101 ∧ |pos 100 / pos 800 - 8| < 1/2 ∧
    |height 100 - 0.5845| < 0.0001 ∧ |height 800 - 0.5889| < 0.0001 ∧
    |height 100 - 0.58| < 0.005 ∧ |height 800 - 0.59| < 0.005 := by
  obtain ⟨a,b⟩ := b100
  obtain ⟨c,d⟩ := b800
  refine ⟨Peak.peak 100 (by decide) (le_trans (by norm_num : 1/2 ≤ (0.5845:ℝ)) a.le),
    Peak.peak 800 (by decide) (le_trans (by norm_num : 1/2 ≤ (0.5888:ℝ)) c.le),
    by norm_num [pos], by norm_num [pos,abs_lt], ?_, ?_, ?_, ?_⟩ <;>
    rw [abs_lt] <;> constructor <;> linarith
end Arche.Lessons.Astra.ClaimsDevAnaFourierGibbsGettingWorse2.Height
