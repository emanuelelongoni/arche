import Arche.Lessons.Astra.ClaimsDevAnaFourierGibbsGettingWorse1.Peak
import Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved1.Sine
open Real Finset
open Arche.Lessons.FourierPointwise Shared Kernel Gibbs
open Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved1.Sine
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierGibbsGettingWorse1.Values

def moment (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => moment i n + (n+1)^(2*i)

lemma moments (i n : ℕ) :
    (moment i n : ℝ) = ∑ k ∈ range n, ((k:ℝ)+1)^(2*i) := by
  induction n with
  | zero => simp [moment]
  | succ n ih => rw [moment,sum_range_succ]; push_cast; rw [ih]

def approx (m n : ℕ) : ℝ := (∑ i ∈ range m,
  (-1:ℝ)^i * π^(2*i) / ((n:ℝ)+1)^(2*i) / (Nat.factorial (2*i+1)) * moment i n) / (n+1)

lemma convertSum (m n : ℕ) :
    approx m n = ∑ k ∈ range n, (∑ i ∈ range m, term i (π*(k+1)/(n+1))) / (n+1) := by
  rw [approx,← Finset.sum_div,sum_comm (s := range n)]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [moments,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [term,div_pow,mul_pow]
  ring

lemma bounds (n : ℕ) :
    approx 6 n ≤ s n (1/(2*((n:ℝ)+1))) ∧ s n (1/(2*((n:ℝ)+1))) ≤ approx 7 n := by
  rw [convertSum,convertSum,s,sines,Finset.sum_div]
  have aux (k : ℕ) :
      Real.sin (2*π*(k+1)*(1/(2*((n:ℝ)+1)))) / (k+1) / π =
      Real.sin (π*(k+1)/(n+1)) / (π*(k+1)/(n+1)) / (n+1) := by
    rw [show 2*π*(k+1)*(1/(2*((n:ℝ)+1))) = π*(k+1)/(n+1) by field_simp]
    field_simp
  simp only [aux]
  constructor
  · refine sum_le_sum fun k _ => div_le_div_of_nonneg_right ?_ (by positivity)
    rw [le_div_iff₀ (by positivity),poly]
    exact (sum_lt_sin_of_pos (by positivity) (by decide) (by decide)).le
  · refine sum_le_sum fun k _ => div_le_div_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ (by positivity),poly]
    exact (sin_lt_sum_of_pos (by positivity) (by decide)).le

set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
lemma b5 : 0.5035 < s 5 (1/(2*((5:ℝ)+1))) ∧ s 5 (1/(2*((5:ℝ)+1))) < 0.5045 := by
  have lo (i : ℕ) : (3.141592:ℝ)^i ≤ π^i := by gcongr; exact pi_gt_d6.le
  have hi (i : ℕ) : π^i ≤ (3.141593:ℝ)^i := by gcongr; exact pi_lt_d6.le
  have e0 : moment 0 5 = 5 := by decide +kernel
  have e1 : moment 1 5 = 55 := by decide +kernel
  have e2 : moment 2 5 = 979 := by decide +kernel
  have e3 : moment 3 5 = 20515 := by decide +kernel
  have e4 : moment 4 5 = 462979 := by decide +kernel
  have e5 : moment 5 5 = 10874275 := by decide +kernel
  have e6 : moment 6 5 = 261453379 := by decide +kernel
  constructor
  · refine lt_of_lt_of_le ?_ (bounds 5).1
    norm_num [approx,Finset.sum_range_succ,Nat.factorial,e0,e1,e2,e3,e4,e5]
    linarith only [hi 2,lo 4,hi 6,lo 8,hi 10]
  · refine lt_of_le_of_lt (bounds 5).2 ?_
    norm_num [approx,Finset.sum_range_succ,Nat.factorial,e0,e1,e2,e3,e4,e5,e6]
    linarith only [lo 2,hi 4,lo 6,hi 8,lo 10,hi 12]

lemma b10 : 0.5425 < s 10 (1/(2*((10:ℝ)+1))) ∧ s 10 (1/(2*((10:ℝ)+1))) < 0.5435 := by
  have lo (i : ℕ) : (3.141592:ℝ)^i ≤ π^i := by gcongr; exact pi_gt_d6.le
  have hi (i : ℕ) : π^i ≤ (3.141593:ℝ)^i := by gcongr; exact pi_lt_d6.le
  have e0 : moment 0 10 = 10 := by decide +kernel
  have e1 : moment 1 10 = 385 := by decide +kernel
  have e2 : moment 2 10 = 25333 := by decide +kernel
  have e3 : moment 3 10 = 1978405 := by decide +kernel
  have e4 : moment 4 10 = 167731333 := by decide +kernel
  have e5 : moment 5 10 = 14914341925 := by decide +kernel
  have e6 : moment 6 10 = 1367428536133 := by decide +kernel
  constructor
  · refine lt_of_lt_of_le ?_ (bounds 10).1
    norm_num [approx,Finset.sum_range_succ,Nat.factorial,e0,e1,e2,e3,e4,e5]
    linarith only [hi 2,lo 4,hi 6,lo 8,hi 10]
  · refine lt_of_le_of_lt (bounds 10).2 ?_
    norm_num [approx,Finset.sum_range_succ,Nat.factorial,e0,e1,e2,e3,e4,e5,e6]
    linarith only [lo 2,hi 4,lo 6,hi 8,lo 10,hi 12]

lemma b50 : 0.5795 < s 50 (1/(2*((50:ℝ)+1))) ∧ s 50 (1/(2*((50:ℝ)+1))) < 0.5805 := by
  have lo (i : ℕ) : (3.141592:ℝ)^i ≤ π^i := by gcongr; exact pi_gt_d6.le
  have hi (i : ℕ) : π^i ≤ (3.141593:ℝ)^i := by gcongr; exact pi_lt_d6.le
  have e0 : moment 0 50 = 50 := by decide +kernel
  have e1 : moment 1 50 = 42925 := by decide +kernel
  have e2 : moment 2 50 = 65666665 := by decide +kernel
  have e3 : moment 3 50 = 119575872025 := by decide +kernel
  have e4 : moment 4 50 = 237065826416665 := by decide +kernel
  have e5 : moment 5 50 = 494346993683649625 := by decide +kernel
  have e6 : moment 6 50 = 1065951950571313280665 := by decide +kernel
  constructor
  · refine lt_of_lt_of_le ?_ (bounds 50).1
    norm_num [approx,Finset.sum_range_succ,Nat.factorial,e0,e1,e2,e3,e4,e5]
    linarith only [hi 2,lo 4,hi 6,lo 8,hi 10]
  · refine lt_of_le_of_lt (bounds 50).2 ?_
    norm_num [approx,Finset.sum_range_succ,Nat.factorial,e0,e1,e2,e3,e4,e5,e6]
    linarith only [lo 2,hi 4,lo 6,hi 8,lo 10,hi 12]

def InBand (n : ℕ) (l u : ℝ) := ∃ y, IsGreatest (Set.range (s n)) y ∧ l < y ∧ y < u

lemma band {n : ℕ} {l u : ℝ} (hn : 1 ≤ n) (hl : 1/2 ≤ l)
    (h : l < s n (1/(2*((n:ℝ)+1))) ∧ s n (1/(2*((n:ℝ)+1))) < u) :
    InBand n l u := ⟨_,Peak.peak n hn (hl.trans h.1.le),h⟩

theorem certificate :
    InBand 5 0.5035 0.5045 ∧ InBand 10 0.5425 0.5435 ∧ InBand 50 0.5795 0.5805 :=
  ⟨band (by decide) (by norm_num) b5,band (by decide) (by norm_num) b10,
    band (by decide) (by norm_num) b50⟩
end Arche.Lessons.Astra.ClaimsDevAnaFourierGibbsGettingWorse1.Values
