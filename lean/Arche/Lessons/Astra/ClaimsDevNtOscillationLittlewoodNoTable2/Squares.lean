import Arche.Developments.Treatises.Primes

namespace Arche.Lessons.Astra.ClaimsDevNtOscillationLittlewoodNoTable2.Squares

noncomputable section
open Real Filter Finset Topology

def count (x : ℝ) := (⌊x⌋₊.primeCounting : ℝ)
def weight (x : ℝ) (k : ℕ) := count (x ^ (1 / (k : ℝ))) / k
def weighted (x : ℝ) := ∑' i : ℕ, weight x (i+1)
def cutoff (x : ℝ) := ⌊log x / log 2⌋₊
def tail (x : ℝ) := ∑ i ∈ range (cutoff x), weight x (i+3)

lemma upper {x : ℝ} (h : 0 ≤ x) : count x ≤ x := by
  have e : Nat.primesLE ⌊x⌋₊ ⊆ Icc 1 ⌊x⌋₊ := fun _ hp =>
    mem_Icc.mpr ⟨(Nat.one_lt_of_mem_primesLE hp).le,Nat.le_of_mem_primesLE hp⟩
  have a := card_le_card e
  rw [Nat.primesLE_card_eq_primeCounting,Nat.card_Icc] at a
  exact le_trans (Nat.cast_le.mpr (by omega : ⌊x⌋₊.primeCounting ≤ ⌊x⌋₊)) (Nat.floor_le h)

lemma stops {x : ℝ} (hx : 1 < x) {k : ℕ} (hk : cutoff x < k) :
    weight x k = 0 := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hp : 0 < x := by linarith
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have lt : log x / log 2 < k := (Nat.lt_floor_add_one _).trans_le (by
    unfold cutoff at hk
    exact_mod_cast hk)
  have e : x ^ (1/(k:ℝ)) < 2 := by
    rw [← log_lt_log_iff (by positivity) (by norm_num), log_rpow hp]
    rw [div_lt_iff₀ h2] at lt
    field_simp
    nlinarith
  have a : ⌊x ^ (1/(k:ℝ))⌋₊ < 2 := (Nat.floor_lt (by positivity)).mpr (by simpa using e)
  unfold weight count
  rw [Nat.primeCounting_eq_zero_iff.mpr (by omega)]
  simp

lemma parts {x : ℝ} (hx : 1 < x) :
    weighted x - count x = count (√x) / 2 + tail x := by
  unfold weighted
  rw [tsum_eq_sum (s := range (2 + cutoff x)) (by
    intro b hb; rw [mem_range] at hb; exact stops hx (by omega)),sum_range_add]
  have e : ∀ i : ℕ, 2+i+1 = i+3 := by omega
  simp only [e, ← tail]
  norm_num [sum_range_succ,weight,sqrt_eq_rpow,tail]
  ring

lemma bounds {x : ℝ} (hx : 1 < x) :
    0 ≤ tail x ∧ tail x ≤ log x / log 2 * x ^ (1/3 : ℝ) := by
  have hp : 0 < x := by linarith
  constructor
  · exact sum_nonneg fun i _ => by unfold weight count; positivity
  have a (i : ℕ) : weight x (i+3) ≤ x ^ (1/3 : ℝ) := by
    have e : (3:ℝ) ≤ ↑(i+3 : ℕ) := by push_cast; linarith
    exact (div_le_self (by unfold count; positivity) (by linarith : (1:ℝ) ≤ ↑(i+3 : ℕ))).trans
      ((upper (by positivity)).trans (rpow_le_rpow_of_exponent_le hx.le
        (one_div_le_one_div_of_le (by norm_num) e)))
  calc
    _ ≤ ∑ _i ∈ range (cutoff x), x ^ (1/3 : ℝ) := sum_le_sum (fun i _ => a i)
    _ = (cutoff x : ℝ) * x ^ (1/3 : ℝ) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Nat.floor_le (div_nonneg (log_pos hx).le (log_pos (by norm_num)).le)) (by positivity)
end
end Arche.Lessons.Astra.ClaimsDevNtOscillationLittlewoodNoTable2.Squares
