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

#check Finset.sum_range_add
#check tsum_eq_sum
#check Real.tendsto_sqrt_atTop
#check Real.sqrt_eq_rpow
#check isLittleO_log_rpow_rpow_atTop
#check tendsto_of_tendsto_of_tendsto_of_le_of_le'
#check Real.rpow_le_rpow_of_exponent_le
end
end Arche.Lessons.Astra.ClaimsDevNtOscillationLittlewoodNoTable2.Squares
