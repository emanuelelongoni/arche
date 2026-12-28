import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsRaoBlackwellLargestTicket1.Moments

open Finset
noncomputable section

-- Index i denotes the ticket numbered i + 1.
def draws (N : ℕ) := (range N).powersetCard 4
def estimate (s : Finset ℕ) : ℝ := 2 * ((∑ i ∈ s, ((i : ℝ) + 1)) / 4) - 1

def v (N i : ℕ) : ℝ := 2 * ((i : ℝ) + 1) - (N + 1)
def total (N : ℕ) (s : Finset ℕ) := ∑ i ∈ s, v N i

lemma center (N : ℕ) {s} (hs : s ∈ draws N) : estimate s - N = total N s / 4 := by
  simp only [estimate, total, v, sum_sub_distrib, ← mul_sum, sum_const,
    (mem_powersetCard.mp hs).2, nsmul_eq_mul]
  push_cast
  ring

lemma population (N : ℕ) :
    (∑ i ∈ range N, v N i) = 0 ∧
    (∑ i ∈ range N, v N i ^ 2) = N * ((N : ℝ) - 1) * (N + 1) / 3 := by
  induction N with
  | zero => simp
  | succ n ih =>
    have a (i : ℕ) : v (n+1) i = v n i - 1 := by unfold v; push_cast; ring
    have b (i : ℕ) : v (n+1) i ^ 2 = v n i ^ 2 - 2 * v n i + 1 := by rw [a]; ring
    have c : v (n+1) n = n := by unfold v; push_cast; ring
    constructor
    · rw [sum_range_succ, c]
      simp [a, sum_sub_distrib, ih.1]
    · rw [sum_range_succ, c]
      simp only [b, sum_add_distrib, sum_sub_distrib, ← mul_sum, ih.1, ih.2, sum_const,
        card_range, nsmul_eq_mul]
      push_cast
      ring

lemma weighted (N : ℕ) (w : Finset ℕ → ℝ) :
    (∑ s ∈ draws N, total N s * w s) =
      ∑ i ∈ range N, v N i * ∑ s ∈ (draws N).filter (i ∈ ·), w s := by
  simp_rw [sum_filter, mul_sum]
  rw [sum_comm (s := range N)]
  apply sum_congr rfl
  intro s hs
  simp only [total, sum_mul, mul_ite, mul_zero]
  exact (sum_subset ((mem_powersetCard.mp hs).1) (f := fun i => if i ∈ s then v N i * w s else 0)
    (fun i _ h => ite_eq_right h)) ▸ by simp

lemma single (N i : ℕ) (hi : i ∈ range N) :
    ((draws N).filter (i ∈ ·)).card = (N-1).choose 3 := by
  simpa [draws] using card_filter_powersetCard_subset {i} (range N) 4
    (by simpa using hi) (by simp)

lemma pair (N i j : ℕ) (hi : i ∈ range N) (hj : j ∈ range N) :
    (∑ s ∈ (draws N).filter (j ∈ ·), if i ∈ s then (1 : ℝ) else 0) =
      ((N-2).choose 2 : ℝ) +
      if i = j then ((N-1).choose 3 : ℝ) - (N-2).choose 2 else 0 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_filter]
  by_cases h : i = j
  · subst j
    simp [single N i hi]
  · have h2 := card_filter_powersetCard_subset {j,i} (range N) 4
      (by simp [Finset.insert_subset_iff, hi,hj]) (by simp [Ne.symm h])
    simp [Finset.insert_subset_iff, Ne.symm h] at h2
    simpa [h, draws] using congrArg Nat.cast (α := ℕ) (β := ℝ) h2

lemma single_total (N i : ℕ) (hi : i ∈ range N) :
    (∑ s ∈ (draws N).filter (i ∈ ·), total N s) =
      v N i * (((N-1).choose 3 : ℝ) - (N-2).choose 2) := by
  have h := weighted N (fun s => if i ∈ s then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [sum_filter, h]
  calc
    _ = ∑ j ∈ range N, v N j * (((N-2).choose 2 : ℝ) +
        if i = j then ((N-1).choose 3 : ℝ) - (N-2).choose 2 else 0) :=
      sum_congr rfl (fun j hj => by rw [pair N i j hi hj])
    _ = _ := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, (population N).1, zero_mul,
        zero_add, mul_ite, mul_zero]
      simp [hi]

lemma reduction (N : ℕ) (hN : 4 ≤ N) :
    (N : ℝ) * (N-1) * (((N-1).choose 3 : ℝ) - (N-2).choose 2) =
      4 * (N.choose 4 : ℝ) * (N-4) := by
  have h := Nat.add_one_mul_choose_eq (N-1) 3
  have g := Nat.add_one_mul_choose_eq (N-2) 2
  rw [show N-1+1=N by omega] at h
  rw [show N-2+1=N-1 by omega] at g
  have a : (N : ℝ) * (N-1).choose 3 = (N.choose 4 : ℝ) * 4 := by exact_mod_cast h
  have b : (N-1 : ℕ) * ((N-2).choose 2 : ℝ) = ((N-1).choose 3 : ℝ) * 3 := by
    exact_mod_cast g
  rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at b
  linear_combination ((N : ℝ)-4) * a - (N : ℝ) * b

theorem moments (N : ℕ) (hN : 4 ≤ N) :
    (∑ s ∈ draws N, estimate s) / (draws N).card = N ∧
    (∑ s ∈ draws N, (estimate s - N)^2) / (draws N).card =
      ((N : ℝ)+1)*(N-4)/12 := by
  have card : (draws N).card = N.choose 4 := by simp [draws]
  have hn : ((draws N).card : ℝ) ≠ 0 := by
    rw [card]
    exact_mod_cast (Nat.choose_pos hN).ne'
  constructor
  · have z : (∑ s ∈ draws N, total N s) = 0 := by
      calc
        _ = ∑ i ∈ range N, v N i * ∑ _s ∈ (draws N).filter (i ∈ ·), (1 : ℝ) := by
          simpa only [mul_one] using weighted N (fun _ => 1)
        _ = ∑ i ∈ range N, v N i * ((N-1).choose 3 : ℝ) := by
          exact sum_congr rfl fun i hi => by simp [single N i hi]
        _ = 0 := by rw [← sum_mul, (population N).1, zero_mul]
    have centered : ∑ s ∈ draws N, (estimate s - N) = 0 := by
      rw [sum_congr rfl (fun s hs => center N hs), ← sum_div, z, zero_div]
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sub_eq_zero] at centered
    rw [div_eq_iff hn, centered, mul_comm]
  · have ss : (∑ s ∈ draws N, total N s ^ 2) =
        (N * ((N : ℝ)-1) * (N+1) / 3) * (((N-1).choose 3 : ℝ) - (N-2).choose 2) := by
      simp_rw [sq]
      rw [weighted N (total N), ← (population N).2, sum_mul]
      exact sum_congr rfl fun i hi => by rw [single_total N i hi, sq, mul_assoc]
    rw [div_eq_iff hn, card]
    rw [sum_congr rfl (s₁ := draws N)
      (fun s hs => congrArg (fun x : ℝ => x^2) (center N hs))]
    simp only [div_pow, ← sum_div, ss]
    linear_combination ((N : ℝ)+1)/48 * reduction N hN

end
end Arche.Lessons.Astra.ClaimsDevProbStatisticsRaoBlackwellLargestTicket1.Moments
