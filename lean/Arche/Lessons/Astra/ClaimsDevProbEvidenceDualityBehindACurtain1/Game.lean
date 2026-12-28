import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbEvidenceDualityBehindACurtain1.Game
open Finset
noncomputable section

abbrev Rule := ℝ × ℝ → ℝ

/-- Each ordered pair of independent fair coin outcomes has mass 1/4.
This is its contribution to the probability of a correct answer. -/
def win (g : Rule) (t x y : ℝ) : ℝ := if g (x,y) = t then 1/4 else 0

def same (g : Rule) (t : ℝ) :=
  win g t (t-1) (t-1) + win g t (t+1) (t+1)

def different (g : Rule) (t : ℝ) :=
  win g t (t-1) (t+1) + win g t (t+1) (t-1)

def chance (g : Rule) (t : ℝ) := same g t + different g t

variable (g : Rule)

private lemma cap (t x y : ℝ) : win g t x y ≤ 1/4 := by
  unfold win
  split <;> norm_num

/-- Two consecutive parameters share a diagonal observation. A rule
cannot get credit for that observation twice. -/
private lemma shared (t : ℝ) :
    win g t (t+1) (t+1) + win g (t+2) (t+2-1) (t+2-1) ≤ 1/4 := by
  rw [show t+2-1 = t+1 by ring]
  unfold win
  split_ifs <;> linarith

lemma diagonal (K : ℕ) :
    ∑ i ∈ range K, same g (2*i) ≤ (K+1 : ℝ)/4 := by
  have aux (n : ℕ) : (∑ i ∈ range (n+1), same g (2*i)) ≤
      (n+1 : ℝ)/4 + win g (2*n) (2*n+1) (2*n+1) := by
    induction n with
    | zero =>
      simp only [sum_range_one, Nat.cast_zero, mul_zero, zero_add, same]
      exact add_le_add_left (cap g _ _ _) _
    | succ n ih =>
      rw [sum_range_succ]
      simp only [Nat.cast_succ, show 2*((n : ℝ)+1) = 2*n+2 by ring, same] at *
      linarith [shared g (2*n)]
  cases K with
  | zero => norm_num
  | succ n =>
    rw [Nat.cast_succ]
    linarith [aux n, cap g (2*n) (2*n+1) (2*n+1)]

lemma total (K : ℕ) :
    ∑ i ∈ range K, chance g (2*i) ≤ K/2 + (K+1 : ℝ)/4 := by
  have bound (t : ℝ) : different g t ≤ 1/2 := by
    unfold different
    linarith [cap g t (t-1) (t+1), cap g t (t+1) (t-1)]
  have h := Finset.sum_le_sum (s := range K) (fun i _ => bound (2*i))
  rw [sum_const, card_range, nsmul_eq_mul] at h
  simp only [chance, sum_add_distrib]
  linarith [diagonal g K]

theorem curtain (K : ℕ) (hK : 1 ≤ K) :
    ∃ i : ℕ, i < K ∧ chance g (2*i) ≤ 3/4 + 1/(4*K) := by
  by_contra! h
  have pos : 0 < (K : ℝ) := by exact_mod_cast hK
  have lt := Finset.sum_lt_sum_of_nonempty (s := range K) (nonempty_range_iff.mpr (by omega))
    (fun i hi => h i (mem_range.mp hi))
  rw [sum_const, card_range, nsmul_eq_mul] at lt
  have e : (K : ℝ) * (3/4 + 1/(4*K)) = K/2 + (K+1 : ℝ)/4 := by field_simp; ring
  exact (total g K).not_gt (e ▸ lt)

theorem arbitrarilyClose {ε : ℝ} (he : 0 < ε) : ∃ t, chance g t ≤ 3/4 + ε := by
  obtain ⟨K,h⟩ := exists_nat_gt (1/(4*ε))
  have pos : 0 < (K : ℝ) := lt_trans (by positivity) h
  have hk : 0 < K := by exact_mod_cast pos
  obtain ⟨i,_,hi⟩ := curtain g K hk
  refine ⟨2*i, hi.trans (add_le_add_right ?_ _)⟩
  rw [div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ (by positivity)] at h
  linarith

/-- The opening strategy achieves the uniform level 3/4. -/
def guess : Rule := fun p => if p.1 = p.2 then p.1 - 1 else (p.1+p.2)/2

lemma sharp (t : ℝ) : same guess t = 1/4 ∧ different guess t = 1/2 ∧ chance guess t = 3/4 := by
  have a : same guess t = 1/4 := by unfold same win guess; simp; linarith
  have b : different guess t = 1/2 := by
    norm_num [different, win, guess, show t-1 ≠ t+1 by linarith, show t+1 ≠ t-1 by linarith,
      show (t-1+(t+1))/2 = t by ring, show (t+1+(t-1))/2 = t by ring]
  exact ⟨a,b,by rw [chance,a,b]; norm_num⟩

theorem certificate (K : ℕ) (hK : 1 ≤ K) :
    (∑ i ∈ range K, same g (2*i)) ≤ (K+1 : ℝ)/4 ∧
    (∑ i ∈ range K, chance g (2*i)) ≤ K/2 + (K+1 : ℝ)/4 ∧
    (∃ i : ℕ, i < K ∧ chance g (2*i) ≤ 3/4 + 1/(4*K)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ t, chance g t ≤ 3/4 + ε) ∧
    (∀ t, same guess t = 1/4 ∧ different guess t = 1/2 ∧ chance guess t = 3/4) :=
  ⟨diagonal g K, total g K, curtain g K hK, fun _ => arbitrarilyClose g, sharp⟩

end
end Arche.Lessons.Astra.ClaimsDevProbEvidenceDualityBehindACurtain1.Game
