import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Tails

open Filter Finset
noncomputable section

def j (z : ℝ) (n : ℕ) : ℝ := (-z)^n / (n.factorial : ℝ)^2
def h (z : ℝ) (n : ℕ) : ℝ := j z n * (harmonic n : ℝ)
def bound (u : ℕ → ℝ) : Prop := Summable u ∧
    (∑ n ∈ range 62, u n) ≤ (∑' n, u n) ∧ (∑' n, u n) ≤ ∑ n ∈ range 61, u n

private lemma alt (u : ℕ → ℝ) (nonneg : ∀ n, 60 ≤ n → 0 ≤ u n)
    (shrink : ∀ n, 60 ≤ n → u (n+1) ≤ (1/2)*u n) :
    bound (fun n => (-1)^n * u n) := by
  have su : Summable u := by
    apply summable_of_ratio_norm_eventually_le (r := 1/2) (by norm_num)
    filter_upwards [eventually_ge_atTop 60] with n hn
    rw [Real.norm_of_nonneg (nonneg _ (by omega)), Real.norm_of_nonneg (nonneg _ hn)]
    exact shrink n hn
  let v : ℕ → ℝ := fun n => (-1)^n * u n
  have sv : Summable v := su.alternating
  refine ⟨sv,?_⟩
  let w : ℕ → ℝ := fun n => u (n+60)
  have sw : Summable w := (summable_nat_add_iff 60).mpr su
  have anti : Antitone w := by
    apply antitone_nat_of_succ_le
    intro n
    change u (n+1+60) ≤ u (n+60)
    rw [show n+1+60 = n+60+1 by omega]
    exact (shrink _ (by omega)).trans (by linarith [nonneg (n+60) (by omega)])
  have lower := anti.alternating_series_le_tendsto sw.tendsto_alternating_series_tsum 1
  have upper := anti.tendsto_le_alternating_series sw.tendsto_alternating_series_tsum 0
  have eq (n : ℕ) : (-1)^n * w n = v (n+60) := by norm_num [v, w, pow_add]
  simp_rw [eq] at lower upper
  have split (m : ℕ) :
      ∑ n ∈ range (60+m), v n = (∑ n ∈ range 60, v n) + ∑ n ∈ range m, v (n+60) := by
    rw [sum_range_add]
    simp [Nat.add_comm 60]
  change (∑ n ∈ range (60+2), v n) ≤ (∑' n, v n) ∧
    (∑' n, v n) ≤ ∑ n ∈ range (60+1), v n
  rw [split, split, ← sv.sum_add_tsum_nat_add 60]
  exact ⟨add_le_add_right lower _, add_le_add_right upper _⟩

private lemma harmonic_one (n : ℕ) (hn : 1 ≤ n) : 1 ≤ (harmonic n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [harmonic_succ, harmonic_zero]
  | succ n _ ih =>
    rw [harmonic_succ]
    push_cast
    exact ih.trans (le_add_of_nonneg_right (by positivity))

theorem tails (z : ℝ) (hz : 0 < z) (hz' : z < 95) : bound (j z) ∧ bound (h z) := by
  let f (n : ℕ) := z^n / (n.factorial : ℝ)^2
  have pos (n) : 0 ≤ f n := by unfold f; positivity
  have shrink (n : ℕ) (hn : 60 ≤ n) : f (n+1) ≤ (1/4)*f n := by
    have nn : (60:ℝ) ≤ n := by exact_mod_cast hn
    have less : z / ((n:ℝ)+1)^2 ≤ 1/4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    calc
      _ = z / ((n:ℝ)+1)^2 * f n := by
        simp only [f, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
          pow_succ z n]
        rw [div_mul_div_comm, mul_pow, mul_comm (z^n)]
      _ ≤ _ := mul_le_mul_of_nonneg_right less (pos n)
  have ej (n) : j z n = (-1)^n * f n := by
    rw [j, neg_pow, mul_div_assoc]
  constructor
  · rw [show j z = _ from funext ej]
    exact alt f (fun n _ => pos n) (fun n hn =>
      (shrink n hn).trans (mul_le_mul_of_nonneg_right (by norm_num) (pos n)))
  let g (n : ℕ) := f n * (harmonic n : ℝ)
  have eh : h z = fun n => (-1)^n * g n := by
    funext n
    rw [h, ej, mul_assoc]
  rw [eh]
  apply alt
  · intro n hn
    exact mul_nonneg (pos n) (le_trans zero_le_one (harmonic_one n (by omega)))
  intro n hn
  have a := harmonic_one n (by omega)
  have b : (harmonic (n+1) : ℝ) ≤ 2 * (harmonic n : ℝ) := by
    rw [harmonic_succ]
    push_cast
    have h' : ((n:ℝ)+1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by simp)
    linarith
  calc
    g (n+1) ≤ f (n+1) * (2 * (harmonic n : ℝ)) := mul_le_mul_of_nonneg_left b (pos _)
    _ ≤ (1/4)*f n * (2 * (harmonic n : ℝ)) :=
      mul_le_mul_of_nonneg_right (shrink n hn) (by linarith)
    _ = (1/2)*g n := by unfold g; ring

end
end Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Tails
