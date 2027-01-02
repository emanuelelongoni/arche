import Arche.Lessons.Next.N14Return.Overlap
import Arche.Lessons.Next.N14Return.Times

/-! A set of times with longer and longer runs is unavoidable. -/

open MeasureTheory Set
namespace Arche.Lessons.Next.N14Return.LongRuns

/-- `ana.recurrence.long-runs.proof`. If a set `R` of positive integers contains for every `g ≥ 1` some
`g` successive integers `t, …, t + g - 1`, then `R` is unavoidable. -/
theorem long_runs {R : Set ℕ} (positive : ∀ n ∈ R, 1 ≤ n)
    (runs : ∀ g ≥ 1, ∃ t, ∀ n, t ≤ n → n ≤ t+g-1 → n ∈ R) : Times.Unavoidable R := by
  intro X _ μ _ T hT A mA pos
  have a0 : 0 < μ.real A := ENNReal.toReal_pos pos.ne' (measure_ne_top μ A)
  -- Khinchin's theorem with `ε = a²/2`
  obtain ⟨g, hg, gap⟩ := Overlap.overlap.2 T A (μ.real A) (μ.real A^2/2) hT mA rfl (by positivity)
  obtain ⟨t, run⟩ := runs g hg
  have ht : 1 ≤ t := positive t (run t le_rfl (by omega))
  obtain ⟨n, low, high, big⟩ := gap t ht
  refine ⟨n, run n low high, ?_⟩
  have : 0 < μ.real (A ∩ T^[n] ⁻¹' A) := by
    have : 0 < μ.real A^2 := by positivity
    linarith
  exact (ENNReal.toReal_pos_iff.mp this).1

/-- The remark: the numbers `10^j + i` with `1 ≤ i ≤ j` form such a set. -/
theorem powers_of_ten : Times.Unavoidable {n | ∃ i j, 1 ≤ i ∧ i ≤ j ∧ n = 10^j+i} := by
  refine long_runs ?_ fun g _ => ⟨10^g+1, fun n low high => ⟨n-10^g, g, ?_⟩⟩
  · rintro _ ⟨i, j, hi, -, rfl⟩
    exact hi.trans (Nat.le_add_left i _)
  · generalize 10^g = b at low high ⊢
    omega

/-- The remark: in this example the runs are as rare as the powers of ten. Between the run of `j` and
the run of `j + 1` there is no member. -/
theorem rare {j n : ℕ} (low : 10^j+j < n) (high : n ≤ 10^(j+1)) :
    ¬ ∃ i j, 1 ≤ i ∧ i ≤ j ∧ n = 10^j+i := by
  rintro ⟨i, k, hi, hk, rfl⟩
  rcases le_or_gt k j with h | h
  · have : 10^k ≤ 10^j := Nat.pow_le_pow_right (by norm_num) h
    omega
  · have : 10^(j+1) ≤ 10^k := Nat.pow_le_pow_right (by norm_num) h
    omega

end Arche.Lessons.Next.N14Return.LongRuns
