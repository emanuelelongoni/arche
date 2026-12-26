import Arche.Lessons.Next.N12Averages.Shared

/-!
# Averages of bounded variables settle

The variables are numbered from `0`. `S X n` is the sum of the first `n` variables.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Averages.Bounded
open _root_.MeasureTheory ProbabilityTheory Set Filter Topology
open Arche.Lessons.Next.N12Averages.Shared

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
  {m c : ℝ}

/-- `|m| ≤ c`. -/
lemma mean_le (hm : ∀ i, ∫ ω, X i ω ∂P = m) (hc : ∀ i ω, |X i ω| ≤ c) : |m| ≤ c := by
  have := norm_integral_le_of_norm_le_const (μ := P) (f := X 0) (C := c) (ae_of_all _ (hc 0))
  simpa [hm] using this

/-- The variables `Y_i = X_i - m` have the expectation `0`, and
`E(Y_i²) = E(X_i²) - m² ≤ c²`. -/
lemma centred (meas : ∀ i, Measurable (X i)) (ind : Pairwise fun i j => IndepFun (X i) (X j) P)
    (hm : ∀ i, ∫ ω, X i ω ∂P = m) (hc : ∀ i ω, |X i ω| ≤ c) :
    Centred P (fun i ω => X i ω - m) (c ^ 2) := by
  have mem (i : ℕ) : MemLp (X i) 2 P :=
    MemLp.of_bound (meas i).aestronglyMeasurable c (ae_of_all _ (hc i))
  have int (i : ℕ) : Integrable (X i) P := (mem i).integrable (by norm_num)
  refine ⟨fun i => (mem i).sub (memLp_const m), fun i j ij => ?_, fun i => ?_, fun i => ?_⟩
  · exact (ind ij).comp (measurable_id.sub_const m) (measurable_id.sub_const m)
  · rw [integral_sub (int i) (integrable_const _), hm]; simp
  · have e : ∫ ω, (X i ω - m) ^ 2 ∂P = ∫ ω, X i ω ^ 2 ∂P - m ^ 2 := by
      have (ω : Ω) : (X i ω - m) ^ 2 = X i ω ^ 2 - (2 * m * X i ω - m ^ 2) := by ring
      simp_rw [this]
      have i2 : Integrable (fun ω => 2 * m * X i ω) P := (int i).const_mul _
      have i3 : Integrable (fun ω => 2 * m * X i ω - m ^ 2) P := i2.sub (integrable_const _)
      rw [integral_sub (mem i).integrable_sq i3, integral_sub i2 (integrable_const _),
        integral_const_mul, hm]
      simp only [integral_const, probReal_univ, one_smul]
      ring
    have le : ∫ ω, X i ω ^ 2 ∂P ≤ c ^ 2 := by
      have := integral_mono (μ := P) (mem i).integrable_sq (integrable_const (c ^ 2)) fun ω =>
        sq_le_sq' (abs_le.1 (hc i ω)).1 (abs_le.1 (hc i ω)).2
      simpa using this
    rw [e]
    linarith [sq_nonneg m]

/-- Step 3, for one sequence of numbers `y i` with `|y i| ≤ 2 c`: between the squares `k²` and
`(k+1)²` the sum changes by at most `4 c k`. -/
lemma gap (y : ℕ → ℝ) (hc : 0 ≤ c) (hy : ∀ i, |y i| ≤ 2 * c) (n : ℕ) :
    |∑ i ∈ Finset.range n, y i - ∑ i ∈ Finset.range (n.sqrt ^ 2), y i| ≤ 4 * c * n.sqrt := by
  have h1 : n.sqrt ^ 2 ≤ n := Nat.sqrt_le' n
  have h2 : n < (n.sqrt + 1) ^ 2 := Nat.lt_succ_sqrt' n
  -- at most `2 k` terms
  have h3 : n - n.sqrt ^ 2 ≤ 2 * n.sqrt := by
    have : (n.sqrt + 1) ^ 2 = n.sqrt ^ 2 + 2 * n.sqrt + 1 := by ring
    omega
  rw [← Finset.sum_Ico_eq_sub _ h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hy i).trans ?_)
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have : ((n - n.sqrt ^ 2 : ℕ) : ℝ) ≤ 2 * n.sqrt := by exact_mod_cast h3
  nlinarith

/-- Certifies `prob.averages.bounded.proof`. Random variables on a probability space, any two of
them independent, with the same expectation `m` and `|X_i| ≤ c`: almost surely their averages tend
to `m`. -/
theorem bounded (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (m c : ℝ)
    (meas : ∀ i, Measurable (X i)) (ind : Pairwise fun i j => IndepFun (X i) (X j) P)
    (hm : ∀ i, ∫ ω, X i ω ∂P = m) (hc : ∀ i ω, |X i ω| ≤ c) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => S X n ω / n) atTop (𝓝 m) := by
  have mc := mean_le hm hc
  have c0 : 0 ≤ c := (abs_nonneg m).trans mc
  -- Steps 1 and 2 are `Shared.error` and `Shared.squares`
  filter_upwards [squares (centred meas ind hm hc)] with ω hω
  let Y : ℕ → Ω → ℝ := fun i ω => X i ω - m
  have hY (i : ℕ) : |Y i ω| ≤ 2 * c := (abs_sub _ _).trans (by linarith [hc i ω])
  -- Step 3
  have le (n : ℕ) : |S Y n ω / n| ≤
      |S Y (n.sqrt ^ 2) ω / (n.sqrt : ℝ) ^ 2| + 4 * c / n.sqrt := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have k0 : (0 : ℝ) < n.sqrt := by exact_mod_cast Nat.sqrt_pos.2 hn
    have kn : (n.sqrt : ℝ) ^ 2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
    have g : |S Y n ω - S Y (n.sqrt ^ 2) ω| ≤ 4 * c * n.sqrt := gap (fun i => Y i ω) c0 hY n
    have t : |S Y n ω| ≤ |S Y (n.sqrt ^ 2) ω| + 4 * c * n.sqrt := by
      have := abs_sub_abs_le_abs_sub (S Y n ω) (S Y (n.sqrt ^ 2) ω)
      linarith
    calc |S Y n ω / n| = |S Y n ω| / n := by rw [abs_div, Nat.abs_cast]
      _ ≤ (|S Y (n.sqrt ^ 2) ω| + 4 * c * n.sqrt) / (n.sqrt : ℝ) ^ 2 := by
        have : 0 ≤ |S Y (n.sqrt ^ 2) ω| + 4 * c * n.sqrt := by positivity
        gcongr
      _ = _ := by
        rw [abs_div, abs_of_pos (pow_pos k0 2)]
        field_simp
  have z : Tendsto (fun n : ℕ => S Y n ω / n) atTop (𝓝 0) := by
    refine squeeze_zero_norm le ?_
    have k1 := (hω.abs).comp tendsto_sqrt
    have k2 := (tendsto_const_div_atTop_nhds_zero_nat (4 * c)).comp tendsto_sqrt
    simpa using k1.add k2
  have := z.add_const m
  rw [zero_add] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [S_sub]
  field_simp
  ring

end Arche.Lessons.Next.N12Averages.Bounded
