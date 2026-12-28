import Arche.Lessons.MeasureTheory.BorelCantelli

/-!
# Averages at the square numbers

Variables with the expectation `0`, any two of them independent, whose squares have expectations of
at most `w`. The variables are numbered from `0`, and `S n` is the sum of the first `n` of them.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Averages.Shared
open _root_.MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
open Arche.Lessons.MeasureTheory.BorelCantelli (often finiteSum)

variable {Ω : Type*}

/-- The sum of the first `n` variables. -/
def S (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ := ∑ i ∈ Finset.range n, X i ω

lemma S_sub (X : ℕ → Ω → ℝ) (m : ℝ) (n : ℕ) (ω : Ω) :
    S (fun i ω => X i ω - m) n ω = S X n ω - n * m := by
  simp [S, Finset.sum_sub_distrib]

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}

/-- The assumptions of this file. -/
structure Centred (P : Measure Ω) (Y : ℕ → Ω → ℝ) (w : ℝ) : Prop where
  sq : ∀ i, MemLp (Y i) 2 P
  indep : Pairwise fun i j => IndepFun (Y i) (Y j) P
  mean : ∀ i, ∫ ω, Y i ω ∂P = 0
  bound : ∀ i, ∫ ω, Y i ω ^ 2 ∂P ≤ w

omit [IsProbabilityMeasure P] in
/-- `E(S_n²) ≤ n w`, since the products of two different variables have the expectation `0`. -/
lemma sum_sq {w : ℝ} (h : Centred P Y w) (n : ℕ) : ∫ ω, S Y n ω ^ 2 ∂P ≤ n * w := by
  have int (i j : ℕ) : Integrable (fun ω => Y i ω * Y j ω) P := (h.sq i).integrable_mul (h.sq j)
  have cross {i j : ℕ} (ne : i ≠ j) : ∫ ω, Y i ω * Y j ω ∂P = 0 := by
    rw [(h.indep ne).integral_fun_mul_eq_mul_integral (h.sq i).aestronglyMeasurable
      (h.sq j).aestronglyMeasurable, h.mean i, zero_mul]
  have e : ∫ ω, S Y n ω ^ 2 ∂P = ∑ i ∈ Finset.range n, ∫ ω, Y i ω ^ 2 ∂P := by
    simp_rw [S, sq, Finset.sum_mul_sum]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => int i j]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [integral_finsetSum _ fun j _ => int i j]
    exact Finset.sum_eq_single_of_mem i hi fun j _ ne => cross ne.symm
  rw [e]
  refine (Finset.sum_le_sum fun i _ => h.bound i).trans ?_
  simp

/-- `P(|S_n / n| ≥ ε) ≤ w / (n ε²)`. For the event `A` that `|S_n| ≥ n ε` we have
`S_n² ≥ n² ε² 1_A`. (For `n = 0` both sides are `0` in Lean.) -/
lemma error {w : ℝ} (h : Centred P Y w) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ |S Y n ω / n|} ≤ w / (n * ε ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [not_le.2 hε]
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have mem : MemLp (S Y n) 2 P := memLp_finsetSum _ fun i _ => h.sq i
  let A : Set Ω := {ω | ε ≤ |S Y n ω / n|}
  have mA : NullMeasurableSet A P :=
    nullMeasurableSet_le aemeasurable_const (mem.aestronglyMeasurable.aemeasurable.div_const _).abs
  have below (ω : Ω) : A.indicator (fun _ => (n : ℝ) ^ 2 * ε ^ 2) ω ≤ S Y n ω ^ 2 := by
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω, ← mul_pow, ← sq_abs (S Y n ω)]
      have : ε ≤ |S Y n ω / n| := hω
      rw [abs_div, Nat.abs_cast, le_div_iff₀ n0] at this
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    · rw [indicator_of_notMem hω]; positivity
  have k : (n : ℝ) ^ 2 * ε ^ 2 * P.real A ≤ n * w := by
    refine le_trans (le_of_eq ?_) ((integral_mono ((integrable_const _).indicator₀ mA)
      mem.integrable_sq below).trans (sum_sq h n))
    rw [integral_indicator₀ mA, setIntegral_const, smul_eq_mul, mul_comm]
  rw [le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left ?_ n0
  calc (n : ℝ) * (P.real A * (n * ε ^ 2)) = (n : ℝ) ^ 2 * ε ^ 2 * P.real A := by ring
    _ ≤ n * w := k

/-- Almost surely `S_{k²} / k² → 0`. -/
lemma squares {w : ℝ} (h : Centred P Y w) :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => S Y (k ^ 2) ω / (k : ℝ) ^ 2) atTop (𝓝 0) := by
  -- for a fixed `ε` the chances of the large errors have a finite sum
  have one {ε : ℝ} (hε : 0 < ε) :
      ∀ᵐ ω ∂P, ∃ n, ∀ k ≥ n, |S Y (k ^ 2) ω / (k : ℝ) ^ 2| < ε := by
    let A : ℕ → Set Ω := fun k => {ω | ε ≤ |S Y (k ^ 2) ω / ((k ^ 2 : ℕ) : ℝ)|}
    have sm : Summable fun k => P.real (A k) := by
      refine Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) (fun k => error h (k ^ 2) hε) ?_
      refine ((Real.summable_one_div_nat_pow.2 one_lt_two).mul_left (w / ε ^ 2)).congr fun k => ?_
      rw [div_mul_div_comm, mul_one, mul_comm (ε ^ 2), Nat.cast_pow]
    have fin : ∑' k, P (A k) ≠ ∞ := by
      have := sm.tsum_ofReal_ne_top
      simpa only [ofReal_measureReal (measure_ne_top P _)] using this
    have null : ∀ᵐ ω ∂P, ω ∉ often A := measure_eq_zero_iff_ae_notMem.1 (finiteSum fin)
    filter_upwards [null] with ω hω
    simp only [often, mem_iInter, mem_iUnion, not_forall, not_exists] at hω
    obtain ⟨n, hn⟩ := hω
    refine ⟨n, fun k hk => ?_⟩
    have := hn (k - n)
    rw [Nat.sub_add_cancel hk] at this
    simpa [A] using this
  -- all `ε = 1, 1/2, 1/3, …` at once
  have all : ∀ᵐ ω ∂P, ∀ r : ℕ, ∃ n, ∀ k ≥ n, |S Y (k ^ 2) ω / (k : ℝ) ^ 2| < 1 / ((r : ℝ) + 1) :=
    ae_all_iff.2 fun r => one (by positivity)
  filter_upwards [all] with ω hω
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨r, hr⟩ := exists_nat_one_div_lt hε
  obtain ⟨n, hn⟩ := hω r
  exact ⟨n, fun k hk => by rw [Real.dist_eq, sub_zero]; exact (hn k hk).trans hr⟩

/-- The number `k` with `k² ≤ n < (k+1)²` tends to infinity with `n`. -/
lemma tendsto_sqrt : Tendsto Nat.sqrt atTop atTop :=
  tendsto_atTop.2 fun b => by
    filter_upwards [eventually_ge_atTop (b ^ 2)] with n hn
    exact Nat.le_sqrt'.2 hn

end Arche.Lessons.Next.N12Averages.Shared
