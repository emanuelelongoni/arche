import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.FadingWeights.Claim6

open Filter Finset Topology

/-!
Certificate for the claim `m6` of `dev.ana.series.abel.fading-weights`, stated in the section
"What the border gets from inside". As in the text, both parts go inside the circle and come back
with Abel's theorem, which is in Mathlib.
-/

/-- The diagonal `a 0 * b n + a 1 * b (n-1) + ... + a n * b 0`. -/
def diagonal (a b : ℕ → ℂ) (n : ℕ) : ℂ := ∑ k ∈ range (n + 1), a k * b (n - k)

/-- `s` is the value of `a 0 + a 1 + ...`: the partial sums go to `s`. -/
def HasValue {K : Type*} [RCLike K] (a : ℕ → K) (s : K) : Prop :=
  Tendsto (fun n => ∑ i ∈ range n, a i) atTop (𝓝 s)

/-- Inside the circle a sum with a value converges absolutely. -/
lemma absolute {a : ℕ → ℂ} {s : ℂ} (h : HasValue a s) {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    Summable (fun n => ‖a n * (x : ℂ) ^ n‖) := by
  have t : Tendsto a atTop (𝓝 0) := by
    have := ((tendsto_add_atTop_iff_nat 1).2 h).sub h
    rw [sub_self] at this
    exact this.congr (fun n => by rw [sum_range_succ, add_sub_cancel_left])
  obtain ⟨C, hC⟩ := t.norm.bddAbove_range
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((summable_geometric_of_lt_one h0 h1).mul_left C)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h0]
  exact mul_le_mul_of_nonneg_right (hC ⟨n, rfl⟩) (pow_nonneg h0 n)

/-- The product inside the circle. -/
lemma inside {a b : ℕ → ℂ} {A B : ℂ} (ha : HasValue a A) (hb : HasValue b B) {x : ℝ}
    (h0 : 0 ≤ x) (h1 : x < 1) :
    ∑' n, diagonal a b n * (x : ℂ) ^ n =
      (∑' n, a n * (x : ℂ) ^ n) * ∑' n, b n * (x : ℂ) ^ n := by
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (absolute ha h0 h1) (absolute hb h0 h1)]
  refine tsum_congr (fun n => ?_)
  rw [diagonal, sum_mul]
  refine sum_congr rfl (fun k hk => ?_)
  have le : k ≤ n := Nat.le_of_lt_succ (mem_range.1 hk)
  rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le le]

/-- The series of the logarithm. -/
lemma log {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ n * x ^ (n + 1) / (n + 1)) (Real.log (1 + x)) := by
  have h := (Real.hasSum_pow_div_log_of_abs_lt_one (x := -x)
    (by rwa [abs_neg, abs_of_nonneg h0])).neg
  rw [neg_neg, sub_neg_eq_add] at h
  refine h.congr_fun (fun n => ?_)
  rw [neg_pow x, pow_succ (-1 : ℝ)]
  ring

/-- The claim `m6`. -/
theorem certificate :
    -- if all three sums have values, the diagonals give the product of the values
    (∀ (a b : ℕ → ℂ) (A B C : ℂ), HasValue a A → HasValue b B → HasValue (diagonal a b) C →
      C = A * B) ∧
    -- `x - x²/2 + x³/3 - ... = ln (1 + x)` for `0 ≤ x < 1`
    (∀ x : ℝ, 0 ≤ x → x < 1 →
      HasSum (fun n : ℕ => (-1 : ℝ) ^ n * x ^ (n + 1) / (n + 1)) (Real.log (1 + x))) ∧
    -- `1 - 1/2 + 1/3 - ... = ln 2`
    HasValue (fun n : ℕ => (-1 : ℝ) ^ n / (n + 1)) (Real.log 2) := by
  have near : ∀ᶠ x : ℝ in 𝓝[<] 1, 0 < x ∧ x < 1 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)]
      with x h1 h0 using ⟨h0, h1⟩
  refine ⟨fun a b A B C ha hb hc => ?_, fun x => log, ?_⟩
  · have up : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[<] 1) ((𝓝[<] 1).map Complex.ofReal) := tendsto_map
    have hab := ((Complex.tendsto_tsum_powerSeries_nhdsWithin_lt ha).comp up).mul
      ((Complex.tendsto_tsum_powerSeries_nhdsWithin_lt hb).comp up)
    refine tendsto_nhds_unique ((Complex.tendsto_tsum_powerSeries_nhdsWithin_lt hc).comp up)
      (hab.congr' ?_)
    filter_upwards [near] with x hx
    exact (inside ha hb hx.1.le hx.2).symm
  · have anti : Antitone (fun n : ℕ => 1 / ((n : ℝ) + 1)) := fun m n h => by
      have : (m : ℝ) ≤ n := by exact_mod_cast h
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    obtain ⟨l, hl⟩ :=
      anti.tendsto_alternating_series_of_tendsto_zero tendsto_one_div_add_atTop_nhds_zero_nat
    simp only [mul_one_div] at hl
    have lim := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hl
    have id1 : Tendsto (fun x : ℝ => x) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
    have right : Tendsto (fun x : ℝ => Real.log (1 + x)) (𝓝[<] 1) (𝓝 (Real.log 2)) := by
      have := (id1.const_add 1).log (by norm_num)
      rwa [one_add_one_eq_two] at this
    have left := id1.mul lim
    rw [one_mul] at left
    have e : l = Real.log 2 := by
      refine tendsto_nhds_unique left (right.congr' ?_)
      filter_upwards [near] with x hx
      rw [← (log hx.1.le hx.2).tsum_eq, ← tsum_mul_left]
      exact tsum_congr (fun n => by rw [pow_succ]; ring)
    rw [← e]
    exact hl

end Arche.Developments.FadingWeights.Claim6
