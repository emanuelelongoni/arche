import Arche.Lessons.First.W5Exchange.Majorant
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.CoinsAndDebts.Claim8

open Filter Topology Finset
open Arche.Lessons.First.W5Near.Series Arche.Lessons.First.W5Exchange

/-!
Certificate for the claim `m8` of `dev.ana.exchange.double-sum.coins-and-debts`, stated in the
section "A ceiling for functions".

`ConvergesTo v s` says that the partial sums of `v 0 + v 1 + v 2 + ⋯` go to `s`; the functions `f_k`
are numbered from `0`.

That `T` has no derivative at `x` is proved with the dyadic numbers `m/2^n ≤ x < (m+1)/2^n`. Between
them the zigzag number `k < n` is a straight line with the slope `1` or `-1`, which does not depend
on `n`, and the zigzags from the number `n` on are `0` at both ends. So the slopes of the chords of
`T` change by exactly `1` from `n` to `n + 1`, and they cannot converge.
-/

/-- The distance from `x` to the nearest integer, positive, negative or `0` (see `s_isLeast`). -/
noncomputable def s (x : ℝ) : ℝ := |x - round x|

/-- `s x` is the least of all distances from `x` to a whole number. -/
theorem s_isLeast (x : ℝ) : IsLeast (Set.range fun z : ℤ => |x - z|) (s x) :=
  ⟨⟨round x, rfl⟩, by rintro _ ⟨z, rfl⟩; exact round_le x z⟩

theorem s_nonneg (x : ℝ) : 0 ≤ s x := abs_nonneg _

theorem s_le (x : ℝ) : s x ≤ 1 / 2 := abs_sub_round x

/-- A whole number at a distance of at most `1/2` is a nearest one. -/
theorem s_eq {x : ℝ} {i : ℤ} (h : |x - i| ≤ 1 / 2) : s x = |x - i| := by
  refine le_antisymm (round_le x i) ?_
  by_cases e : round x = i
  · rw [s, e]
  · have h1 : (1 : ℝ) ≤ |(round x : ℝ) - i| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.2 e)
    have h2 : |(round x : ℝ) - i| ≤ |x - i| + |x - round x| := by
      calc |(round x : ℝ) - i| = |(x - i) - (x - round x)| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    unfold s
    linarith

theorem s_int (i : ℤ) : s i = 0 := by simp [s]

/-- `s` changes by at most as much as its argument. -/
theorem s_sub_le (x y : ℝ) : s x - s y ≤ |x - y| := by
  have h1 := round_le x (round y)
  have h2 : |x - round y| ≤ |x - y| + |y - round y| := abs_sub_le _ _ _
  unfold s
  linarith

theorem s_continuous : Continuous s := by
  refine Metric.continuous_iff.2 fun y ε hε => ⟨ε, hε, fun x hx => ?_⟩
  rw [Real.dist_eq] at hx ⊢
  refine lt_of_le_of_lt (abs_sub_le_iff.2 ⟨s_sub_le x y, ?_⟩) hx
  rw [abs_sub_comm]
  exact s_sub_le y x

/-- The slope of the zigzag between `j/2` and `(j+1)/2`. -/
def sign (j : ℤ) : ℝ := if Even j then 1 else -1

theorem sign_cases (j : ℤ) : sign j = 1 ∨ sign j = -1 := by
  unfold sign
  split_ifs <;> simp

/-- Between `j/2` and `(j+1)/2` the zigzag is a straight line. -/
theorem s_line {j : ℤ} {y z : ℝ} (hy : (j : ℝ) ≤ 2 * y) (hy' : 2 * y ≤ j + 1)
    (hz : (j : ℝ) ≤ 2 * z) (hz' : 2 * z ≤ j + 1) : s z - s y = sign j * (z - y) := by
  rcases Int.even_or_odd' j with ⟨i, rfl | rfl⟩
  · push_cast at *
    have e (w : ℝ) (h : 2 * (i : ℝ) ≤ 2 * w) (h' : 2 * w ≤ 2 * i + 1) : s w = w - i := by
      have h0 : |w - i| = w - i := abs_of_nonneg (by linarith)
      rw [s_eq (i := i) (by rw [h0]; linarith), h0]
    rw [e z hz hz', e y hy hy', sign, ite_eq_left (even_two_mul i)]
    ring
  · push_cast at *
    have e (w : ℝ) (h : 2 * (i : ℝ) + 1 ≤ 2 * w) (h' : 2 * w ≤ 2 * i + 1 + 1) :
        s w = i + 1 - w := by
      have h0 : |w - ((i + 1 : ℤ) : ℝ)| = i + 1 - w := by
        push_cast
        rw [abs_of_nonpos (by linarith)]
        ring
      rw [s_eq (i := i + 1) (by rw [h0]; linarith), h0]
    have ho : ¬ Even (2 * i + 1) := by simp
    rw [e z hz hz', e y hy hy', sign, ite_eq_right ho]
    ring

/-- The zigzag number `k`, `2^k` times as fine and `1/2^k` times as high. -/
noncomputable def zigzag (k : ℕ) (x : ℝ) : ℝ := s (2 ^ k * x) / 2 ^ k

/-- The function `T(x) = s(x) + s(2x)/2 + s(4x)/4 + ⋯`. -/
noncomputable def T (x : ℝ) : ℝ := ∑' k, zigzag k x

theorem ceilings : ConvergesTo (fun k : ℕ => (1 : ℝ) / 2 ^ k) 2 := by
  have h := hasSum_geometric_two.tendsto_sum_nat
  simpa only [ConvergesTo, one_div_pow] using h

theorem zigzag_le (k : ℕ) (x : ℝ) : ‖zigzag k x‖ ≤ 1 / 2 ^ k := by
  unfold zigzag
  rw [Real.norm_of_nonneg (div_nonneg (s_nonneg _) (by positivity))]
  gcongr
  linarith [s_le (2 ^ k * x)]

theorem T_spec (x : ℝ) : ConvergesTo (fun k => zigzag k x) (T x) := by
  have h : Summable fun k : ℕ => (1 : ℝ) / 2 ^ k := by
    simpa only [one_div_pow] using summable_geometric_two
  exact (h.of_norm_bounded fun k => zigzag_le k x).hasSum.tendsto_sum_nat

theorem T_uniform : TendstoUniformly (fun n x => ∑ k ∈ range n, zigzag k x) T atTop :=
  Majorant.uniformly zigzag_le ceilings T_spec

theorem zigzag_continuous (k : ℕ) : Continuous (zigzag k) :=
  (s_continuous.comp (continuous_const.mul continuous_id)).div_const _

/-- At `m/2^n` all zigzags from the number `n` on are `0`. (Earlier ones may be `0` too.) -/
theorem T_dyadic (m : ℤ) (n : ℕ) :
    T (m / 2 ^ n) = ∑ k ∈ range n, zigzag k (m / 2 ^ n) := by
  refine tsum_eq_sum fun k hk => ?_
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 (mt mem_range.2 hk))
  have e : (2 : ℝ) ^ (n + i) * (m / 2 ^ n) = ((2 ^ i * m : ℤ) : ℝ) := by
    push_cast
    rw [pow_add]
    field_simp
  rw [zigzag, e, s_int, zero_div]

/-- The slope of the first `n` zigzags together on the interval from `⌊2^n x⌋/2^n` to the next such
number. (At such a number itself it is the slope to the right.) -/
noncomputable def chord (x : ℝ) (n : ℕ) : ℝ := ∑ k ∈ range n, sign ⌊2 ^ (k + 1) * x⌋

/-- The difference of `T` between the two dyadic neighbours of `x`. -/
theorem T_chord (x : ℝ) (n : ℕ) :
    T ((⌊2 ^ n * x⌋ + 1 : ℤ) / 2 ^ n) - T ((⌊2 ^ n * x⌋ : ℤ) / 2 ^ n) = chord x n * (1 / 2 ^ n) := by
  rw [T_dyadic, T_dyadic, ← sum_sub_distrib, chord, sum_mul]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt (mem_range.1 hk)
  set m := ⌊2 ^ (k + i + 1) * x⌋ with hm
  set j := ⌊2 ^ (k + 1) * x⌋ with hj
  have p : (0 : ℝ) < 2 ^ i := by positivity
  have q : (0 : ℝ) < 2 ^ k := by positivity
  have hx : (2 : ℝ) ^ (k + i + 1) * x = 2 ^ i * (2 ^ (k + 1) * x) := by ring
  -- `m` lies between `2^i j` and `2^i (j + 1)`, in whole numbers
  have h1 : 2 ^ i * j ≤ m := by
    refine Int.le_floor.2 ?_
    push_cast
    rw [hx]
    exact mul_le_mul_of_nonneg_left (Int.floor_le _) p.le
  have h2 : m + 1 ≤ 2 ^ i * (j + 1) := by
    refine Int.add_one_le_iff.2 (Int.floor_lt.2 ?_)
    push_cast
    rw [hx]
    exact mul_lt_mul_of_pos_left (Int.lt_floor_add_one _) p
  have h1' : (2 : ℝ) ^ i * j ≤ m := by exact_mod_cast h1
  have h2' : (m : ℝ) + 1 ≤ 2 ^ i * (j + 1) := by exact_mod_cast h2
  have e (w : ℝ) : 2 * (2 ^ k * (w / 2 ^ (k + i + 1))) = w / 2 ^ i := by
    rw [pow_add, pow_add]
    field_simp
  have l := s_line (j := j) (y := 2 ^ k * ((m : ℝ) / 2 ^ (k + i + 1)))
    (z := 2 ^ k * (((m + 1 : ℤ) : ℝ) / 2 ^ (k + i + 1)))
    (by rw [e, le_div_iff₀ p]; linarith) (by rw [e, div_le_iff₀ p]; linarith)
    (by rw [e, le_div_iff₀ p]; push_cast; linarith) (by rw [e, div_le_iff₀ p]; push_cast; linarith)
  rw [zigzag, zigzag, ← sub_div, l]
  push_cast
  field_simp
  ring

/-- `T` has a derivative at no point. -/
theorem T_no_derivative (x : ℝ) : ¬ DifferentiableAt ℝ T x := by
  intro hd
  obtain ⟨L, hL⟩ : ∃ L, HasDerivAt T L x := ⟨_, hd.hasDerivAt⟩
  -- near `x` the function differs from its tangent by at most `1/4` of the distance
  have h1 := (hasDerivAt_iff_isLittleO.1 hL).def (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  have near : ∀ᶠ n in atTop, |chord x n - L| ≤ 1 / 4 := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / 2 ^ n) atTop (𝓝 0) := by
      simpa only [one_div_pow] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    filter_upwards [h0.eventually (gt_mem_nhds hδ)] with n hn
    have c := T_chord x n
    set m := ⌊2 ^ n * x⌋ with hm
    have q : (0 : ℝ) < 2 ^ n := by positivity
    set d : ℝ := 1 / 2 ^ n with hd'
    have dpos : 0 < d := by positivity
    set u : ℝ := (m : ℝ) / 2 ^ n with hu
    have hv : ((m + 1 : ℤ) : ℝ) / 2 ^ n = u + d := by
      push_cast
      rw [add_div]
    have ux : u ≤ x := by
      rw [hu, div_le_iff₀ q, mul_comm]
      exact Int.floor_le _
    have xv : x < u + d := by
      rw [← hv, lt_div_iff₀ q, mul_comm]
      push_cast
      exact Int.lt_floor_add_one _
    rw [hv] at c
    have a1 := h2 (y := u) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    have a2 := h2 (y := u + d) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, abs_of_nonpos (by linarith : u - x ≤ 0),
      abs_le] at a1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul,
      abs_of_nonneg (by linarith : 0 ≤ u + d - x), abs_le] at a2
    have b : |(chord x n - L) * d| ≤ 1 / 4 * d := by
      rw [abs_le]
      constructor <;> nlinarith
    rw [abs_mul, abs_of_pos dpos] at b
    exact le_of_mul_le_mul_right b dpos
  -- but the slopes of the chords change by `1` at each step
  obtain ⟨n, h3, h4⟩ := (near.and ((tendsto_add_atTop_nat 1).eventually near)).exists
  rw [chord, sum_range_succ, ← chord] at h4
  rw [abs_le] at h3 h4
  rcases sign_cases ⌊2 ^ (n + 1) * x⌋ with h | h <;> rw [h] at h4 <;> linarith

/-- The claim `m8`. -/
theorem certificate :
    -- numbers over functions, with values in a complete normed space such as the real numbers
    (∀ (S V : Type*) [NormedAddCommGroup V] [CompleteSpace V] (f : ℕ → S → V) (M : ℕ → ℝ),
      (∀ k x, ‖f k x‖ ≤ M k) → (∃ B, ConvergesTo M B) →
      ∃ F : S → V, (∀ x, ConvergesTo (fun k => f k x) (F x)) ∧
        -- the partial sums converge uniformly
        TendstoUniformly (fun n x => ∑ k ∈ range n, f k x) F atTop ∧
        -- and the sum is continuous if `S` is a metric space and all `f k` are continuous
        (∀ [MetricSpace S], (∀ k, Continuous (f k)) → Continuous F)) ∧
    -- `s x` is the least distance from `x` to a whole number, and lies between `0` and `1/2`
    (∀ x : ℝ, IsLeast (Set.range fun z : ℤ => |x - z|) (s x) ∧ 0 ≤ s x ∧ s x ≤ 1 / 2) ∧
    -- `T` is the sum of all `s(2^k x)/2^k`, the partial sums converge uniformly,
    (∀ x, ConvergesTo (fun k : ℕ => s (2 ^ k * x) / 2 ^ k) (T x)) ∧
    TendstoUniformly (fun n x => ∑ k ∈ range n, s (2 ^ k * x) / 2 ^ k) T atTop ∧
    -- `T` is continuous on the real line
    Continuous T ∧
    -- and has a derivative at no point
    (∀ x, ¬ DifferentiableAt ℝ T x) := by
  refine ⟨?_, fun x => ⟨s_isLeast x, s_nonneg x, s_le x⟩, T_spec, T_uniform, ?_, T_no_derivative⟩
  · rintro S V _ _ f M hf ⟨B, hB⟩
    obtain ⟨F, h1, h2, -, h3⟩ := Majorant.majorant hf hB
    exact ⟨F, fun x => (h1 x).2, h2, h3⟩
  · exact T_uniform.continuous
      (Frequently.of_forall fun n => continuous_finsetSum _ fun k _ => zigzag_continuous k)

end Arche.Developments.CoinsAndDebts.Claim8
