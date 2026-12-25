import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

namespace Arche.Developments.MissingBorder.Claim3

/-!
Certificate for the claim `m3` of `dev.ana.line.supremum.the-missing-border`, stated in the section
"A sheet that cannot exist", on growing.
`grow^[n] (1, 1)` is the sheet that a square of 1 by 1 has become after `n` steps.
-/

open Filter Topology

/-- Growing: a sheet of `p` by `q` becomes one of `p + 2q` by `p + q`. -/
def grow (s : ℤ × ℤ) : ℤ × ℤ := (s.1 + 2 * s.2, s.1 + s.2)

theorem grow_sq (p q : ℤ) : (p + 2 * q) ^ 2 - 2 * (p + q) ^ 2 = -(p ^ 2 - 2 * q ^ 2) := by ring

/-- Growing `n` times changes the sign of `p² - 2q²` `n` times. -/
theorem sign (s : ℤ × ℤ) (n : ℕ) :
    (grow^[n] s).1 ^ 2 - 2 * (grow^[n] s).2 ^ 2 = (-1) ^ n * (s.1 ^ 2 - 2 * s.2 ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have g := grow_sq (grow^[n] s).1 (grow^[n] s).2
    rw [ih] at g
    rw [Function.iterate_succ_apply', pow_succ (-1 : ℤ)]
    exact g.trans (by ring)

/-- After `n` steps both sides are larger than `n`. -/
theorem large (s : ℤ × ℤ) (h1 : 0 < s.1) (h2 : 0 < s.2) (n : ℕ) :
    (n : ℤ) < (grow^[n] s).1 ∧ (n : ℤ) < (grow^[n] s).2 := by
  induction n with
  | zero => simpa using ⟨h1, h2⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp only [grow]
    push_cast
    omega

/-- The ratio of a growing sheet tends to `√2`, whatever sheet one begins with. -/
theorem ratio (s : ℤ × ℤ) (h1 : 0 < s.1) (h2 : 0 < s.2) :
    Tendsto (fun n => ((grow^[n] s).1 : ℝ) / (grow^[n] s).2) atTop (𝓝 √2) := by
  set c : ℝ := s.1 ^ 2 - 2 * s.2 ^ 2 with hc
  have key : Tendsto (fun n => (((grow^[n] s).1 : ℝ) / (grow^[n] s).2) ^ 2) atTop (𝓝 2) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have lim : Tendsto (fun n : ℕ => |c| * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul |c|
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim
    have q : (n : ℝ) + 1 ≤ (grow^[n] s).2 := by exact_mod_cast (large s h1 h2 n).2
    have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have q0 : (0 : ℝ) < (grow^[n] s).2 := by linarith
    have e : ((grow^[n] s).1 : ℝ) ^ 2 - 2 * (grow^[n] s).2 ^ 2 = (-1) ^ n * c := by
      rw [hc]; exact_mod_cast sign s n
    have f : (((grow^[n] s).1 : ℝ) / (grow^[n] s).2) ^ 2 - 2 =
        (-1) ^ n * c / ((grow^[n] s).2 : ℝ) ^ 2 := by
      rw [← e]; field_simp
    rw [Real.dist_eq, f, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by positivity : (0 : ℝ) < ((grow^[n] s).2 : ℝ) ^ 2), div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
    exact one_div_le_one_div_of_le (by linarith) (by nlinarith)
  have r := (Real.continuous_sqrt.tendsto 2).comp key
  refine r.congr fun n => ?_
  have p := (large s h1 h2 n)
  have p1 : (0 : ℝ) ≤ (grow^[n] s).1 := by exact_mod_cast (by omega : 0 ≤ (grow^[n] s).1)
  have p2 : (0 : ℝ) ≤ (grow^[n] s).2 := by exact_mod_cast (by omega : 0 ≤ (grow^[n] s).2)
  exact Real.sqrt_sq (div_nonneg p1 p2)

/-- The claim `m3`. -/
theorem certificate :
    -- the calculation
    (∀ p q : ℤ, (p + 2 * q) ^ 2 - 2 * (p + q) ^ 2 = -(p ^ 2 - 2 * q ^ 2)) ∧
    -- the first five sheets that grow from 1 by 1
    (grow^[1] (1, 1) = (3, 2) ∧ grow^[2] (1, 1) = (7, 5) ∧ grow^[3] (1, 1) = (17, 12) ∧
      grow^[4] (1, 1) = (41, 29) ∧ grow^[5] (1, 1) = (99, 70)) ∧
    -- `p² - 2q²` is -1, 1, -1, 1, ... for ever
    (∀ n, (grow^[n] (1, 1)).1 ^ 2 - 2 * (grow^[n] (1, 1)).2 ^ 2 = -(-1) ^ n) ∧
    -- from any sheet with positive whole sides: only the sign of `p² - 2q²` changes, both sides grow
    -- beyond every bound, and the ratio tends to `√2`
    (∀ s : ℤ × ℤ, 0 < s.1 → 0 < s.2 →
      (∀ n, (grow^[n] s).1 ^ 2 - 2 * (grow^[n] s).2 ^ 2 = (-1) ^ n * (s.1 ^ 2 - 2 * s.2 ^ 2)) ∧
      Tendsto (fun n => (grow^[n] s).1) atTop atTop ∧
      Tendsto (fun n => (grow^[n] s).2) atTop atTop ∧
      Tendsto (fun n => ((grow^[n] s).1 : ℝ) / (grow^[n] s).2) atTop (𝓝 √2)) := by
  refine ⟨grow_sq, by decide, fun n => by rw [sign]; ring, fun s h1 h2 => ⟨sign s, ?_, ?_,
    ratio s h1 h2⟩⟩
  · exact tendsto_atTop_mono (fun n => (large s h1 h2 n).1.le) tendsto_natCast_atTop_atTop
  · exact tendsto_atTop_mono (fun n => (large s h1 h2 n).2.le) tendsto_natCast_atTop_atTop

end Arche.Developments.MissingBorder.Claim3
