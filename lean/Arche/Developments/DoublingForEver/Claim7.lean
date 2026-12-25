import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.DoublingForEver.Claim7

open Filter Finset Topology

/-!
Certificate for the claim `m7` of `dev.ana.tauberian.methods.doubling-for-ever`, stated in the section
"To the other side": the walking hump finds a number for `1 + z + z² + ...` for every real `z < 1`.
-/

/-- The weight `e^(-t) t^n / n!` of the place `n`. -/
noncomputable def weight (t : ℝ) (n : ℕ) : ℝ := Real.exp (-t) * (t ^ n / n.factorial)

/-- The partial sum `s_n = 1 + z + ... + z^n`. -/
def partialSum (z : ℝ) (n : ℕ) : ℝ := ∑ i ∈ range (n + 1), z ^ i

/-- The average of the partial sums with the weights that belong to `t`. -/
noncomputable def average (z t : ℝ) : ℝ := ∑' n, weight t n * partialSum z n

lemma expSeries (y : ℝ) : HasSum (fun n : ℕ => y ^ n / n.factorial) (Real.exp y) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp y

lemma one (t : ℝ) : HasSum (weight t) 1 := by
  have := (expSeries t).mul_left (Real.exp (-t))
  rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this

lemma fade (n : ℕ) : Tendsto (fun t => weight t n) atTop (𝓝 0) := by
  have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).div_const (n.factorial : ℝ)
  rw [zero_div] at this
  exact this.congr fun t => by rw [weight]; ring

lemma closed {z : ℝ} (hz : z ≠ 1) (n : ℕ) : partialSum z n = (1 - z ^ (n + 1)) / (1 - z) := by
  have h : 1 - z ≠ 0 := sub_ne_zero.2 hz.symm
  rw [partialSum, eq_div_iff h, geom_sum_mul_neg]

lemma value {z : ℝ} (hz : z ≠ 1) (t : ℝ) :
    HasSum (fun n => weight t n * partialSum z n)
      ((1 - z * Real.exp ((z - 1) * t)) / (1 - z)) := by
  have h := ((one t).sub ((expSeries (z * t)).mul_left (z * Real.exp (-t)))).div_const (1 - z)
  convert h using 1
  · funext n
    rw [closed hz, weight, mul_pow, pow_succ]
    ring
  · rw [mul_assoc, ← Real.exp_add]
    ring_nf

lemma below {z : ℝ} (hz : z < 1) : Tendsto (average z) atTop (𝓝 (1 / (1 - z))) := by
  have e : Tendsto (fun t : ℝ => Real.exp ((z - 1) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
  have := ((e.const_mul z).const_sub 1).div_const (1 - z)
  rw [mul_zero, sub_zero] at this
  exact this.congr fun t => (value hz.ne t).tsum_eq.symm

lemma above {z : ℝ} (hz : 1 < z) : Tendsto (average z) atTop atTop := by
  have p : 0 < z - 1 := by linarith
  have e : Tendsto (fun t : ℝ => Real.exp ((z - 1) * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop p)
  have := (tendsto_atTop_add_const_right _ (-1)
    (e.const_mul_atTop (zero_lt_one.trans hz))).atTop_div_const p
  refine this.congr fun t => ?_
  rw [average, (value hz.ne' t).tsum_eq, ← neg_div_neg_eq (1 - _)]
  ring_nf

/-- The claim `m7`. -/
theorem certificate :
    -- the weights are positive and add up to 1, and each goes to 0 if `t` grows
    (∀ t : ℝ, 0 < t → (∀ n, 0 < weight t n) ∧ HasSum (weight t) 1) ∧
    (∀ n, Tendsto (fun t => weight t n) atTop (𝓝 0)) ∧
    -- the average of the partial sums of `1 + z + z² + ...`; the series converges absolutely
    (∀ z : ℝ, z ≠ 1 →
      (∀ n, partialSum z n = (1 - z ^ (n + 1)) / (1 - z)) ∧
      ∀ t : ℝ, 0 < t → Summable (fun n => |weight t n * partialSum z n|) ∧
        average z t = (1 - z * Real.exp ((z - 1) * t)) / (1 - z)) ∧
    -- it goes to `1/(1 - z)` for `z < 1` and passes every bound for `z > 1`
    (∀ z : ℝ, z < 1 → Tendsto (average z) atTop (𝓝 (1 / (1 - z)))) ∧
    (∀ z : ℝ, 1 < z → Tendsto (average z) atTop atTop) ∧
    -- so among the real `z ≠ 1` exactly those below 1 are reached
    (∀ z : ℝ, z ≠ 1 → ((∃ L, Tendsto (average z) atTop (𝓝 L)) ↔ z < 1)) ∧
    -- the case `z = -2`
    (∀ n, partialSum (-2) n = (1 + 2 * (-2) ^ n) / 3) ∧
    (∀ t : ℝ, 0 < t → average (-2) t = 1 / 3 + 2 / 3 * Real.exp (-3 * t)) ∧
    Tendsto (average (-2)) atTop (𝓝 (1 / 3)) ∧
    -- its power series has the value `1/(1 + 2x)` for `0 ≤ x < 1/2` and none for `x ≥ 1/2`
    (∀ x : ℝ, 0 ≤ x → x < 1 / 2 → HasSum (fun n : ℕ => (-2 : ℝ) ^ n * x ^ n) (1 / (1 + 2 * x))) ∧
    (∀ x : ℝ, 1 / 2 ≤ x →
      ¬ ∃ L, Tendsto (fun N => ∑ n ∈ range N, (-2 : ℝ) ^ n * x ^ n) atTop (𝓝 L)) := by
  refine ⟨fun t ht => ⟨fun n => by unfold weight; positivity, one t⟩, fade, fun z hz =>
    ⟨closed hz, fun t _ => ⟨(value hz t).summable.abs, (value hz t).tsum_eq⟩⟩, fun z => below,
    fun z => above, fun z hz => ⟨?_, fun h => ⟨_, below h⟩⟩, fun n => ?_, fun t _ => ?_, ?_, ?_, ?_⟩
  · rintro ⟨L, hL⟩
    by_contra h
    exact not_tendsto_nhds_of_tendsto_atTop (above (lt_of_le_of_ne (not_lt.1 h) hz.symm)) L hL
  · rw [closed (by norm_num), pow_succ]
    ring
  · rw [average, (value (by norm_num) t).tsum_eq]
    ring_nf
  · have := below (z := -2) (by norm_num)
    norm_num at this ⊢
    exact this
  · intro x h0 h1
    have := hasSum_geometric_of_abs_lt_one (r := -2 * x) (abs_lt.2 ⟨by linarith, by linarith⟩)
    simp only [mul_pow] at this
    convert this using 1
    rw [one_div]
    ring_nf
  · rintro x hx ⟨L, hL⟩
    have t := ((tendsto_add_atTop_iff_nat 1).2 hL).sub hL
    simp only [sum_range_succ, add_sub_cancel_left, sub_self] at t
    have b : (1 : ℝ) ≤ |0| := ge_of_tendsto' t.abs fun n => by
      rw [← mul_pow, abs_pow]
      refine one_le_pow₀ ?_
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ x)]
      norm_num
      linarith
    norm_num at b

end Arche.Developments.DoublingForEver.Claim7
