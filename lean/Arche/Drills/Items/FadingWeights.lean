import Arche.Developments.FadingWeights.Claim3
import Arche.Lessons.Series.Radius
import Arche.Lessons.Tauberian.Tauber
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.PSeries

set_option autoImplicit false

open Filter Finset Topology
open Arche.Lessons.Series.Radius (series converges radius powerSeries)

namespace Arche.Drills.Items.FadingWeights

/-!
Certificates for the drills of `library/drills/dev.ana.series.abel.fading-weights.yaml`.

From the certificate of the atom `ana.series.radius`: `converges a` says that the partial sums of
`a 0 + a 1 + a 2 + ⋯` have a limit, that is, that the sum has a value. `series c z n = c n * z ^ n` is
the term with the number `n` of a power series, and `radius c` is its radius of convergence: the least
upper bound in `[0, ∞]` of all `r ≥ 0` for which the numbers `|c n| r ^ n` are bounded.
-/

/-! ### Inside and outside -/

theorem tendsto_zero {a : ℕ → ℂ} (h : converges a) : Tendsto a atTop (𝓝 0) := by
  obtain ⟨l, h⟩ := h
  simpa [sum_range_succ] using ((tendsto_add_atTop_iff_nat 1).2 h).sub h

theorem converges_of_abs {a : ℕ → ℂ} (h : Summable fun n => ‖a n‖) : converges a :=
  ⟨_, h.of_norm.hasSum.tendsto_sum_nat⟩

/-- A value at `z`: the radius is at least `|z|`. -/
theorem le_radius {c : ℕ → ℂ} {z : ℂ} (h : converges (series c z)) :
    ENNReal.ofReal ‖z‖ ≤ radius c :=
  not_lt.1 fun k => (powerSeries c).2.1 z k h

/-- No value at `z`: the radius is at most `|z|`. -/
theorem radius_le {c : ℕ → ℂ} {z : ℂ} (h : ¬ converges (series c z)) :
    radius c ≤ ENNReal.ofReal ‖z‖ :=
  not_lt.1 fun k => h (converges_of_abs ((powerSeries c).1 z k))

/-- If the terms are bounded at each distance below `R` and at none above, the radius is `R`. -/
theorem radius_eq {c : ℕ → ℂ} {R : ℝ}
    (h1 : ∀ r, 0 ≤ r → r < R → ∃ M : ℝ, ∀ n, ‖c n‖ * r ^ n ≤ M)
    (h2 : ∀ r, R < r → ¬ ∃ M : ℝ, ∀ n, ‖c n‖ * r ^ n ≤ M) : radius c = ENNReal.ofReal R := by
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨r, -, rfl, hM⟩
    exact ENNReal.ofReal_le_ofReal (not_lt.1 fun h => h2 r h hM)
  · by_contra! h
    obtain ⟨t, ht, hu⟩ := exists_between h
    have e : ENNReal.ofReal t.toReal = t := ENNReal.ofReal_toReal (hu.trans_le le_top).ne
    have l : t.toReal < R := by
      rw [← e] at hu
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).1 hu
    exact ht.not_ge (le_sSup ⟨t.toReal, ENNReal.toReal_nonneg, e.symm,
      h1 _ ENNReal.toReal_nonneg l⟩)

/-- The coefficients of the sum of all `n zⁿ/3ⁿ`. -/
noncomputable def c₁ (n : ℕ) : ℂ := n / 3 ^ n

/-- The coefficients of the sum of all `z²ⁿ/25ⁿ`: at `z²ᵏ` stands `1/25ᵏ`, and the odd powers of `z` do
not occur. -/
noncomputable def c₂ (m : ℕ) : ℂ := if Even m then 1 / 25 ^ (m / 2) else 0

theorem c₂_even (n : ℕ) : c₂ (2 * n) = 1 / 25 ^ n := by simp [c₂]

theorem c₂_odd (n : ℕ) : c₂ (2 * n + 1) = 0 := by simp [c₂]

theorem size₁ {r : ℝ} (n : ℕ) : ‖c₁ n‖ * r ^ n = n * (r / 3) ^ n := by
  rw [c₁, norm_div, norm_pow, Complex.norm_natCast, div_pow]
  norm_num
  ring

theorem size₂ {r : ℝ} (n : ℕ) : ‖c₂ (2 * n)‖ * r ^ (2 * n) = (r / 5) ^ (2 * n) := by
  rw [c₂_even, norm_div, norm_pow, div_pow, pow_mul 5]
  norm_num
  ring

/-- For `r ≥ 3` the sizes `n (r/3)ⁿ` pass every bound. -/
theorem passes₁ {r : ℝ} (hr : 3 ≤ r) : Tendsto (fun n : ℕ => n * (r / 3) ^ n) atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
  exact le_mul_of_one_le_right (Nat.cast_nonneg n) (one_le_pow₀ (by linarith))

/-- For `r ≥ 0` the sizes `(r/5)²ⁿ` stay bounded exactly for `r ≤ 5`. -/
theorem bounded₂ {r : ℝ} (h0 : 0 ≤ r) : (∃ M, ∀ n : ℕ, (r / 5) ^ (2 * n) ≤ M) ↔ r ≤ 5 := by
  constructor
  · rintro ⟨M, hM⟩
    by_contra! h
    have : 1 < (r / 5) ^ 2 := one_lt_pow₀ (by linarith) two_ne_zero
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M this
    rw [← pow_mul] at hn
    exact hn.not_ge (hM n)
  · exact fun h => ⟨1, fun n => pow_le_one₀ (by positivity) (by linarith)⟩

theorem radius₁ : radius c₁ = 3 := by
  rw [show (3 : ENNReal) = ENNReal.ofReal 3 by norm_num]
  refine radius_eq (fun r h0 h => ?_) fun r h => ?_
  · obtain ⟨M, hM⟩ := (tendsto_self_mul_const_pow_of_lt_one (r := r / 3) (by positivity)
      (by linarith)).bddAbove_range
    exact ⟨M, fun n => by rw [size₁]; exact hM (Set.mem_range_self n)⟩
  · rintro ⟨M, hM⟩
    obtain ⟨n, hn⟩ := ((passes₁ h.le).eventually (eventually_gt_atTop M)).exists
    exact hn.not_ge (by rw [← size₁]; exact hM n)

theorem radius₂ : radius c₂ = 5 := by
  rw [show (5 : ENNReal) = ENNReal.ofReal 5 by norm_num]
  refine radius_eq (fun r h0 h => ⟨1, fun n => ?_⟩) fun r h => ?_
  · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [size₂]; exact pow_le_one₀ (by positivity) (by linarith)
    · rw [c₂_odd, norm_zero, zero_mul]; exact zero_le_one
  · rintro ⟨M, hM⟩
    exact h.not_ge ((bounded₂ (by linarith)).1 ⟨M, fun n => by rw [← size₂]; exact hM (2 * n)⟩)

/-- Drill `dev.ana.series.abel.fading-weights/which-radius`. The radii are `3` and `5`. At the distance
`r` the terms of the first sum have the size `n (r/3)ⁿ`; for `r < 3` they go to `0`, and for `r ≥ 3` they
pass every bound. The terms of the second have the size `(r/5)²ⁿ`, and these are bounded for `r ≤ 5` and
for no larger `r`. The last part says for the two sums as they are written what the radius says: absolute
convergence inside, no value outside. -/
theorem which_radius :
    (radius c₁ = 3 ∧ radius c₂ = 5) ∧
    (∀ (z : ℂ) (n : ℕ), series c₁ z n = n * z ^ n / 3 ^ n ∧
      series c₂ z (2 * n) = z ^ (2 * n) / 25 ^ n ∧ series c₂ z (2 * n + 1) = 0) ∧
    ((∀ (z : ℂ) (n : ℕ), ‖n * z ^ n / 3 ^ n‖ = n * (‖z‖ / 3) ^ n) ∧
      (∀ r : ℝ, 0 ≤ r → r < 3 → Tendsto (fun n : ℕ => n * (r / 3) ^ n) atTop (𝓝 0)) ∧
      ∀ r : ℝ, 3 ≤ r → Tendsto (fun n : ℕ => n * (r / 3) ^ n) atTop atTop) ∧
    ((∀ (z : ℂ) (n : ℕ), ‖z ^ (2 * n) / 25 ^ n‖ = (‖z‖ / 5) ^ (2 * n)) ∧
      ∀ r : ℝ, 0 ≤ r → ((∃ M, ∀ n : ℕ, (r / 5) ^ (2 * n) ≤ M) ↔ r ≤ 5)) ∧
    (∀ z : ℂ, (‖z‖ < 3 → Summable fun n : ℕ => ‖n * z ^ n / 3 ^ n‖) ∧
      (3 < ‖z‖ → ¬ converges fun n : ℕ => n * z ^ n / 3 ^ n) ∧
      (‖z‖ < 5 → Summable fun n : ℕ => ‖z ^ (2 * n) / 25 ^ n‖) ∧
      (5 < ‖z‖ → ¬ converges fun n : ℕ => z ^ (2 * n) / 25 ^ n)) := by
  have s₁ : ∀ (z : ℂ), series c₁ z = fun n : ℕ => n * z ^ n / 3 ^ n := fun z => by
    funext n; rw [series, c₁]; ring
  have n₁ : ∀ (z : ℂ) (n : ℕ), ‖n * z ^ n / 3 ^ n‖ = n * (‖z‖ / 3) ^ n := fun z n => by
    rw [← size₁, ← norm_pow, ← norm_mul, c₁, div_mul_eq_mul_div]
  have n₂ : ∀ (z : ℂ) (n : ℕ), ‖z ^ (2 * n) / 25 ^ n‖ = (‖z‖ / 5) ^ (2 * n) := fun z n => by
    rw [← size₂, ← norm_pow, ← norm_mul, c₂_even, one_div_mul_eq_div]
  refine ⟨⟨radius₁, radius₂⟩, fun z n => ⟨congrFun (s₁ z) n, ?_, ?_⟩, ⟨n₁, fun r h0 h => ?_,
    fun r => passes₁⟩, ⟨n₂, fun r => bounded₂⟩, fun z => ⟨fun h => ?_, fun h => ?_, fun h => ?_,
    fun h v => ?_⟩⟩
  · rw [series, c₂_even, one_div_mul_eq_div]
  · rw [series, c₂_odd, zero_mul]
  · exact tendsto_self_mul_const_pow_of_lt_one (by positivity) (by linarith)
  · refine Summable.congr ((powerSeries c₁).1 z ?_) fun n => by rw [s₁]
    rw [radius₁, ← ENNReal.ofReal_ofNat, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    exact h
  · rw [← s₁]
    refine (powerSeries c₁).2.1 z ?_
    rw [radius₁, ← ENNReal.ofReal_ofNat, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
    exact h
  · have g := summable_geometric_of_lt_one (r := (‖z‖ / 5) ^ 2) (by positivity)
      (pow_lt_one₀ (by positivity) (by linarith) two_ne_zero)
    exact g.congr fun n => by rw [n₂, pow_mul]
  · obtain ⟨M, hM⟩ := (tendsto_zero v).norm.bddAbove_range
    exact h.not_ge ((bounded₂ (norm_nonneg z)).1
      ⟨M, fun n => by rw [← n₂]; exact hM (Set.mem_range_self n)⟩)

/-- The coefficients of the example of the explanation, `∑ (-1)ⁿ/n (z/3)ⁿ` for `n ≥ 1`. (In Lean
`1/0 = 0`, so the term with the number `0` is `0`.) -/
noncomputable def onCircle (n : ℕ) : ℂ := (-1) ^ n / n * (1 / 3) ^ n

/-- The coefficients of `∑ (z/5)ⁿ`. -/
noncomputable def wide (n : ℕ) : ℂ := (1 / 5) ^ n

theorem not_converges_one {a : ℕ → ℂ} (h : ∀ n, ‖a n‖ = 1) : ¬ converges a := fun v => by
  have := (tendsto_zero v).norm
  simp only [h, norm_zero] at this
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds this)

theorem onCircle_three : converges (series onCircle 3) := by
  have anti : Antitone fun i : ℕ => 1 / ((i : ℝ) + 1) := fun i j h => by
    have : (i : ℝ) ≤ j := by exact_mod_cast h
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  obtain ⟨s, hs⟩ := cauchySeq_tendsto_of_complete
    (anti.cauchySeq_alternating_series_of_tendsto_zero tendsto_one_div_add_atTop_nhds_zero_nat)
  refine ⟨((-s : ℝ) : ℂ), (tendsto_add_atTop_iff_nat 1).1 ?_⟩
  refine ((Complex.continuous_ofReal.tendsto _).comp hs.neg).congr fun N => ?_
  rw [Function.comp_apply, sum_range_succ', ← sum_neg_distrib, Complex.ofReal_sum]
  simp only [series, onCircle, Nat.cast_zero, div_zero, zero_mul, add_zero]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc, ← mul_pow]
  push_cast
  norm_num
  ring

theorem onCircle_neg_three : ¬ converges (series onCircle (-3)) := by
  rintro ⟨s, hs⟩
  have e : ∀ n : ℕ, series onCircle (-3) n = ((1 / (n : ℝ) : ℝ) : ℂ) := fun n => by
    rw [series, onCircle, mul_assoc, ← mul_pow, div_mul_eq_mul_div, ← mul_pow]
    push_cast
    norm_num
  have hs := (Complex.continuous_re.tendsto s).comp hs
  simp only [Function.comp_def, e, ← Complex.ofReal_sum, Complex.ofReal_re] at hs
  exact not_tendsto_nhds_of_tendsto_atTop
    ((not_summable_iff_tendsto_nat_atTop_of_nonneg fun n => by positivity).1
      Real.not_summable_one_div_natCast) _ hs

/-- Drill `dev.ana.series.abel.fading-weights/what-is-sure`. For every power series with a value at `3`
and none at `-5` the radius lies between `3` and `5`; so it has a value at `-2` and none at `6`, and
options 0 and 2 are sure. Options 1 and 3 are not: `∑ (-1)ⁿ/n (z/3)ⁿ` has a value at `3` and none at
`-3` and `-5`, and `∑ (z/5)ⁿ` has a value at `3` and at `4` and none at `-5`. With the radius `5` a
series has a value at `4`, with the radius `3` it has none. -/
theorem what_is_sure :
    ((∀ c, converges (series c 3) → ¬ converges (series c (-5)) → converges (series c (-2))) ∧
      ¬ (∀ c, converges (series c 3) → ¬ converges (series c (-5)) → converges (series c (-3))) ∧
      (∀ c, converges (series c 3) → ¬ converges (series c (-5)) → ¬ converges (series c 6)) ∧
      ¬ (∀ c, converges (series c 3) → ¬ converges (series c (-5)) → ¬ converges (series c 4))) ∧
    (∀ c, converges (series c 3) → ¬ converges (series c (-5)) → 3 ≤ radius c ∧ radius c ≤ 5) ∧
    ((∀ z n, series onCircle z n = (-1) ^ n / n * (z / 3) ^ n) ∧ converges (series onCircle 3) ∧
      ¬ converges (series onCircle (-3)) ∧ ¬ converges (series onCircle (-5)) ∧
      radius onCircle = 3) ∧
    ((∀ z n, series wide z n = (z / 5) ^ n) ∧ converges (series wide 3) ∧
      converges (series wide 4) ∧ ¬ converges (series wide (-5)) ∧ radius wide = 5) ∧
    (∀ c, (radius c = 5 → converges (series c 4)) ∧ (radius c = 3 → ¬ converges (series c 4))) := by
  have n3 : ENNReal.ofReal ‖(3 : ℂ)‖ = 3 := by norm_num
  have n3' : ENNReal.ofReal ‖(-3 : ℂ)‖ = 3 := by norm_num
  have n5 : ENNReal.ofReal ‖(-5 : ℂ)‖ = 5 := by norm_num
  have n2 : ENNReal.ofReal ‖(-2 : ℂ)‖ = 2 := by norm_num
  have n4 : ENNReal.ofReal ‖(4 : ℂ)‖ = 4 := by norm_num
  have n6 : ENNReal.ofReal ‖(6 : ℂ)‖ = 6 := by norm_num
  have between : ∀ c, converges (series c 3) → ¬ converges (series c (-5)) →
      3 ≤ radius c ∧ radius c ≤ 5 := fun c h k =>
    ⟨by simpa only [n3] using le_radius h, by simpa only [n5] using radius_le k⟩
  have inner : ∀ c (z : ℂ), ENNReal.ofReal ‖z‖ < radius c → converges (series c z) :=
    fun c z h => converges_of_abs ((powerSeries c).1 z h)
  have rc : radius onCircle = 3 := le_antisymm (by simpa only [n3'] using radius_le onCircle_neg_three)
    (by simpa only [n3] using le_radius onCircle_three)
  have c5 : ¬ converges (series onCircle (-5)) :=
    (powerSeries _).2.1 _ (by rw [rc, n5]; norm_num)
  have ws : ∀ z n, series wide z n = (z / 5) ^ n := fun z n => by
    rw [series, wide, ← mul_pow, one_div_mul_eq_div]
  have w5 : ¬ converges (series wide (-5)) := not_converges_one fun n => by
    rw [ws, norm_pow]; norm_num
  have rw5 : radius wide = 5 := by
    refine le_antisymm (by simpa only [n5] using radius_le w5) (le_sSup ⟨5, by norm_num, by simp, 1,
      fun n => ?_⟩)
    rw [wide, norm_pow, ← mul_pow]
    norm_num
  have w3 : converges (series wide 3) := inner _ _ (by rw [rw5, n3]; norm_num)
  have w4 : converges (series wide 4) := inner _ _ (by rw [rw5, n4]; norm_num)
  refine ⟨⟨fun c h k => inner c _ ?_, fun h => onCircle_neg_three (h _ onCircle_three c5),
    fun c h k => (powerSeries c).2.1 _ ?_, fun h => h _ w3 w5 w4⟩, between,
    ⟨fun z n => ?_, onCircle_three, onCircle_neg_three, c5, rc⟩, ⟨ws, w3, w4, w5, rw5⟩,
    fun c => ⟨fun h => inner c _ ?_, fun h => (powerSeries c).2.1 _ ?_⟩⟩
  · rw [n2]; exact lt_of_lt_of_le (by norm_num) (between c h k).1
  · rw [n6]; exact lt_of_le_of_lt (between c h k).2 (by norm_num)
  · rw [series, onCircle, mul_assoc, ← mul_pow, one_div_mul_eq_div]
  · rw [h, n4]; norm_num
  · rw [h, n4]; norm_num

/-! ### Averages -/

/-- A sequence that repeats a block of `p` terms: every average over complete blocks is the average of
the block, the partial sums differ from `n` times this average by a bounded amount, and the averages of
the first `n` terms go to it. -/
theorem average_periodic {a : ℕ → ℝ} {p : ℕ} (hp : 0 < p) (ha : ∀ n, a (n + p) = a n) :
    (∀ m, 0 < m → (∑ i ∈ range (m * p), a i) / ((m * p : ℕ) : ℝ) = (∑ i ∈ range p, a i) / p) ∧
    (∃ C, ∀ n : ℕ, |∑ i ∈ range n, a i - n * ((∑ i ∈ range p, a i) / p)| ≤ C) ∧
    Tendsto (fun n : ℕ => (∑ i ∈ range n, a i) / n) atTop (𝓝 ((∑ i ∈ range p, a i) / p)) := by
  have pp : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  set A := (∑ i ∈ range p, a i) / p with hA
  let B : ℕ → ℝ := fun n => ∑ i ∈ range n, a i - n * A
  have per : Function.Periodic B p := fun n => by
    have : ∑ i ∈ range p, a (n + i) = ∑ i ∈ range p, a i := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [← ih]
        have := (sum_range_succ' (fun i => a (n + i)) p).symm.trans
          (sum_range_succ (fun i => a (n + i)) p)
        rw [ha n, add_zero] at this
        simpa [add_assoc, add_comm, add_left_comm] using this
    have e : p * A = ∑ i ∈ range p, a i := by rw [hA]; field_simp
    simp only [B, sum_range_add, this, Nat.cast_add, add_mul, e]
    ring
  have B0 : B 0 = 0 := by simp [B]
  have bd : ∀ n, |B n| ≤ ∑ j ∈ range p, |B j| := fun n => by
    rw [← per.map_mod_nat n]
    exact single_le_sum (f := fun j => |B j|) (fun j _ => abs_nonneg _)
      (mem_range.2 (Nat.mod_lt n hp))
  refine ⟨fun m hm => ?_, ⟨_, bd⟩, ?_⟩
  · have : B (m * p) = 0 := by rw [← per.map_mod_nat, Nat.mul_mod_left, B0]
    have q : ((m * p : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hm hp).ne'
    rw [div_eq_iff q]
    exact (sub_eq_zero.1 this).trans (mul_comm _ _)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have z : Tendsto (fun n : ℕ => (∑ j ∈ range p, |B j|) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ z
    filter_upwards [eventually_gt_atTop 0] with n hn
    have pn : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.norm_eq_abs, div_sub' pn.ne', abs_div, abs_of_pos pn]
    exact div_le_div_of_nonneg_right (bd n) pn.le

/-- The sequence `9, 0, 0, 9, 0, 0, …`, numbered from `0`. -/
def nine (n : ℕ) : ℝ := if n % 3 = 0 then 9 else 0

/-- The sequence `-3, 13, -3, 13, …`, numbered from `0`. -/
def swing (n : ℕ) : ℝ := if n % 2 = 0 then -3 else 13

/-- Drill `dev.ana.series.abel.fading-weights/average-in-the-end`. The averages of the first `n` terms go
to `3` and to `5`, the averages of the blocks. The last part is the reason, for every sequence that
repeats a block of `p` terms: after complete blocks the average is that of the block, and the sum of the
first `n` terms differs from `n` times it by a bounded amount. -/
theorem average_in_the_end :
    (Tendsto (fun n : ℕ => (∑ i ∈ range n, nine i) / n) atTop (𝓝 3) ∧
      Tendsto (fun n : ℕ => (∑ i ∈ range n, swing i) / n) atTop (𝓝 5)) ∧
    ((nine 0 = 9 ∧ nine 1 = 0 ∧ nine 2 = 0 ∧ ∀ n, nine (n + 3) = nine n) ∧
      (swing 0 = -3 ∧ swing 1 = 13 ∧ ∀ n, swing (n + 2) = swing n)) ∧
    ((9 + 0 + 0 : ℝ) / 3 = 3 ∧ (-3 + 13 : ℝ) / 2 = 5) ∧
    (∀ (a : ℕ → ℝ) (p : ℕ), 0 < p → (∀ n, a (n + p) = a n) →
      (∀ m, 0 < m → (∑ i ∈ range (m * p), a i) / ((m * p : ℕ) : ℝ) = (∑ i ∈ range p, a i) / p) ∧
      (∃ C, ∀ n : ℕ, |∑ i ∈ range n, a i - n * ((∑ i ∈ range p, a i) / p)| ≤ C) ∧
      Tendsto (fun n : ℕ => (∑ i ∈ range n, a i) / n) atTop (𝓝 ((∑ i ∈ range p, a i) / p))) := by
  have h9 : ∀ n, nine (n + 3) = nine n := fun n => by simp [nine]
  have h13 : ∀ n, swing (n + 2) = swing n := fun n => by simp [swing]
  refine ⟨⟨?_, ?_⟩, ⟨⟨by simp [nine], by simp [nine], by simp [nine], h9⟩,
    by simp [swing], by simp [swing], h13⟩, by norm_num, fun a p => average_periodic⟩
  · have := (average_periodic three_pos h9).2.2
    rwa [show (∑ i ∈ range 3, nine i) / ((3 : ℕ) : ℝ) = 3 by
      norm_num [sum_range_succ, nine]] at this
  · have := (average_periodic two_pos h13).2.2
    rwa [show (∑ i ∈ range 2, swing i) / ((2 : ℕ) : ℝ) = 5 by
      norm_num [sum_range_succ, swing]] at this

section Weights

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The rule `W` makes from `a₁, a₂, …` a new sequence. It keeps limits if the new sequence goes to `l`
whenever `a_n` goes to `l`. -/
def KeepsLimits (W : (ℕ → 𝕜) → ℕ → 𝕜) : Prop :=
  ∀ a l, Tendsto a atTop (𝓝 l) → Tendsto (W a) atTop (𝓝 l)

/-- Option 0: `(a₁ + ⋯ + a_n)/n`. -/
noncomputable def mean (a : ℕ → 𝕜) (n : ℕ) : 𝕜 := (∑ k ∈ Icc 1 n, a k) / n

/-- Option 1: `(a₁ + a_n)/2`. -/
noncomputable def withFirst (a : ℕ → 𝕜) (n : ℕ) : 𝕜 := (a 1 + a n) / 2

/-- Option 2: `(a_n + a_(n+1))/2`. -/
noncomputable def neighbours (a : ℕ → 𝕜) (n : ℕ) : 𝕜 := (a n + a (n + 1)) / 2

/-- Option 3: `(1a₁ + 2a₂ + ⋯ + na_n)/(1 + 2 + ⋯ + n)`. -/
noncomputable def rising (a : ℕ → 𝕜) (n : ℕ) : 𝕜 :=
  (∑ k ∈ Icc 1 n, (k : 𝕜) * a k) / ∑ k ∈ Icc 1 n, (k : 𝕜)

/-- For `n ≥ 1` the new sequence is the average of the terms with the weights `w n k`; these are not
negative and add up to `1`, and every single place loses its weight. -/
def HasFadingWeights (W : (ℕ → 𝕜) → ℕ → 𝕜) (w : ℕ → ℕ → ℝ) : Prop :=
  (∀ n, 1 ≤ n → (∀ k, 0 ≤ w n k) ∧ HasSum (w n) 1 ∧ ∀ a, W a n = ∑' k, w n k • a k) ∧
    ∀ k, Tendsto (fun n => w n k) atTop (𝓝 0)

theorem HasFadingWeights.keepsLimits {W : (ℕ → 𝕜) → ℕ → 𝕜} {w : ℕ → ℕ → ℝ}
    (h : HasFadingWeights W w) : KeepsLimits W := fun a l ha => by
  have ev := eventually_ge_atTop 1
  refine (Developments.FadingWeights.Claim3.fading_tendsto (ev.mono fun n hn => (h.1 n hn).1)
    (ev.mono fun n hn => (h.1 n hn).2.1) h.2 ha).congr' ?_
  exact ev.mono fun n hn => ((h.1 n hn).2.2 a).symm

/-- The weights of option 0: `1/n` for the first `n` places. -/
noncomputable def w₀ (n k : ℕ) : ℝ := if k ∈ Icc 1 n then 1 / n else 0

/-- The weights of option 2: `1/2` for the places `n` and `n + 1`. -/
noncomputable def w₂ (n k : ℕ) : ℝ := if k ∈ ({n, n + 1} : Finset ℕ) then 1 / 2 else 0

/-- The weights of option 3: `2k/(n(n + 1))` for the first `n` places. -/
noncomputable def w₃ (n k : ℕ) : ℝ := if k ∈ Icc 1 n then 2 * k / (n * (n + 1)) else 0

theorem hasSum_ite {s : Finset ℕ} {f : ℕ → ℝ} {t : ℝ} (h : ∑ k ∈ s, f k = t) :
    HasSum (fun k => if k ∈ s then f k else 0) t := by
  have : HasSum (fun k => if k ∈ s then f k else 0) (∑ k ∈ s, if k ∈ s then f k else 0) :=
    hasSum_sum_of_ne_finset_zero fun k hk => ite_eq_right hk
  rwa [sum_congr rfl fun k hk => ite_eq_left hk, h] at this

theorem tsum_ite {s : Finset ℕ} {f : ℕ → ℝ} (a : ℕ → 𝕜) :
    ∑' k, (if k ∈ s then f k else 0) • a k = ∑ k ∈ s, f k • a k := by
  rw [tsum_eq_sum (s := s) fun k hk => by rw [ite_eq_right hk, zero_smul]]
  exact sum_congr rfl fun k hk => by rw [ite_eq_left hk]

theorem gauss (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    ∑ k ∈ Icc 1 n, (k : K) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega), ih]; push_cast; field_simp; ring

theorem fading₀ : HasFadingWeights (mean (𝕜 := 𝕜)) w₀ := by
  refine ⟨fun n hn => ⟨fun k => ?_, hasSum_ite ?_, fun a => ?_⟩, fun k => ?_⟩
  · unfold w₀; split_ifs <;> positivity
  · have : (n : ℝ) ≠ 0 := by norm_cast; omega
    simp [this]
  · simp only [w₀]
    rw [tsum_ite, ← smul_sum, mean, RCLike.real_smul_eq_coe_mul]
    push_cast
    ring
  · refine squeeze_zero (fun n => ?_) (fun n => ?_) tendsto_one_div_atTop_nhds_zero_nat
    · unfold w₀; split_ifs <;> positivity
    · unfold w₀; split_ifs
      · exact le_rfl
      · positivity

theorem fading₂ : HasFadingWeights (neighbours (𝕜 := 𝕜)) w₂ := by
  refine ⟨fun n hn => ⟨fun k => ?_, hasSum_ite ?_, fun a => ?_⟩, fun k => ?_⟩
  · unfold w₂; split_ifs <;> norm_num
  · rw [sum_pair (by omega)]; norm_num
  · simp only [w₂]
    rw [tsum_ite, sum_pair (by omega), neighbours, RCLike.real_smul_eq_coe_mul,
      RCLike.real_smul_eq_coe_mul]
    push_cast
    ring
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop k] with n hn
    refine (ite_eq_right ?_).symm
    simp only [mem_insert, mem_singleton]
    omega

theorem fading₃ : HasFadingWeights (rising (𝕜 := 𝕜)) w₃ := by
  refine ⟨fun n hn => ⟨fun k => ?_, hasSum_ite ?_, fun a => ?_⟩, fun k => ?_⟩
  · unfold w₃; split_ifs <;> positivity
  · have : (n : ℝ) ≠ 0 := by norm_cast; omega
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [← sum_div, ← mul_sum, gauss]
    field_simp
  · have : (n : 𝕜) ≠ 0 := by norm_cast; omega
    have : (n : 𝕜) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
    simp only [w₃]
    rw [tsum_ite, rising, gauss, sum_div]
    refine sum_congr rfl fun k _ => ?_
    rw [RCLike.real_smul_eq_coe_mul]
    push_cast
    field_simp
  · have z : Tendsto (fun n : ℕ => 2 * (k : ℝ) * (1 / (n : ℝ))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_atTop_nhds_zero_nat.const_mul (2 * (k : ℝ))
    refine squeeze_zero (fun n => ?_) (fun n => ?_) z
    · unfold w₃; split_ifs <;> positivity
    · unfold w₃; split_ifs with h
      · have : (1 : ℝ) ≤ n := by have := mem_Icc.1 h; exact_mod_cast this.1.trans this.2
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
      · positivity

/-- Drill `dev.ana.series.abel.fading-weights/which-keep-limits`, for real and for complex numbers.
Options 0, 2 and 3 keep limits: their weights are not negative, add up to `1`, and every single place
loses its weight. Option 1 does not: from `1, 0, 0, 0, …`, which goes to `0`, it makes a sequence that is
`1/2` for all `n ≥ 2`. In general it goes to `(a₁ + l)/2` if `a_n` goes to `l`. -/
theorem which_keep_limits :
    (KeepsLimits (mean (𝕜 := 𝕜)) ∧ ¬ KeepsLimits (withFirst (𝕜 := 𝕜)) ∧
      KeepsLimits (neighbours (𝕜 := 𝕜)) ∧ KeepsLimits (rising (𝕜 := 𝕜))) ∧
    (HasFadingWeights (mean (𝕜 := 𝕜)) w₀ ∧ HasFadingWeights (neighbours (𝕜 := 𝕜)) w₂ ∧
      HasFadingWeights (rising (𝕜 := 𝕜)) w₃) ∧
    (Tendsto (fun n : ℕ => if n = 1 then (1 : 𝕜) else 0) atTop (𝓝 0) ∧
      ∀ n, 2 ≤ n → withFirst (fun n => if n = 1 then (1 : 𝕜) else 0) n = 1 / 2) ∧
    (∀ (a : ℕ → 𝕜) (l : 𝕜), Tendsto a atTop (𝓝 l) →
      Tendsto (withFirst a) atTop (𝓝 ((a 1 + l) / 2))) := by
  have ex : Tendsto (fun n : ℕ => if n = 1 then (1 : 𝕜) else 0) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with n hn
    exact (ite_eq_right (by omega)).symm
  have half : ∀ n, 2 ≤ n → withFirst (fun n => if n = 1 then (1 : 𝕜) else 0) n = 1 / 2 :=
    fun n hn => by simp [withFirst, show n ≠ 1 by omega]
  refine ⟨⟨fading₀.keepsLimits, fun h => ?_, fading₂.keepsLimits, fading₃.keepsLimits⟩,
    ⟨fading₀, fading₂, fading₃⟩, ⟨ex, half⟩, fun a l ha => (ha.const_add _).div_const 2⟩
  have c : Tendsto (fun _ : ℕ => (1 / 2 : 𝕜)) atTop (𝓝 0) :=
    (h _ 0 ex).congr' ((eventually_ge_atTop 2).mono half)
  exact one_div_ne_zero two_ne_zero (tendsto_nhds_unique tendsto_const_nhds c)

end Weights

/-! ### There and back -/

/-- `f(x) = a₀ + a₁x + a₂x² + ⋯` for all `0 ≤ x < 1`: the partial sums go to `f(x)`. -/
def BelongsTo (f : ℝ → ℂ) (a : ℕ → ℂ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → x < 1 → Tendsto (fun N => ∑ n ∈ range N, a n * (x : ℂ) ^ n) atTop (𝓝 (f x))

/-- Then the sums converge absolutely, since they lie inside the circle. -/
theorem BelongsTo.hasSum {f : ℝ → ℂ} {a : ℕ → ℂ} (h : BelongsTo f a) {x : ℝ} (h0 : 0 ≤ x)
    (h1 : x < 1) : (Summable fun n => ‖a n * (x : ℂ) ^ n‖) ∧
      HasSum (fun n => a n * (x : ℂ) ^ n) (f x) := by
  obtain ⟨y, hx, hy⟩ := exists_between h1
  have r := le_radius (c := a) (z := (y : ℂ)) ⟨_, h y (h0.trans hx.le) hy⟩
  have s := (powerSeries a).1 (x : ℂ) (lt_of_lt_of_le (by
    rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h0,
      Real.norm_of_nonneg (h0.trans hx.le)]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg h0).2 hx) r)
  have t := s.of_norm.hasSum
  rw [tendsto_nhds_unique t.tendsto_sum_nat (h x h0 h1)] at t
  exact ⟨s, t⟩

/-- The function determines the coefficients. -/
theorem BelongsTo.unique {f : ℝ → ℂ} {a b : ℕ → ℂ} (ha : BelongsTo f a) (hb : BelongsTo f b) :
    a = b := by
  let p := FormalMultilinearSeries.ofScalars ℂ (a - b)
  have z : ∀ x : ℝ, 0 ≤ x → x < 1 → p.sum (x : ℂ) = 0 := fun x h0 h1 => by
    have := (ha.hasSum h0 h1).2.sub (hb.hasSum h0 h1).2
    rw [sub_self] at this
    rw [← this.tsum_eq]
    refine tsum_congr fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, Pi.sub_apply, sub_mul]
  have pos : 0 < p.radius := by
    have h : ((1 / 2 : NNReal) : ENNReal) ≤ p.radius := by
      refine p.le_radius_of_summable ?_
      have s := ((ha.hasSum (x := 1 / 2) (by norm_num) (by norm_num)).2.summable.sub
        (hb.hasSum (x := 1 / 2) (by norm_num) (by norm_num)).2.summable).norm
      refine s.congr fun n => ?_
      rw [FormalMultilinearSeries.ofScalars_norm, ← sub_mul, norm_mul, norm_pow, Complex.norm_real]
      norm_num
    exact lt_of_lt_of_le (by norm_num) h
  have hp := (p.hasFPowerSeriesOnBall pos).hasFPowerSeriesAt
  have ev : ∀ᶠ w in 𝓝 (0 : ℂ), p.sum w = 0 := by
    refine hp.analyticAt.frequently_zero_iff_eventually_zero.1 ?_
    have t : Tendsto (fun n : ℕ => (((1 / ((n : ℝ) + 1)) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · exact (Complex.continuous_ofReal.tendsto 0).comp
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      · have : 1 / ((n : ℝ) + 1) ≠ 0 := by positivity
        exact Complex.ofReal_ne_zero.2 this
    refine t.frequently ((eventually_gt_atTop 0).mono fun n hn => ?_).frequently
    have : (0 : ℝ) < n := by exact_mod_cast hn
    exact z _ (by positivity) ((div_lt_one (by positivity)).2 (by linarith))
  have := (FormalMultilinearSeries.ofScalars_series_eq_zero (𝕜 := ℂ) (E := ℂ)).1 (hp.eq_zero_of_eventually ev)
  exact sub_eq_zero.1 this

/-- The coefficients `1, -1, 1, -1, …`. -/
def grandi (n : ℕ) : ℂ := (-1) ^ n

/-- The coefficients `1/2, 1/4, 1/8, …`. -/
noncomputable def halves (n : ℕ) : ℂ := 1 / 2 ^ (n + 1)

/-- The coefficients `1, 0, -1, 0, 1, 0, -1, …`. -/
def slow (n : ℕ) : ℂ := if Even n then (-1) ^ (n / 2) else 0

/-- The coefficients of `3 - x + x⁵`. -/
def poly (n : ℕ) : ℂ := if n = 0 then 3 else if n = 1 then -1 else if n = 5 then 1 else 0

theorem grandi_belongs : BelongsTo (fun x => 1 / (1 + x)) grandi := fun x h0 h1 => by
  have := (hasSum_geometric_of_norm_lt_one (ξ := -(x : ℂ))
    (by rwa [norm_neg, Complex.norm_real, Real.norm_of_nonneg h0])).tendsto_sum_nat
  simpa [grandi, neg_pow (x : ℂ)] using this

theorem halves_belongs : BelongsTo (fun x => 1 / (2 - x)) halves := fun x h0 h1 => by
  have := ((hasSum_geometric_of_norm_lt_one (ξ := (x : ℂ) / 2) (by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h0]; norm_num; linarith)).mul_left
      (1 / 2)).tendsto_sum_nat
  have ne : (2 - x : ℂ) ≠ 0 := by
    have : (2 - x : ℝ) ≠ 0 := by linarith
    exact_mod_cast this
  have ne' : (1 - x / 2 : ℂ) ≠ 0 := fun h => ne (by linear_combination 2 * h)
  have e : (1 / 2 : ℂ) * (1 - (x : ℂ) / 2)⁻¹ = 1 / (2 - (x : ℂ)) := by field_simp
  rw [e] at this
  refine this.congr fun N => sum_congr rfl fun n _ => ?_
  rw [halves, div_pow, pow_succ]
  field_simp

theorem slow_belongs : BelongsTo (fun x => 1 / (1 + x ^ 2)) slow := fun x h0 h1 => by
  have g := hasSum_geometric_of_norm_lt_one (ξ := -(x : ℂ) ^ 2)
    (by rw [norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg h0]
        exact pow_lt_one₀ h0 h1 two_ne_zero)
  have := (HasSum.even_add_odd (f := fun n => slow n * (x : ℂ) ^ n)
    (g.congr_fun fun k => ?_) (hasSum_zero.congr_fun fun k => ?_)).tendsto_sum_nat
  · simpa using this
  · simp only [slow, even_two_mul, ite_true]
    rw [Nat.mul_div_cancel_left k two_pos, pow_mul, neg_pow ((x : ℂ) ^ 2)]
  · simp [slow]

theorem poly_sum (y : ℂ) {N : ℕ} (h : 6 ≤ N) :
    ∑ n ∈ range N, poly n * y ^ n = 3 - y + y ^ 5 := by
  rw [← sum_subset (range_mono h) fun n _ hn => by
    have : 6 ≤ n := by simpa using hn
    rw [poly, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]]
  simp [sum_range_succ, poly]
  ring

theorem poly_belongs : BelongsTo (fun x => 3 - x + x ^ 5) poly := fun _ _ _ =>
  tendsto_const_nhds.congr' ((eventually_ge_atTop 6).mono fun _ h => (poly_sum _ h).symm)

theorem grandi_not_zero : ¬ Tendsto grandi atTop (𝓝 0) := fun h => by
  have := h.norm
  simp only [grandi, norm_pow, norm_neg, norm_one, one_pow, norm_zero] at this
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds this)

theorem slow_not_zero : ¬ Tendsto slow atTop (𝓝 0) := fun h => by
  have t : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    tendsto_atTop_mono (fun m => by dsimp; omega) tendsto_id
  have := (h.comp t).norm
  simp only [Function.comp_def, slow, even_two_mul, ite_true, norm_pow, norm_neg, norm_one, one_pow,
    norm_zero] at this
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds this)

/-- Drill `dev.ana.series.abel.fading-weights/has-the-sum-a-value`. Each of the four functions belongs to
exactly one power series. For options 1 and 3 the sum `a₀ + a₁ + a₂ + ⋯` has a value, namely `1` and `3`;
for options 0 and 2 the `a_n` are `1, -1, 1, …` and `1, 0, -1, 0, 1, 0, -1, …`, they do not go to `0`,
and the sum has no value. All four functions have a limit for `x → 1`. -/
theorem has_the_sum_a_value :
    ((¬ ∃ a, BelongsTo (fun x => 1 / (1 + x)) a ∧ converges a) ∧
      (∃ a, BelongsTo (fun x => 1 / (2 - x)) a ∧ converges a) ∧
      (¬ ∃ a, BelongsTo (fun x => 1 / (1 + x ^ 2)) a ∧ converges a) ∧
      (∃ a, BelongsTo (fun x => 3 - x + x ^ 5) a ∧ converges a)) ∧
    ((∀ a, BelongsTo (fun x => 1 / (1 + x)) a ↔ a = grandi) ∧
      (∀ a, BelongsTo (fun x => 1 / (2 - x)) a ↔ a = halves) ∧
      (∀ a, BelongsTo (fun x => 1 / (1 + x ^ 2)) a ↔ a = slow) ∧
      (∀ a, BelongsTo (fun x => 3 - x + x ^ 5) a ↔ a = poly)) ∧
    (¬ Tendsto grandi atTop (𝓝 0) ∧ ¬ Tendsto slow atTop (𝓝 0)) ∧
    (Tendsto (fun N => ∑ n ∈ range N, halves n) atTop (𝓝 1) ∧
      Tendsto (fun N => ∑ n ∈ range N, poly n) atTop (𝓝 3)) ∧
    (∀ x : ℝ, x < 1 → 1 / (2 - x) = 1 / 2 * (1 / (1 - x / 2))) ∧
    (Tendsto (fun x : ℝ => 1 / (1 + x)) (𝓝[<] 1) (𝓝 (1 / 2)) ∧
      Tendsto (fun x : ℝ => 1 / (2 - x)) (𝓝[<] 1) (𝓝 1) ∧
      Tendsto (fun x : ℝ => 1 / (1 + x ^ 2)) (𝓝[<] 1) (𝓝 (1 / 2)) ∧
      Tendsto (fun x : ℝ => 3 - x + x ^ 5) (𝓝[<] 1) (𝓝 3)) := by
  have only : ∀ {f : ℝ → ℂ} {b : ℕ → ℂ}, BelongsTo f b → ∀ a, BelongsTo f a ↔ a = b :=
    fun hb a => ⟨fun ha => ha.unique hb, fun h => h ▸ hb⟩
  have v1 : Tendsto (fun N => ∑ n ∈ range N, halves n) atTop (𝓝 1) := by
    have := ((hasSum_geometric_of_norm_lt_one (ξ := (1 / 2 : ℂ)) (by norm_num)).mul_left
      (1 / 2)).tendsto_sum_nat
    rw [show (1 / 2 : ℂ) * (1 - 1 / 2)⁻¹ = 1 by norm_num] at this
    refine this.congr fun N => sum_congr rfl fun n _ => ?_
    rw [halves, div_pow, one_pow, pow_succ]
    field_simp
  have v3 : Tendsto (fun N => ∑ n ∈ range N, poly n) atTop (𝓝 3) := by
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop 6).mono fun N h => ?_)
    have := poly_sum 1 h
    simp only [one_pow, mul_one] at this
    exact (this.trans (by norm_num)).symm
  have lim : ∀ {f : ℝ → ℝ} {s : ℝ}, ContinuousAt f 1 → f 1 = s → Tendsto f (𝓝[<] 1) (𝓝 s) :=
    fun h e => e ▸ h.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨⟨?_, ⟨_, halves_belongs, 1, v1⟩, ?_, ⟨_, poly_belongs, 3, v3⟩⟩,
    ⟨only grandi_belongs, only halves_belongs, only slow_belongs, only poly_belongs⟩,
    ⟨grandi_not_zero, slow_not_zero⟩, ⟨v1, v3⟩, fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, ha, v⟩
    exact grandi_not_zero (ha.unique grandi_belongs ▸ tendsto_zero v)
  · rintro ⟨a, ha, v⟩
    exact slow_not_zero (ha.unique slow_belongs ▸ tendsto_zero v)
  · have h1 : 2 - x ≠ 0 := by linarith
    have h2 : 1 - x / 2 ≠ 0 := by linarith
    field_simp
  · exact lim (by fun_prop (disch := norm_num)) (by norm_num)
  · exact lim (by fun_prop (disch := norm_num)) (by norm_num)
  · exact lim (by fun_prop (disch := norm_num)) (by norm_num)
  · exact lim (by fun_prop) (by norm_num)

/-- The situation of the drill `which-condition`: `f(x) = a₀ + a₁x + a₂x² + ⋯` for `0 ≤ x < 1` with real
`a_n`, and `f(x)` goes to `s` if `x` goes to `1` from below. -/
def Setting (a : ℕ → ℝ) (f : ℝ → ℝ) (s : ℝ) : Prop :=
  (∀ x : ℝ, 0 ≤ x → x < 1 → Tendsto (fun N => ∑ n ∈ range N, a n * x ^ n) atTop (𝓝 (f x))) ∧
    Tendsto f (𝓝[<] 1) (𝓝 s)

/-- The condition `P` on the terms is enough for `a₀ + a₁ + a₂ + ⋯ = s`. -/
def Enough (P : (ℕ → ℝ) → Prop) : Prop :=
  ∀ a f s, Setting a f s → P a → Tendsto (fun N => ∑ n ∈ range N, a n) atTop (𝓝 s)

theorem Setting.belongs {a : ℕ → ℝ} {f : ℝ → ℝ} {s : ℝ} (h : Setting a f s) :
    BelongsTo (fun x => f x) (fun n => a n) := fun x h0 h1 => by
  refine ((Complex.continuous_ofReal.tendsto _).comp (h.1 x h0 h1)).congr fun N => ?_
  simp

theorem near_one : ∀ᶠ x : ℝ in 𝓝[<] 1, 0 ≤ x ∧ x < 1 := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (zero_lt_one' ℝ))] with x h1 h0
  exact ⟨le_of_lt h0, h1⟩

/-- The estimate of the explanation for terms that are not negative. -/
theorem partial_le {a : ℕ → ℝ} {f : ℝ → ℝ} {s : ℝ} (h : Setting a f s) (p : ∀ n, 0 ≤ a n) :
    (∀ (N : ℕ) (x : ℝ), 0 ≤ x → x < 1 → ∑ n ∈ range N, a n * x ^ n ≤ f x ∧ f x ≤ s) ∧
      ∀ N : ℕ, ∑ n ∈ range N, a n ≤ s := by
  have up : ∀ (N : ℕ) (x : ℝ), 0 ≤ x → x < 1 → ∑ n ∈ range N, a n * x ^ n ≤ f x :=
    fun N x h0 h1 => by
      have m : Monotone fun N => ∑ n ∈ range N, a n * x ^ n := fun i j hij =>
        sum_le_sum_of_subset_of_nonneg (range_mono hij) fun n _ _ =>
          mul_nonneg (p n) (pow_nonneg h0 n)
      exact m.ge_of_tendsto (h.1 x h0 h1) N
  have top : ∀ x : ℝ, 0 ≤ x → x < 1 → f x ≤ s := fun x h0 h1 => by
    refine ge_of_tendsto h.2 ?_
    filter_upwards [near_one, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h1)] with y hy hxy
    refine le_of_tendsto_of_tendsto' (h.1 x h0 h1) (h.1 y hy.1 hy.2) fun N => ?_
    exact sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 (le_of_lt hxy) n) (p n)
  refine ⟨fun N x h0 h1 => ⟨up N x h0 h1, top x h0 h1⟩, fun N => ?_⟩
  have c : ContinuousAt (fun x : ℝ => ∑ n ∈ range N, a n * x ^ n) 1 := by fun_prop
  have t := c.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
  simp only [one_pow, mul_one] at t
  exact le_of_tendsto t (near_one.mono fun x hx => (up N x hx.1 hx.2).trans (top x hx.1 hx.2))

theorem enough_nonneg : Enough fun a => ∀ n, 0 ≤ a n := fun a f s h p => by
  have m : Monotone fun N => ∑ n ∈ range N, a n := fun i j hij =>
    sum_le_sum_of_subset_of_nonneg (range_mono hij) fun n _ _ => p n
  have t := tendsto_atTop_ciSup m ⟨s, by rintro _ ⟨N, rfl⟩; exact (partial_le h p).2 N⟩
  have ab := Real.tendsto_tsum_powerSeries_nhdsWithin_lt t
  have e : Tendsto f (𝓝[<] 1) (𝓝 (⨆ N, ∑ n ∈ range N, a n)) := by
    refine ab.congr' (near_one.mono fun x hx => ?_)
    have := (h.belongs.hasSum hx.1 hx.2).2
    exact HasSum.tsum_eq (by exact_mod_cast this)
  rwa [tendsto_nhds_unique e h.2] at t

theorem enough_tauber : Enough fun a => Tendsto (fun n : ℕ => n * a n) atTop (𝓝 0) :=
  fun a f s h p => by
    have t := Lessons.Tauberian.Tauber.tauber (fun n => (a n : ℂ)) s
      (fun x h0 h1 => (h.belongs.hasSum h0 h1).2.summable)
      (((Complex.continuous_ofReal.tendsto s).comp h.2).congr'
        (near_one.mono fun x hx => (h.belongs.hasSum hx.1 hx.2).2.tsum_eq.symm))
      (((Complex.continuous_ofReal.tendsto 0).comp p).congr fun n => by simp)
    refine (tendsto_add_atTop_iff_nat 1).1 (((Complex.continuous_re.tendsto _).comp t).congr
      fun N => ?_)
    simp

/-- If only the first `100` terms after `a₀` may be different from `0`, then for `0 ≤ x < 1` the function
`f` is a polynomial, and `s` is the sum of its coefficients. (Nothing is supposed about `f(1)`.) -/
theorem finite_case {a : ℕ → ℝ} {f : ℝ → ℝ} {s : ℝ} (h : Setting a f s)
    (p : ∀ n, 100 < n → a n = 0) :
    (∀ x : ℝ, 0 ≤ x → x < 1 → f x = ∑ n ∈ range 101, a n * x ^ n) ∧
      s = ∑ n ∈ range 101, a n ∧ Tendsto (fun N => ∑ n ∈ range N, a n) atTop (𝓝 s) := by
  have e : ∀ (x : ℝ) (N : ℕ), 101 ≤ N →
      ∑ n ∈ range 101, a n * x ^ n = ∑ n ∈ range N, a n * x ^ n := fun x N hN =>
    sum_subset (range_mono hN) fun n _ hn => by
    rw [p n (Nat.lt_of_succ_le (not_lt.1 fun h => hn (mem_range.2 h))), zero_mul]
  have f1 : ∀ x : ℝ, 0 ≤ x → x < 1 → f x = ∑ n ∈ range 101, a n * x ^ n := fun x h0 h1 =>
    tendsto_nhds_unique (h.1 x h0 h1)
      (tendsto_const_nhds.congr' ((eventually_ge_atTop 101).mono (e x)))
  have c : ContinuousAt (fun x : ℝ => ∑ n ∈ range 101, a n * x ^ n) 1 := by fun_prop
  have t := (c.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))).congr'
    (near_one.mono fun x hx => (f1 x hx.1 hx.2).symm)
  have s1 : s = ∑ n ∈ range 101, a n := by
    rw [tendsto_nhds_unique h.2 t]; simp only [one_pow, mul_one]
  refine ⟨f1, s1, ?_⟩
  rw [s1]
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop 101).mono fun N hN => ?_)
  simpa only [one_pow, mul_one] using e 1 N hN

/-- Drill `dev.ana.series.abel.fading-weights/which-condition`. Options 0, 1 and 3 are enough: terms that
are not negative, `n a_n → 0` (Tauber's theorem), and `a_n = 0` for `n > 100`. Bounded terms (option 2)
are not enough: `1 - 1 + 1 - ⋯` belongs to `1/(1 + x)`, which goes to `1/2`, and has no value. The rest
is the explanation: for terms that are not negative `a₀ + ⋯ + a_N x^N ≤ f(x) ≤ s`, so no partial sum is
larger than `s`; and in the last case `f` is a polynomial for `0 ≤ x < 1`, whose coefficients
add up to `s`. -/
theorem which_condition :
    (Enough (fun a => ∀ n, 0 ≤ a n) ∧
      Enough (fun a => Tendsto (fun n : ℕ => n * a n) atTop (𝓝 0)) ∧
      ¬ Enough (fun a => ∃ M, ∀ n, |a n| ≤ M) ∧
      Enough (fun a => ∀ n, 100 < n → a n = 0)) ∧
    (∀ a f s, Setting a f s → (∀ n, 0 ≤ a n) →
      (∀ (N : ℕ) (x : ℝ), 0 ≤ x → x < 1 → ∑ n ∈ range N, a n * x ^ n ≤ f x ∧ f x ≤ s) ∧
      ∀ N : ℕ, ∑ n ∈ range N, a n ≤ s) ∧
    (∀ a f s, Setting a f s → (∀ n, 100 < n → a n = 0) →
      (∀ x : ℝ, 0 ≤ x → x < 1 → f x = ∑ n ∈ range 101, a n * x ^ n) ∧
      s = ∑ n ∈ range 101, a n) ∧
    (Setting (fun n => (-1) ^ n) (fun x => 1 / (1 + x)) (1 / 2) ∧
      (∀ n : ℕ, |(-1 : ℝ) ^ n| ≤ 1) ∧
      ¬ ∃ t : ℝ, Tendsto (fun N => ∑ n ∈ range N, (-1 : ℝ) ^ n) atTop (𝓝 t)) := by
  have set : Setting (fun n => (-1) ^ n) (fun x => 1 / (1 + x)) (1 / 2) := by
    refine ⟨fun x h0 h1 => ?_, ?_⟩
    · have := (hasSum_geometric_of_abs_lt_one (r := -x)
        (by rwa [abs_neg, abs_of_nonneg h0])).tendsto_sum_nat
      simpa [neg_pow x] using this
    · have c : ContinuousAt (fun x : ℝ => 1 / (1 + x)) 1 := by fun_prop (disch := norm_num)
      have t := c.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
      rwa [show 1 / (1 + 1 : ℝ) = 1 / 2 by norm_num] at t
  have bd : ∀ n : ℕ, |(-1 : ℝ) ^ n| ≤ 1 := fun n => by simp
  have no : ¬ ∃ t : ℝ, Tendsto (fun N => ∑ n ∈ range N, (-1 : ℝ) ^ n) atTop (𝓝 t) := by
    rintro ⟨t, ht⟩
    refine grandi_not_zero (tendsto_zero ⟨t, ?_⟩)
    refine ((Complex.continuous_ofReal.tendsto t).comp ht).congr fun N => ?_
    rw [Function.comp_apply, Complex.ofReal_sum]
    simp only [grandi, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
  exact ⟨⟨enough_nonneg, enough_tauber, fun h => no ⟨_, h _ _ _ set ⟨1, bd⟩⟩,
    fun a f s h p => (finite_case h p).2.2⟩, fun a f s => partial_le,
    fun a f s h p => ⟨(finite_case h p).1, (finite_case h p).2.1⟩, set, bd, no⟩

end Arche.Drills.Items.FadingWeights
