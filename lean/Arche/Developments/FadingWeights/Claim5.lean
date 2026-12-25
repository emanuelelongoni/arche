import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.FadingWeights.Claim5

open Filter Finset Topology

/-!
Certificate for the claim `m5` of `dev.ana.series.abel.fading-weights`, stated in the section
"A power series is an average". The proof is the one of the text: the power series is the average of
the partial sums with the weights `(1 - x) x^n`, and the theorem on fading weights does the rest.
-/

/-- The partial sum `a 0 + ... + a n`. -/
def partialSum (a : ℕ → ℂ) (n : ℕ) : ℂ := ∑ i ∈ range (n + 1), a i

/-- The value of the power series at `x`. -/
noncomputable def f (a : ℕ → ℂ) (x : ℝ) : ℂ := ∑' n, a n * (x : ℂ) ^ n

/-- The theorem on fading weights (the claim `m3`): weights that are not negative, add up to `1` and
fade find the limit. -/
lemma fading (w : ℕ → ℕ → ℝ) (nonneg : ∀ n k, 0 ≤ w n k) (one : ∀ n, HasSum (w n) 1)
    (fade : ∀ k, Tendsto (fun n => w n k) atTop (𝓝 0))
    (u : ℕ → ℂ) (l : ℂ) (h : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun n => ∑' k, (w n k : ℂ) * u k) atTop (𝓝 l) := by
  have hd : Tendsto (fun k => ‖u k - l‖) atTop (𝓝 0) := by
    simpa using (h.sub_const l).norm
  obtain ⟨C, hC⟩ := hd.bddAbove_range
  have bound (k : ℕ) : ‖u k - l‖ ≤ C := hC ⟨k, rfl⟩
  have summable (n : ℕ) : Summable (fun k => (w n k : ℂ) * (u k - l)) := by
    refine Summable.of_norm_bounded ((one n).summable.mul_right C) (fun k => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (nonneg n k)]
    exact mul_le_mul_of_nonneg_left (bound k) (nonneg n k)
  have split (n : ℕ) : ∑' k, (w n k : ℂ) * u k = ∑' k, (w n k : ℂ) * (u k - l) + l := by
    have o : HasSum (fun k => (w n k : ℂ) * l) l := by
      simpa using (Complex.hasSum_ofReal.2 (one n)).mul_right l
    rw [← ((summable n).hasSum.add o).tsum_eq]
    exact tsum_congr (fun k => by ring)
  refine Metric.tendsto_nhds.2 (fun ε he => ?_)
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hd.eventually (gt_mem_nhds (half_pos he)))
  have head : Tendsto (fun n => ∑ k ∈ range K, w n k * C) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (range K) (fun k _ => (fade k).mul_const C)
  filter_upwards [head.eventually (gt_mem_nhds (half_pos he))] with n hn
  have maj : HasSum (fun k => (if k ∈ range K then w n k * C else 0) + w n k * (ε / 2))
      (∑ k ∈ range K, w n k * C + 1 * (ε / 2)) := by
    refine HasSum.add ?_ ((one n).mul_right _)
    have := hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) (s := range K)
      (f := fun k => if k ∈ range K then w n k * C else 0) (fun k hk => ite_eq_right hk)
    rwa [sum_congr rfl (fun k hk => ite_eq_left hk)] at this
  rw [dist_eq_norm, split, add_sub_cancel_right]
  refine (tsum_of_norm_bounded maj (fun k => ?_)).trans_lt (by linarith)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (nonneg n k)]
  have c0 : 0 ≤ C := (norm_nonneg _).trans (bound 0)
  have p := nonneg n k
  split_ifs with hk
  · have := mul_le_mul_of_nonneg_left (bound k) p
    have : 0 ≤ w n k * (ε / 2) := by positivity
    linarith
  · rw [zero_add]
    exact mul_le_mul_of_nonneg_left (hK k (by simpa using hk)).le p

/-- Numbers with a limit, multiplied by `x^n`, have a sum that converges absolutely. -/
lemma absolute {u : ℕ → ℂ} {l : ℂ} (h : Tendsto u atTop (𝓝 l)) {x : ℝ} (h0 : 0 ≤ x)
    (h1 : x < 1) : Summable (fun n => ‖u n * (x : ℂ) ^ n‖) := by
  obtain ⟨C, hC⟩ := h.norm.bddAbove_range
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((summable_geometric_of_lt_one h0 h1).mul_left C)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h0]
  exact mul_le_mul_of_nonneg_right (hC ⟨n, rfl⟩) (pow_nonneg h0 n)

/-- The terms of a sum with a value go to 0. -/
lemma terms {a : ℕ → ℂ} {s : ℂ} (h : Tendsto (partialSum a) atTop (𝓝 s)) :
    Tendsto a atTop (𝓝 0) := by
  refine (tendsto_add_atTop_iff_nat 1).1 ?_
  have := ((tendsto_add_atTop_iff_nat 1).2 h).sub h
  rw [sub_self] at this
  refine this.congr (fun n => ?_)
  rw [partialSum, partialSum, sum_range_succ _ (n + 1), add_sub_cancel_left]

/-- `f(x) = (1 - x) (s_0 + s_1 x + s_2 x² + ...)`. -/
lemma average {a : ℕ → ℂ} {s : ℂ} (h : Tendsto (partialSum a) atTop (𝓝 s)) {x : ℝ}
    (h0 : 0 ≤ x) (h1 : x < 1) :
    f a x = (1 - (x : ℂ)) * ∑' n, partialSum a n * (x : ℂ) ^ n := by
  have A := (absolute (terms h) h0 h1).of_norm
  have S := (absolute h h0 h1).of_norm
  have shift : f a x = a 0 + ∑' n, a (n + 1) * (x : ℂ) ^ (n + 1) := by
    rw [f, A.tsum_eq_zero_add, pow_zero, mul_one]
  have S' : ∑' n, partialSum a n * (x : ℂ) ^ n =
      a 0 + ∑' n, partialSum a (n + 1) * (x : ℂ) ^ (n + 1) := by
    rw [S.tsum_eq_zero_add, pow_zero, mul_one]
    simp [partialSum]
  have diff : ∑' n, a (n + 1) * (x : ℂ) ^ (n + 1) =
      ∑' n, partialSum a (n + 1) * (x : ℂ) ^ (n + 1) -
        (x : ℂ) * ∑' n, partialSum a n * (x : ℂ) ^ n := by
    rw [← tsum_mul_left, ← ((summable_nat_add_iff 1).2 S).tsum_sub (S.mul_left _)]
    refine tsum_congr (fun n => ?_)
    rw [partialSum, sum_range_succ _ (n + 1), ← partialSum]
    ring
  rw [shift, diff, sub_mul, one_mul]
  nth_rewrite 2 [S']
  ring

lemma nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) : 0 ≤ (1 - x) * x ^ n :=
  mul_nonneg (sub_nonneg.2 h1.le) (pow_nonneg h0 n)

lemma one {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : HasSum (fun n => (1 - x) * x ^ n) 1 := by
  have := (hasSum_geometric_of_lt_one h0 h1).mul_left (1 - x)
  rwa [mul_inv_cancel₀ (sub_pos.2 h1).ne'] at this

lemma fade (n : ℕ) : Tendsto (fun x : ℝ => (1 - x) * x ^ n) (𝓝[<] 1) (𝓝 0) := by
  have h : Continuous (fun x : ℝ => (1 - x) * x ^ n) := by fun_prop
  simpa using (h.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))

/-- Abel's theorem, from the theorem on fading weights along every sequence that goes to 1. -/
lemma abel {a : ℕ → ℂ} {s : ℂ} (h : Tendsto (partialSum a) atTop (𝓝 s)) :
    Tendsto (f a) (𝓝[<] 1) (𝓝 s) := by
  refine tendsto_of_seq_tendsto (fun x hx => ?_)
  have ev : ∀ᶠ m in atTop, 0 ≤ x m ∧ x m < 1 :=
    (hx.eventually (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one))).mp
      ((hx.eventually self_mem_nhdsWithin).mono fun m h1 h0 => ⟨le_of_lt h0, h1⟩)
  obtain ⟨M, hM⟩ := eventually_atTop.1 ev
  have inside (m : ℕ) := hM (m + M) (Nat.le_add_left M m)
  refine (tendsto_add_atTop_iff_nat M).1 ?_
  refine (fading (fun m n => (1 - x (m + M)) * x (m + M) ^ n)
    (fun m n => nonneg (inside m).1 (inside m).2 n) (fun m => one (inside m).1 (inside m).2)
    (fun n => (fade n).comp ((tendsto_add_atTop_iff_nat M).2 hx)) (partialSum a) s h).congr ?_
  intro m
  rw [Function.comp_apply, average h (inside m).1 (inside m).2, ← tsum_mul_left]
  refine tsum_congr (fun n => ?_)
  push_cast
  ring

/-- The claim `m5`. -/
theorem certificate :
    -- the weights `(1 - x) x^n` are not negative and add up to 1, and each goes to 0 for `x → 1`
    (∀ x : ℝ, 0 ≤ x → x < 1 →
      (∀ n : ℕ, 0 ≤ (1 - x) * x ^ n) ∧ HasSum (fun n : ℕ => (1 - x) * x ^ n) 1) ∧
    (∀ n : ℕ, Tendsto (fun x : ℝ => (1 - x) * x ^ n) (𝓝[<] 1) (𝓝 0)) ∧
    -- let `a 0 + a 1 + ...` have the value `s`
    (∀ (a : ℕ → ℂ) (s : ℂ), Tendsto (partialSum a) atTop (𝓝 s) →
      -- both sums converge absolutely, and `f(x)` is the average of the partial sums
      (∀ x : ℝ, 0 ≤ x → x < 1 →
        Summable (fun n => ‖a n * (x : ℂ) ^ n‖) ∧
        Summable (fun n => ‖partialSum a n * (x : ℂ) ^ n‖) ∧
        f a x = (1 - (x : ℂ)) * ∑' n, partialSum a n * (x : ℂ) ^ n) ∧
      -- Abel's theorem
      Tendsto (f a) (𝓝[<] 1) (𝓝 s)) ∧
    -- the same along the radius to a point `z`
    (∀ (c : ℕ → ℂ) (z s : ℂ), Tendsto (partialSum (fun n => c n * z ^ n)) atTop (𝓝 s) →
      (∀ x : ℝ, 0 ≤ x → x < 1 → Summable (fun n => ‖c n * ((x : ℂ) * z) ^ n‖)) ∧
      Tendsto (fun x : ℝ => ∑' n, c n * ((x : ℂ) * z) ^ n) (𝓝[<] 1) (𝓝 s)) := by
  have e (c : ℕ → ℂ) (z : ℂ) (x : ℝ) (n : ℕ) :
      c n * z ^ n * (x : ℂ) ^ n = c n * ((x : ℂ) * z) ^ n := by rw [mul_pow]; ring
  refine ⟨fun x h0 h1 => ⟨nonneg h0 h1, one h0 h1⟩, fade, fun a s h => ⟨fun x h0 h1 =>
    ⟨absolute (terms h) h0 h1, absolute h h0 h1, average h h0 h1⟩, abel h⟩, fun c z s h => ⟨?_, ?_⟩⟩
  · intro x h0 h1
    simpa only [e] using absolute (terms h) h0 h1
  · refine (abel h).congr (fun x => ?_)
    exact tsum_congr (e c z x)

end Arche.Developments.FadingWeights.Claim5
