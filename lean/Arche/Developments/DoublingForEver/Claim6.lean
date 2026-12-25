import Arche.Developments.FadingWeights.Claim3
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.DoublingForEver.Claim6

open Filter Finset Topology

/-!
Certificate for the claim `m6` of `dev.ana.tauberian.methods.doubling-for-ever`, stated in the section
"Averages and powers": the powers find what the averages find (Frobenius). The proof is the one of the
text: the step from the terms to the partial sums is done twice, and the theorem on fading weights
(`FadingWeights.Claim3`) does the rest.

The terms are real or complex numbers (`K` is `ℝ` or `ℂ`), and `x` is a real number.
-/

section

variable {K : Type*} [RCLike K]

/-- The partial sum `s_n = a_0 + ... + a_n`. -/
def partialSum (a : ℕ → K) (n : ℕ) : K := ∑ i ∈ range (n + 1), a i

/-- The average `σ_n = (s_0 + ... + s_n)/(n + 1)` of the partial sums. -/
noncomputable def average (a : ℕ → K) (n : ℕ) : K :=
  (∑ i ∈ range (n + 1), partialSum a i) / ((n : K) + 1)

/-- The value `f(x) = a_0 + a_1 x + a_2 x² + ...` of the power series. -/
noncomputable def f (a : ℕ → K) (x : ℝ) : K := ∑' n, a n * (x : K) ^ n

/-- One step from the partial sums back to the terms: it multiplies the power series by `1 - x`. -/
lemma step (a : ℕ → K) (x : ℝ) (z : K) (h : HasSum (fun n => partialSum a n * (x : K) ^ n) z) :
    HasSum (fun n => a n * (x : K) ^ n) ((1 - (x : K)) * z) := by
  apply (hasSum_nat_add_iff' 1).mp
  have t := ((hasSum_nat_add_iff' 1).mpr h).sub (h.mul_left (x : K))
  convert t using 1
  · funext n
    simp only [partialSum, sum_range_succ _ (n + 1), pow_succ]
    ring
  · simp [partialSum]
    ring

/-- The sums of the partial sums are `(n + 1) σ_n`. -/
lemma sums (a : ℕ → K) (n : ℕ) : partialSum (partialSum a) n = ((n : K) + 1) * average a n := by
  have : (n : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  rw [average, mul_div_cancel₀ _ this, partialSum]

/-- The weights add up to `1`. -/
lemma one {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    HasSum (fun n : ℕ => (1 - x) ^ 2 * (n + 1) * x ^ n) 1 := by
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one 1
    (r := x) (by simpa [Real.norm_eq_abs, abs_of_nonneg h0])).mul_left ((1 - x) ^ 2)
  have p : (1 - x) ^ 2 ≠ 0 := pow_ne_zero _ (sub_pos.2 h1).ne'
  simpa [mul_assoc, p] using h

lemma nonneg {x : ℝ} (h0 : 0 ≤ x) (n : ℕ) : 0 ≤ (1 - x) ^ 2 * (n + 1) * x ^ n := by positivity

lemma fade (n : ℕ) : Tendsto (fun x : ℝ => (1 - x) ^ 2 * (n + 1) * x ^ n) (𝓝[<] 1) (𝓝 0) := by
  have h : Continuous (fun x : ℝ => (1 - x) ^ 2 * (n + 1) * x ^ n) := by fun_prop
  simpa using (h.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))

/-- The numbers `x` with `0 ≤ x < 1` are all that matters for `x → 1` from below. -/
lemma near : ∀ᶠ x : ℝ in 𝓝[<] 1, 0 ≤ x ∧ x < 1 := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)]
    with x h1 h0
  exact ⟨le_of_lt h0, h1⟩

/-- The two sums of the text, for averages with a limit. -/
lemma inside {a : ℕ → K} {s : K} (h : Tendsto (average a) atTop (𝓝 s)) {x : ℝ} (h0 : 0 ≤ x)
    (h1 : x < 1) :
    Summable (fun n : ℕ => ‖((n : K) + 1) * average a n * (x : K) ^ n‖) ∧
    HasSum (fun n => a n * (x : K) ^ n)
      ((1 - (x : K)) ^ 2 * ∑' n : ℕ, ((n : K) + 1) * average a n * (x : K) ^ n) := by
  have p : (1 - x) ^ 2 ≠ 0 := pow_ne_zero _ (sub_pos.2 h1).ne'
  have S : Summable (fun n : ℕ => ‖((n : K) + 1) * average a n * (x : K) ^ n‖) := by
    have := (FadingWeights.Claim3.summable_weighted (nonneg h0) (one h0 h1).summable h).mul_left
      ((1 - x) ^ 2)⁻¹
    refine this.congr fun n => ?_
    have e : ‖(n : K) + 1‖ = n + 1 := by
      rw [← Nat.cast_add_one, RCLike.norm_natCast, Nat.cast_add_one]
    rw [norm_smul, Real.norm_of_nonneg (nonneg h0 n), norm_mul, norm_mul, e, norm_pow,
      RCLike.norm_ofReal, abs_of_nonneg h0]
    field_simp
  refine ⟨S, ?_⟩
  have H : HasSum (fun n => partialSum (partialSum a) n * (x : K) ^ n)
      (∑' n : ℕ, ((n : K) + 1) * average a n * (x : K) ^ n) := by
    simpa only [sums] using S.of_norm.hasSum
  have := step a x _ (step (partialSum a) x _ H)
  rwa [← mul_assoc, ← sq] at this

/-- The theorem of Frobenius. -/
lemma frobenius {a : ℕ → K} {s : K} (h : Tendsto (average a) atTop (𝓝 s)) :
    Tendsto (f a) (𝓝[<] 1) (𝓝 s) := by
  refine (FadingWeights.Claim3.fading_tendsto (near.mono fun x hx => nonneg hx.1)
    (near.mono fun x hx => one hx.1 hx.2) fade h).congr' ?_
  filter_upwards [near] with x hx
  rw [f, (inside h hx.1 hx.2).2.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [RCLike.real_smul_eq_coe_mul]
  push_cast
  ring

end

/-- The terms of `1 - 2 + 3 - 4 + ...`. -/
def term (n : ℕ) : ℝ := (-1) ^ n * (n + 1)

lemma termSums (m : ℕ) : partialSum term (2 * m) = m + 1 ∧ partialSum term (2 * m + 1) = -(m + 1) := by
  induction m with
  | zero => norm_num [partialSum, term, sum_range_succ]
  | succ m ih =>
    have e : partialSum term (2 * (m + 1)) = (m + 1 : ℕ) + 1 := by
      have := ih.2
      unfold partialSum at this ⊢
      rw [show 2 * (m + 1) + 1 = (2 * m + 1 + 1) + 1 by ring, sum_range_succ, this, term,
        show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul]
      push_cast
      norm_num
      ring
    refine ⟨e, ?_⟩
    unfold partialSum at e ⊢
    rw [sum_range_succ, e, term, pow_succ, pow_mul]
    push_cast
    norm_num
    ring

lemma termAverages (m : ℕ) :
    average term (2 * m + 1) = 0 ∧ average term (2 * m) = (m + 1) / (2 * m + 1) := by
  have o : ∀ m : ℕ, ∑ i ∈ range (2 * m), partialSum term i = 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
        (termSums m).1, (termSums m).2]
      ring
  constructor
  · rw [average, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, o, zero_div]
  · rw [average, sum_range_succ, o, (termSums m).1]
    push_cast
    ring

lemma noLimit : ¬ ∃ s, Tendsto (average term) atTop (𝓝 s) := by
  rintro ⟨s, h⟩
  have up : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    tendsto_atTop_mono (fun m => by simp only [id]; omega) tendsto_id
  have odd : Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop :=
    tendsto_atTop_mono (fun m => by simp only [id]; omega) tendsto_id
  have z : s = 0 := tendsto_nhds_unique (h.comp odd)
    (tendsto_const_nhds.congr fun m => (termAverages m).1.symm)
  have b : (1 / 2 : ℝ) ≤ s := ge_of_tendsto' (h.comp up) fun m => by
    rw [Function.comp_apply, (termAverages m).2, div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  linarith

lemma termSeries {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    HasSum (fun n => term n * x ^ n) (1 / (1 + x) ^ 2) := by
  have h := hasSum_choose_mul_geometric_of_norm_lt_one 1
    (r := -x) (by simpa [Real.norm_eq_abs, abs_of_nonneg h0])
  convert h using 1
  · funext n
    rw [term, neg_pow x n]
    simp
    ring
  · simp

/-- The claim `m6`. -/
theorem certificate :
    -- the weights `(1 - x)² (n + 1) x^n` are not negative and add up to 1, and each goes to 0 for `x → 1`
    (∀ x : ℝ, 0 ≤ x → x < 1 →
      (∀ n : ℕ, 0 ≤ (1 - x) ^ 2 * (n + 1) * x ^ n) ∧
      HasSum (fun n : ℕ => (1 - x) ^ 2 * (n + 1) * x ^ n) 1) ∧
    (∀ n : ℕ, Tendsto (fun x : ℝ => (1 - x) ^ 2 * (n + 1) * x ^ n) (𝓝[<] 1) (𝓝 0)) ∧
    -- let the averages of the partial sums of real or complex terms go to `s`
    (∀ (K : Type) [RCLike K] (a : ℕ → K) (s : K), Tendsto (average a) atTop (𝓝 s) →
      -- both series converge absolutely, and `f(x)` is the average of the `σ_n` with these weights
      (∀ x : ℝ, 0 ≤ x → x < 1 →
        Summable (fun n => ‖a n * (x : K) ^ n‖) ∧
        Summable (fun n : ℕ => ‖((n : K) + 1) * average a n * (x : K) ^ n‖) ∧
        f a x = (1 - (x : K)) ^ 2 * ∑' n : ℕ, ((n : K) + 1) * average a n * (x : K) ^ n) ∧
      -- `f(x)` finds the limit
      Tendsto (f a) (𝓝[<] 1) (𝓝 s)) ∧
    -- the averages for `1 - 2 + 3 - 4 + ...` have no limit: every second one is 0, the others are
    -- `(m + 1)/(2m + 1)`
    (∀ m : ℕ, average term (2 * m + 1) = 0 ∧ average term (2 * m) = (m + 1) / (2 * m + 1)) ∧
    (¬ ∃ s, Tendsto (average term) atTop (𝓝 s)) ∧
    -- but its power series has the sum `1/(1 + x)²`, which goes to `1/4`
    (∀ x : ℝ, 0 ≤ x → x < 1 → HasSum (fun n => term n * x ^ n) (1 / (1 + x) ^ 2)) ∧
    Tendsto (f term) (𝓝[<] 1) (𝓝 (1 / 4)) := by
  refine ⟨fun x h0 h1 => ⟨nonneg h0, one h0 h1⟩, fade, fun K _ a s h => ⟨fun x h0 h1 => ?_,
    frobenius h⟩, termAverages, noLimit, fun x => termSeries, ?_⟩
  · refine ⟨summable_norm_iff.2 (inside h h0 h1).2.summable, (inside h h0 h1).1, (inside h h0 h1).2.tsum_eq⟩
  · have c : Continuous fun x : ℝ => (1 + x) ^ 2 := by fun_prop
    have t : Tendsto (fun x : ℝ => 1 / (1 + x) ^ 2) (𝓝[<] 1) (𝓝 (1 / (1 + 1) ^ 2)) :=
      (tendsto_const_nhds.div (c.tendsto 1) (by norm_num)).mono_left nhdsWithin_le_nhds
    norm_num at t
    norm_num
    refine t.congr' ?_
    filter_upwards [near] with x hx
    have := (termSeries hx.1 hx.2).tsum_eq
    simpa [f] using this.symm

end Arche.Developments.DoublingForEver.Claim6
