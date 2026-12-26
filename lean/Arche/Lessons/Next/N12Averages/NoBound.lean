import Arche.Lessons.Next.N12Averages.Shared

/-!
# Averages without a common bound

The variables are numbered from `0`. `S X n` is the sum of the first `n` variables.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Averages.NoBound
open _root_.MeasureTheory ProbabilityTheory Set Filter Topology
open Arche.Lessons.Next.N12Averages.Shared

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Variables with finite variances of at most `v` and with the same expectation `m`, any two of
them independent. -/
structure Family (P : Measure Ω) (X : ℕ → Ω → ℝ) (m v : ℝ) : Prop where
  meas : ∀ i, Measurable (X i)
  sq : ∀ i, MemLp (X i) 2 P
  indep : Pairwise fun i j => IndepFun (X i) (X j) P
  mean : ∀ i, ∫ ω, X i ω ∂P = m
  var : ∀ i, Var[X i; P] ≤ v

variable {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {m v : ℝ}

/-! ## Step 1: part (a) -/

/-- The variables `X_i - m` have the expectation `0`, and the expectation of the square is the
variance. -/
lemma centred (h : Family P X m v) : Centred P (fun i ω => X i ω - m) v := by
  refine ⟨fun i => (h.sq i).sub (memLp_const m), fun i j ij => ?_, fun i => ?_, fun i => ?_⟩
  · exact (h.indep ij).comp (measurable_id.sub_const m) (measurable_id.sub_const m)
  · rw [integral_sub ((h.sq i).integrable (by norm_num)) (integrable_const _), h.mean]; simp
  · have := h.var i
    rwa [variance_eq_integral (h.meas i).aemeasurable, h.mean] at this

lemma at_squares (h : Family P X m v) :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => S X (k ^ 2) ω / (k : ℝ) ^ 2) atTop (𝓝 m) := by
  -- the chance of `|S_n - n m| ≥ n ε` is at most `v / (n ε²)`, and the lemma of Borel and Cantelli
  filter_upwards [squares (centred h)] with ω hω
  have := hω.add_const m
  rw [zero_add] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have k0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [S_sub]
  push_cast
  field_simp
  ring

/-! ## Step 2: part (b) -/

omit [MeasurableSpace Ω] in
/-- Sums of nonnegative terms do not decrease. -/
lemma mono {ω : Ω} (h0 : ∀ i, 0 ≤ X i ω) {a b : ℕ} (ab : a ≤ b) : S X a ω ≤ S X b ω :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 ab) fun i _ _ => h0 i

lemma ratio : Tendsto (fun k : ℕ => (k : ℝ) ^ 2 / ((k : ℝ) + 1) ^ 2) atTop (𝓝 1) := by
  have := (tendsto_natCast_div_add_atTop (1 : ℝ)).pow 2
  simpa [div_pow] using this

omit [MeasurableSpace Ω] in
/-- The average at the time `n` is caught between the sums at the squares `k²` and `(k+1)²`. -/
lemma caught {ω : Ω} (h0 : ∀ i, 0 ≤ X i ω)
    (h : Tendsto (fun k : ℕ => S X (k ^ 2) ω / (k : ℝ) ^ 2) atTop (𝓝 m)) :
    Tendsto (fun n : ℕ => S X n ω / n) atTop (𝓝 m) := by
  have low : Tendsto (fun k : ℕ => (k : ℝ) ^ 2 / ((k : ℝ) + 1) ^ 2 *
      (S X (k ^ 2) ω / (k : ℝ) ^ 2)) atTop (𝓝 m) := by simpa using ratio.mul h
  have high : Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ 2 / (k : ℝ) ^ 2 *
      (S X ((k + 1) ^ 2) ω / ((k : ℝ) + 1) ^ 2)) atTop (𝓝 m) := by
    have r := ratio.inv₀ one_ne_zero
    simp only [inv_div, inv_one] at r
    have s := h.comp (tendsto_add_atTop_nat 1)
    simp only [Function.comp_def, Nat.cast_add, Nat.cast_one] at s
    simpa using r.mul s
  have facts : ∀ᶠ n : ℕ in atTop,
      (n.sqrt : ℝ) ^ 2 / ((n.sqrt : ℝ) + 1) ^ 2 * (S X (n.sqrt ^ 2) ω / (n.sqrt : ℝ) ^ 2)
        ≤ S X n ω / n ∧
      S X n ω / n ≤ ((n.sqrt : ℝ) + 1) ^ 2 / (n.sqrt : ℝ) ^ 2 *
        (S X ((n.sqrt + 1) ^ 2) ω / ((n.sqrt : ℝ) + 1) ^ 2) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have k0 : (0 : ℝ) < n.sqrt := by exact_mod_cast Nat.sqrt_pos.2 hn
    have h1 : (n.sqrt : ℝ) ^ 2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
    have h2 : (n : ℝ) ≤ ((n.sqrt : ℝ) + 1) ^ 2 := by exact_mod_cast (Nat.lt_succ_sqrt' n).le
    have s1 : S X (n.sqrt ^ 2) ω ≤ S X n ω := mono h0 (Nat.sqrt_le' n)
    have s2 : S X n ω ≤ S X ((n.sqrt + 1) ^ 2) ω := mono h0 (Nat.lt_succ_sqrt' n).le
    have p : 0 ≤ S X n ω := Finset.sum_nonneg fun i _ => h0 i
    constructor
    · rw [show (n.sqrt : ℝ) ^ 2 / ((n.sqrt : ℝ) + 1) ^ 2 * (S X (n.sqrt ^ 2) ω / (n.sqrt : ℝ) ^ 2)
          = S X (n.sqrt ^ 2) ω / ((n.sqrt : ℝ) + 1) ^ 2 by field_simp]
      exact div_le_div₀ p s1 n0 h2
    · rw [show ((n.sqrt : ℝ) + 1) ^ 2 / (n.sqrt : ℝ) ^ 2 *
          (S X ((n.sqrt + 1) ^ 2) ω / ((n.sqrt : ℝ) + 1) ^ 2)
          = S X ((n.sqrt + 1) ^ 2) ω / (n.sqrt : ℝ) ^ 2 by field_simp]
      exact div_le_div₀ (p.trans s2) s2 (by positivity) h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (low.comp tendsto_sqrt)
    (high.comp tendsto_sqrt) (facts.mono fun _ h => h.1) (facts.mono fun _ h => h.2)

/-- Part (b). -/
lemma nonneg (h : Family P X m v) (h0 : ∀ i ω, 0 ≤ X i ω) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => S X n ω / n) atTop (𝓝 m) := by
  filter_upwards [at_squares h] with ω hω using caught (fun i => h0 i ω) hω

/-! ## Step 3: part (c) -/

/-- The variables `X_i + c` have the expectation `m + c` and the same variances. -/
lemma shifted (h : Family P X m v) (c : ℝ) : Family P (fun i ω => X i ω + c) (m + c) v := by
  refine ⟨fun i => (h.meas i).add_const c, fun i => (h.sq i).add (memLp_const c), fun i j ij => ?_,
    fun i => ?_, fun i => ?_⟩
  · exact (h.indep ij).comp (measurable_id.add_const c) (measurable_id.add_const c)
  · rw [integral_add ((h.sq i).integrable (by norm_num)) (integrable_const _), h.mean]; simp
  · rw [variance_add_const (h.meas i).aestronglyMeasurable]; exact h.var i

/-- Part (c). -/
lemma bounded_below (h : Family P X m v) {c : ℝ} (hc : ∀ i ω, -c ≤ X i ω) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => S X n ω / n) atTop (𝓝 m) := by
  filter_upwards [nonneg (shifted h c) fun i ω => by linarith [hc i ω]] with ω hω
  have := hω.sub_const c
  rw [add_sub_cancel_right] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : S (fun i ω => X i ω + c) n ω = S X n ω + n * c := by
    simp [S, Finset.sum_add_distrib]
  rw [e]
  field_simp
  ring

/-! ## Why the first argument fails -/

/-- A single term may be large: there are variables as in the problem for which the difference
`S_2 - S_1` between the times `n = 2` and `k² = 1` exceeds every number with a positive chance. -/
lemma no_bound : ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (X : ℕ → ℝ → ℝ) (m v : ℝ),
    0 ≤ v ∧ Family P X m v ∧ (∀ i ω, 0 ≤ X i ω) ∧
      ∀ B : ℝ, 0 < P {ω | B < S X 2 ω - S X (1 ^ 2) ω} := by
  let P : Measure ℝ := gaussianReal 0 1
  let m : ℝ := ∫ ω, |ω| ∂P
  -- the second variable is `|ω|`, the others are constant
  let X : ℕ → ℝ → ℝ := fun i ω => if i = 1 then |ω| else m
  have X1 : X 1 = fun ω => |ω| := by funext ω; simp [X]
  have Xc {i : ℕ} (h : i ≠ 1) : X i = fun _ => m := by funext ω; simp [X, h]
  have m0 : 0 ≤ m := integral_nonneg fun ω => abs_nonneg ω
  refine ⟨P, inferInstance, X, m, Var[X 1; P], variance_nonneg _ _,
    ⟨fun i => ?_, fun i => ?_, fun i j ij => ?_, fun i => ?_, fun i => ?_⟩, fun i ω => ?_,
    fun B => ?_⟩
  · by_cases h : i = 1
    · rw [h, X1]; exact measurable_id.abs
    · rw [Xc h]; exact measurable_const
  · by_cases h : i = 1
    · rw [h, X1]; exact (memLp_id_gaussianReal 2).abs
    · rw [Xc h]; exact memLp_const m
  · change IndepFun (X i) (X j) P
    by_cases h : i = 1
    · rw [Xc fun e => ij (h.trans e.symm)]; exact (indepFun_const_left m _).symm
    · rw [Xc h]; exact indepFun_const_left m _
  · by_cases h : i = 1
    · rw [h, X1]
    · rw [Xc h]; simp
  · by_cases h : i = 1
    · rw [h]
    · have z : Var[X i; P] = 0 := by
        rw [Xc h, variance_eq_integral aemeasurable_const]; simp
      rw [z]; exact variance_nonneg _ _
  · by_cases h : i = 1 <;> simp [X, h, m0]
  · have e : {ω : ℝ | B < S X 2 ω - S X (1 ^ 2) ω} = {ω | B < |ω|} := by
      ext ω; simp [S, Finset.sum_range_succ, X]
    rw [e, pos_iff_ne_zero]
    intro z
    have vol := gaussianReal_absolutelyContinuous' 0 (one_ne_zero) z
    refine (IsOpen.measure_pos volume (isOpen_lt continuous_const continuous_abs)
      ⟨|B| + 1, ?_⟩).ne' vol
    change B < |(|B| + 1)|
    rw [abs_of_nonneg (by positivity)]
    linarith [le_abs_self B]

/-- Certifies `x.prob.averages.no-bound.solution`. Variables, any two of them independent, with the
same expectation `m` and with variances of at most `v`. (a), (b) If `X_i ≥ 0`, then almost surely
`S_{k²} / k² → m`, and almost surely `S_n / n → m`. In (b) the difference between `S_n` and
`S_{k²}` need not have a bound. (c) The same holds if `X_i ≥ -c`. -/
theorem no_common_bound :
    (∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
      (m v : ℝ), Family P X m v → (∀ i ω, 0 ≤ X i ω) →
        (∀ᵐ ω ∂P, Tendsto (fun k : ℕ => S X (k ^ 2) ω / (k : ℝ) ^ 2) atTop (𝓝 m)) ∧
        ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => S X n ω / n) atTop (𝓝 m)) ∧
    (∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (X : ℕ → ℝ → ℝ) (m v : ℝ),
      0 ≤ v ∧ Family P X m v ∧ (∀ i ω, 0 ≤ X i ω) ∧
        ∀ B : ℝ, 0 < P {ω | B < S X 2 ω - S X (1 ^ 2) ω}) ∧
    ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
      (m v c : ℝ), 0 ≤ c → Family P X m v → (∀ i ω, -c ≤ X i ω) →
        (∀ᵐ ω ∂P, Tendsto (fun k : ℕ => S X (k ^ 2) ω / (k : ℝ) ^ 2) atTop (𝓝 m)) ∧
        ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => S X n ω / n) atTop (𝓝 m) :=
  ⟨fun _ _ _ _ _ _ _ h h0 => ⟨at_squares h, nonneg h h0⟩, no_bound,
    fun _ _ _ _ _ _ _ _ _ h hc => ⟨at_squares h, bounded_below h hc⟩⟩

end Arche.Lessons.Next.N12Averages.NoBound
