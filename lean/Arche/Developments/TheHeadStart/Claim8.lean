import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.TheHeadStart.Claim8

open Filter Finset Topology

/-!
Certificate for the claim `m8` of `dev.ana.series.rearrangement.the-head-start`, stated in the
exercise "Another rhythm".

Index zero is the first term: `b i` and `s i` are the numbers `b_(i+1)` and `s_(i+1)` of the text.
`T s n` is the sum of the first `n` signs, as in the text.
-/

/-- `T_n = s_1 + ... + s_n`. -/
def T (s : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, s i

/-- The signs `+ + - -`, repeated. -/
def four (i : ℕ) : ℝ := if i % 4 < 2 then 1 else -1

/-- The signs `+ + -`, repeated. -/
def three (i : ℕ) : ℝ := if i % 3 < 2 then 1 else -1

/-- Part 2: `s_1 b_1 + ... + s_n b_n = T_n b_n + T_1 (b_1 - b_2) + ... + T_(n-1) (b_(n-1) - b_n)`,
for `n + 1` in place of `n`. -/
lemma parts (s b : ℕ → ℝ) (n : ℕ) : ∑ i ∈ range (n+1), s i * b i =
    T s (n+1) * b n + ∑ i ∈ range n, T s (i+1) * (b i - b (i+1)) := by
  induction n with
  | zero => simp [T]
  | succ n ih =>
    have e : T s (n+1+1) = T s (n+1) + s (n+1) := sum_range_succ _ _
    rw [sum_range_succ, ih, sum_range_succ _ n, e]
    ring

lemma collapse (b : ℕ → ℝ) (n : ℕ) : ∑ i ∈ range n, (b i - b (i+1)) = b 0 - b n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

lemma four_values (m : ℕ) :
    T four (4*m) = 0 ∧ T four (4*m+1) = 1 ∧ T four (4*m+2) = 2 ∧ T four (4*m+3) = 1 := by
  have step (n : ℕ) : T four (n+1) = T four n + four n := sum_range_succ _ _
  have f0 (m : ℕ) : four (4*m) = 1 := ite_eq_left (by omega)
  have f1 (m : ℕ) : four (4*m+1) = 1 := ite_eq_left (by omega)
  have f2 (m : ℕ) : four (4*m+2) = -1 := ite_eq_right (by omega)
  have f3 (m : ℕ) : four (4*m+3) = -1 := ite_eq_right (by omega)
  have zero : T four (4*m) = 0 := by
    induction m with
    | zero => simp [T]
    | succ m ih =>
      rw [show 4*(m+1) = 4*m+3+1 by ring, step, step (4*m+2), step (4*m+1), step (4*m), ih, f0, f1,
        f2, f3]
      norm_num
  refine ⟨zero, ?_, ?_, ?_⟩
  · rw [step, zero, f0]; norm_num
  · rw [step, step, zero, f0, f1]; norm_num
  · rw [step, step, step, zero, f0, f1, f2]; norm_num

lemma three_values (m : ℕ) : T three (3*m) = m := by
  have step (n : ℕ) : T three (n+1) = T three n + three n := sum_range_succ _ _
  have f0 (m : ℕ) : three (3*m) = 1 := ite_eq_left (by omega)
  have f1 (m : ℕ) : three (3*m+1) = 1 := ite_eq_left (by omega)
  have f2 (m : ℕ) : three (3*m+2) = -1 := ite_eq_right (by omega)
  induction m with
  | zero => simp [T]
  | succ m ih =>
    rw [show 3*(m+1) = 3*m+2+1 by ring, step, step (3*m+1), step (3*m), ih, f0, f1, f2]
    push_cast; ring

/-- The claim `m8`. -/
theorem certificate :
    -- the formula of part 2, for all real numbers
    (∀ (s b : ℕ → ℝ) (n : ℕ), ∑ i ∈ range (n+1), s i * b i =
      T s (n+1) * b n + ∑ i ∈ range n, T s (i+1) * (b i - b (i+1))) ∧
    -- part 3, for all real `s i` with bounded sums
    (∀ (b s : ℕ → ℝ) (M : ℝ), Antitone b → Tendsto b atTop (𝓝 0) → (∀ n, |T s n| ≤ M) →
      -- the first term of the formula goes to zero
      Tendsto (fun n => T s (n+1) * b n) atTop (𝓝 0) ∧
      -- the sizes of the others have sums of at most `M b_1`
      (∀ n, ∑ i ∈ range n, |T s (i+1) * (b i - b (i+1))| ≤ M * b 0) ∧
      Summable (fun i => |T s (i+1) * (b i - b (i+1))|) ∧
      -- so there is a value, the sum of these others
      Tendsto (fun n => ∑ i ∈ range n, s i * b i) atTop
        (𝓝 (∑' i, T s (i+1) * (b i - b (i+1))))) ∧
    -- part 1: the sums of `+ + - -` are `1, 2, 1, 0`, again and again, so they are bounded
    ((∀ m, T four (4*m+1) = 1 ∧ T four (4*m+2) = 2 ∧ T four (4*m+3) = 1 ∧ T four (4*m+4) = 0) ∧
      ∀ n, |T four n| ≤ 2) ∧
    -- those of `+ + -` are not
    ((∀ m, T three (3*m) = m) ∧ ¬ ∃ M, ∀ n, |T three n| ≤ M) := by
  refine ⟨parts, fun b s M hb h0 hM => ?_, ⟨fun m => ?_, fun n => ?_⟩, three_values, ?_⟩
  · have pos (n : ℕ) : 0 ≤ b n := hb.le_of_tendsto h0 n
    have M0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
    have first : Tendsto (fun n => T s (n+1) * b n) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n => M * b n) (fun n => ?_) (by simpa using h0.const_mul M)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pos n)]
      exact mul_le_mul_of_nonneg_right (hM _) (pos n)
    have bound (n : ℕ) : ∑ i ∈ range n, |T s (i+1) * (b i - b (i+1))| ≤ M * b 0 := by
      calc _ ≤ ∑ i ∈ range n, M * (b i - b (i+1)) := by
            refine sum_le_sum (fun i _ => ?_)
            have d : 0 ≤ b i - b (i+1) := sub_nonneg.mpr (hb (Nat.le_succ i))
            rw [abs_mul, abs_of_nonneg d]
            exact mul_le_mul_of_nonneg_right (hM _) d
        _ = M * (b 0 - b n) := by rw [← mul_sum, collapse]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [pos n]) M0
    have sum := summable_of_sum_range_le (fun _ => abs_nonneg _) bound
    refine ⟨first, bound, sum, (tendsto_add_atTop_iff_nat 1).mp ?_⟩
    simp_rw [parts]
    simpa using first.add sum.of_abs.hasSum.tendsto_sum_nat
  · have h := four_values m
    exact ⟨h.2.1, h.2.2.1, h.2.2.2, (four_values (m+1)).1⟩
  · obtain ⟨h0, h1, h2, h3⟩ := four_values (n/4)
    rcases (by omega : n = 4*(n/4) ∨ n = 4*(n/4)+1 ∨ n = 4*(n/4)+2 ∨ n = 4*(n/4)+3) with h|h|h|h <;>
      rw [h] <;> simp only [h0, h1, h2, h3] <;> norm_num
  · rintro ⟨M, hM⟩
    obtain ⟨m, hm⟩ := exists_nat_gt M
    have := hM (3*m)
    rw [three_values, abs_of_nonneg (Nat.cast_nonneg m)] at this
    linarith

end Arche.Developments.TheHeadStart.Claim8
