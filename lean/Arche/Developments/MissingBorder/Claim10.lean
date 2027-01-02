import Arche.Developments.MissingBorder.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

namespace Arche.Developments.MissingBorder.Claim10

/-!
Certificate for the claim `m10` of `dev.ana.line.supremum.the-missing-border`, stated in the section
"What else follows", under "Intervals inside each other hold on to something".
-/

/-- The ratios `r n`: begin with 1 and go on with the step. They are fractions. `r 0` is the `r_1`
of the claim. -/
def r : ℕ → ℚ
  | 0 => 1
  | n + 1 => (2 * r n + 2) / (r n + 2)

/-- The interval from a sheet to its half, among the real numbers. -/
noncomputable def I (n : ℕ) : Set ℝ := Set.Icc (r n : ℝ) (2 / r n)

theorem r_succ (n : ℕ) : r (n + 1) = step 2 (r n) := by rw [step_two, r]

/-- All `r n` are at least 1 and in the lower crowd, and the square comes close to 2. -/
theorem r_facts (n : ℕ) : 1 ≤ r n ∧ r n ^ 2 < 2 ∧ 2 - r n ^ 2 ≤ 1 / 2 ^ n := by
  induction n with
  | zero => norm_num [r]
  | succ n ih =>
    obtain ⟨a, b, c⟩ := ih
    have p : 0 < r n := by linarith
    have u := step_up one_lt_two p b
    have q : 4 ≤ (r n + 2) ^ 2 := by nlinarith
    have e : 2 - step 2 (r n) ^ 2 = 2 * (2 - r n ^ 2) / (r n + 2) ^ 2 := by
      have := step_sq_sub one_lt_two p
      rw [← neg_sub, this]; ring
    rw [r_succ]
    refine ⟨by linarith, u.2, ?_⟩
    rw [e]
    calc 2 * (2 - r n ^ 2) / (r n + 2) ^ 2 ≤ 2 * (2 - r n ^ 2) / 4 :=
          div_le_div_of_nonneg_left (by linarith) (by norm_num) q
      _ ≤ 1 / 2 ^ (n + 1) := by
          have : (1 : ℚ) / 2 ^ (n + 1) = 1 / 2 ^ n / 2 := by rw [pow_succ]; field_simp
          rw [this]; linarith

theorem r_lt (n : ℕ) : r n < r (n + 1) := by
  have h := r_facts n
  rw [r_succ]
  exact (step_up one_lt_two (by linarith) h.2.1).1

/-- `√2` is in every interval, and nothing else is. -/
theorem only (t : ℝ) : (∀ n, t ∈ I n) ↔ t = √2 := by
  have sq : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt zero_le_two
  have facts : ∀ n, (1 : ℝ) ≤ r n ∧ (r n : ℝ) ^ 2 < 2 ∧ 2 - (r n : ℝ) ^ 2 ≤ 1 / 2 ^ n := by
    intro n
    have h := r_facts n
    have c : ((2 - r n ^ 2 : ℚ) : ℝ) ≤ ((1 / 2 ^ n : ℚ) : ℝ) := Rat.cast_le.2 h.2.2
    push_cast at c
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2.1, c⟩
  have mem : ∀ n, √2 ∈ I n := by
    intro n
    have h := facts n
    have l : (r n : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le h.2.1.le
    refine ⟨l, ?_⟩
    rw [le_div_iff₀ (by linarith)]
    nlinarith [Real.sqrt_nonneg 2]
  constructor
  · intro h
    -- the length after `n` steps is at most `1/2^n`, and this is used for one large `n`
    by_contra ne
    have d : 0 < |t - √2| := abs_pos.2 (sub_ne_zero.2 ne)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / |t - √2|) (one_lt_two : (1 : ℝ) < 2)
    have f := facts n
    have len : (2 : ℝ) / r n - r n ≤ 1 / 2 ^ n := by
      have p : (0 : ℝ) < r n := by linarith
      have e : (2 : ℝ) / r n - r n = (2 - (r n : ℝ) ^ 2) / r n := by field_simp
      rw [e]
      exact (div_le_self (by linarith) f.1).trans f.2.2
    have dist : |t - √2| ≤ 1 / 2 ^ n :=
      (abs_sub_le_iff.2 ⟨sub_le_sub (h n).2 (mem n).1, sub_le_sub (mem n).2 (h n).1⟩).trans len
    rw [div_lt_iff₀ d] at hn
    rw [le_div_iff₀ (by positivity)] at dist
    linarith
  · rintro rfl
    exact mem

/-- The claim `m10`. The ends are fractions, since `r` takes its values in the fractions. -/
theorem certificate :
    -- the first intervals: from 1 to 2, from 4/3 to 3/2, from 7/5 to 10/7
    (r 0 = 1 ∧ 2 / r 0 = 2 ∧ r 1 = 4 / 3 ∧ 2 / r 1 = 3 / 2 ∧ r 2 = 7 / 5 ∧ 2 / r 2 = 10 / 7) ∧
    -- each goes from a smaller to a larger number and contains the next, which has other ends
    (∀ n, r n < 2 / r n ∧ I (n + 1) ⊆ I n ∧ r n < r (n + 1) ∧ 2 / r (n + 1) < 2 / r n) ∧
    -- the ends are fractions
    (∀ n, ∃ a b : ℚ, I n = Set.Icc (a : ℝ) b) ∧
    -- no fraction lies in all of them
    (¬ ∃ q : ℚ, ∀ n, (q : ℝ) ∈ I n) ∧
    -- `√2` is the only real number that does
    (∀ t : ℝ, (∀ n, t ∈ I n) ↔ t = √2) := by
  refine ⟨by norm_num [r], fun n => ?_, fun n => ⟨r n, 2 / r n, by simp [I]⟩, ?_, only⟩
  · have h := r_facts n
    have p : 0 < r n := by linarith
    have l := r_lt n
    have m : 2 / r (n + 1) < 2 / r n := div_lt_div_of_pos_left two_pos p l
    refine ⟨by rw [lt_div_iff₀ p]; nlinarith, Set.Icc_subset_Icc ?_ ?_, l, m⟩
    · exact_mod_cast l.le
    · exact_mod_cast m.le
  · rintro ⟨q, h⟩
    have e := (only q).1 h
    apply no_fraction q
    have : (q : ℝ) ^ 2 = 2 := by rw [e]; exact Real.sq_sqrt zero_le_two
    exact_mod_cast this

end Arche.Developments.MissingBorder.Claim10
