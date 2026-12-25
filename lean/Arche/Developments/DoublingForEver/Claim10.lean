import Arche.Developments.DoublingForEver.Claim6
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.DoublingForEver.Claim10

open Filter Finset Topology
open Claim6 (partialSum average term)

/-!
Certificate for the claim `m10` of `dev.ana.tauberian.methods.doubling-for-ever`, stated in the problem
"What averages can never reach".

`partialSum a n` is `s_n = a_0 + ... + a_n`, `average a n` is `σ_n = (s_0 + ... + s_n)/(n + 1)`, and
`term n` is the term `(-1)^n (n + 1)` of `1 - 2 + 3 - 4 + ...`; all three are defined with the claim `m6`.
-/

section

variable {K : Type*} [RCLike K]

/-- `s_n/(n + 1) = σ_n - (n/(n + 1)) σ_(n - 1)` for `n ≥ 1`. -/
lemma sumFormula (a : ℕ → K) {n : ℕ} (hn : 1 ≤ n) :
    partialSum a n / ((n : K) + 1) = average a n - n / ((n : K) + 1) * average a (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : (m : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
  have h2 : ((m + 1 : ℕ) : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero (m + 1)
  rw [average, average, sum_range_succ _ (m + 1), Nat.add_sub_cancel]
  push_cast at h2 ⊢
  field_simp
  ring

/-- `a_n/(n + 1) = s_n/(n + 1) - (n/(n + 1)) (s_(n - 1)/n)` for `n ≥ 1`. -/
lemma termFormula (a : ℕ → K) {n : ℕ} (hn : 1 ≤ n) :
    a n / ((n : K) + 1) =
      partialSum a n / ((n : K) + 1) - n / ((n : K) + 1) * (partialSum a (n - 1) / n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [partialSum, partialSum, sum_range_succ _ (m + 1), Nat.add_sub_cancel]
  field_simp
  ring

/-- If `u n - (n/(n + 1)) u (n - 1)` is formed from numbers with the limit `l`, the result goes to 0. -/
lemma cancel {u v : ℕ → K} {l : K} (hu : Tendsto u atTop (𝓝 l)) (hv : Tendsto v atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => u n - n / ((n : K) + 1) * v (n - 1)) atTop (𝓝 0) := by
  have q : Tendsto (fun n : ℕ => (n : K) / ((n : K) + 1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop 1
  simpa using hu.sub (q.mul (hv.comp (tendsto_sub_atTop_nat 1)))

end

/-- The claim `m10`. -/
theorem certificate :
    -- let the averages of the partial sums of real or complex terms go to `s`
    (∀ (K : Type) [RCLike K] (a : ℕ → K),
      (∀ n : ℕ, 1 ≤ n →
        partialSum a n / ((n : K) + 1) = average a n - n / ((n : K) + 1) * average a (n - 1) ∧
        a n / ((n : K) + 1) =
          partialSum a n / ((n : K) + 1) - n / ((n : K) + 1) * (partialSum a (n - 1) / n)) ∧
      ∀ s : K, Tendsto (average a) atTop (𝓝 s) →
        Tendsto (fun n : ℕ => partialSum a n / ((n : K) + 1)) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ => a n / ((n : K) + 1)) atTop (𝓝 0)) ∧
    -- for `1 - 2 + 3 - ...` the quotient is `1` or `-1` and does not go to 0
    (∀ n : ℕ, term n / ((n : ℝ) + 1) = (-1) ^ n) ∧
    (¬ Tendsto (fun n : ℕ => term n / ((n : ℝ) + 1)) atTop (𝓝 0)) ∧
    (¬ ∃ s, Tendsto (average term) atTop (𝓝 s)) ∧
    -- for `1 + 1 + 1 + ...` it does, but the averages are `(n + 2)/2` and pass every bound
    Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) ∧
    (∀ n : ℕ, average (fun _ => (1 : ℝ)) n = (n + 2) / 2) ∧
    Tendsto (average fun _ => (1 : ℝ)) atTop atTop := by
  have first (K : Type) [RCLike K] (a : ℕ → K) (s : K) (h : Tendsto (average a) atTop (𝓝 s)) :
      Tendsto (fun n : ℕ => partialSum a n / ((n : K) + 1)) atTop (𝓝 0) :=
    (cancel h h).congr' ((eventually_ge_atTop 1).mono fun n hn => (sumFormula a hn).symm)
  have quotient (n : ℕ) : term n / ((n : ℝ) + 1) = (-1) ^ n := by
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [term, mul_div_cancel_right₀ _ this]
  have not : ¬ Tendsto (fun n : ℕ => term n / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    intro h
    have := h.norm
    simp [quotient] at this
  have second (K : Type) [RCLike K] (a : ℕ → K) (s : K) (h : Tendsto (average a) atTop (𝓝 s)) :
      Tendsto (fun n : ℕ => a n / ((n : K) + 1)) atTop (𝓝 0) := by
    refine (cancel (first K a s h) (first K a s h)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [termFormula a hn]
    congr 3
    rw [Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]
  have ones (n : ℕ) : average (fun _ => (1 : ℝ)) n = (n + 2) / 2 := by
    have s : ∀ n : ℕ, ∑ i ∈ range (n + 1), partialSum (fun _ => (1 : ℝ)) i
        = ((n : ℝ) + 1) * (n + 2) / 2 := by
      intro n
      induction n with
      | zero => simp [partialSum]
      | succ n ih =>
        rw [sum_range_succ, ih]
        simp [partialSum]
        ring
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [average, s]
    field_simp
  refine ⟨fun K _ a => ⟨fun n hn => ⟨sumFormula a hn, termFormula a hn⟩, fun s h =>
    ⟨first K a s h, second K a s h⟩⟩, quotient, not, fun ⟨s, h⟩ => not (second ℝ term s h),
    tendsto_one_div_add_atTop_nhds_zero_nat, ones, ?_⟩
  refine tendsto_atTop_mono (fun n => ?_)
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const (zero_lt_two))
  rw [ones]
  linarith

end Arche.Developments.DoublingForEver.Claim10
