import Arche.Lessons.First.W5Operators.NotAttained

set_option autoImplicit false

namespace Arche.Developments.StickInTheDark.Claim5

/-!
Certificate for the claim `m5` of `dev.ana.operators.dual-norm.stick-in-the-dark`, stated in the
section "The other way round".

The null sequences `c0`, the functional `f` and the sequences `ones N` are those of the certificate
of `ana.operators.false-attained`. The entries are numbered from `0`, so the weights are
`1/2^(n+1)`.
-/

open Arche.Lessons.First.W5Operators.NotAttained
open Filter Topology

/-- If no entry is larger than `1`, the sum `x₀/2 + x₁/4 + …` is `1` only if all entries are `1`. The
sequence need not tend to `0`. -/
theorem all_one {x : ℕ → ℝ} (hx : ∀ n, |x n| ≤ 1)
    (h : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * x n) 1) (n : ℕ) : x n = 1 := by
  have pos (n : ℕ) : (0 : ℝ) < (1 / 2) ^ (n + 1) := by positivity
  have z := hasSum_weights.sub h
  rw [sub_self] at z
  have nn (n : ℕ) : 0 ≤ (1 / 2 : ℝ) ^ (n + 1) - (1 / 2 : ℝ) ^ (n + 1) * x n := by
    nlinarith [pos n, (abs_le.1 (hx n)).2]
  have e := congrFun ((hasSum_zero_iff_of_nonneg nn).1 z) n
  have e : (1 / 2 : ℝ) ^ (n + 1) - (1 / 2 : ℝ) ^ (n + 1) * x n = 0 := e
  have : (1 / 2 : ℝ) ^ (n + 1) * (1 - x n) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (pos n).ne'
  · linarith

/-- The claim `m5`. -/
theorem certificate :
    -- `c0` holds exactly the sequences that go to `0`
    ((∀ x : c0, Tendsto (fun n => x n) atTop (𝓝 0)) ∧
      ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) → ∃ x : c0, ∀ n, x n = u n) ∧
    -- the length is the largest size of an entry, and the space is complete
    (∀ x : c0, IsGreatest (Set.range fun n => |x n|) ‖x‖) ∧ CompleteSpace c0 ∧
    -- the bounded linear map `f`, and its norm
    (∀ x : c0, HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * x n) (f x)) ∧ ‖f‖ = 1 ∧
    -- its value for `N` ones and then zeros
    (∀ N, (∀ n, ones N n = if n < N then 1 else 0) ∧ ‖ones N‖ ≤ 1 ∧
      f (ones N) = 1 - 1 / 2 ^ N) ∧
    -- the norm is not reached
    (∀ x : c0, ‖x‖ ≤ 1 → |f x| < 1) ∧
    -- among all sequences with entries of size at most `1`, only the one with all entries `1` has
    -- the sum `1`, and only the one with all entries `-1` has the sum `-1`
    ∀ x : ℕ → ℝ, (∀ n, |x n| ≤ 1) →
      (HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * x n) 1 ↔ ∀ n, x n = 1) ∧
      (HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * x n) (-1) ↔ ∀ n, x n = -1) := by
  refine ⟨⟨tendsto_zero, fun u h => ⟨ofSeq u h, fun _ => rfl⟩⟩, norm_isGreatest, inferInstance,
    fun x => (summable x).hasSum, norm_f,
    fun N => ⟨ones_apply N, norm_ones_le N, by rw [f_ones, one_div_pow]⟩, fun _ => abs_f_lt,
    fun x hx => ⟨⟨all_one hx, fun h => ?_⟩, fun h n => ?_, fun h => ?_⟩⟩
  · simpa [h] using hasSum_weights
  · have := all_one (x := fun n => -x n) (by simpa using hx) (by simpa using h.neg) n
    linarith
  · simpa [h] using hasSum_weights.neg

end Arche.Developments.StickInTheDark.Claim5
