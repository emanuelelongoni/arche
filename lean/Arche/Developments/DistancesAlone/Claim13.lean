import Arche.Developments.DistancesAlone.Basic

set_option autoImplicit false

namespace Arche.Developments.DistancesAlone.Claim13

/-!
Certificate for the claim `m13` of `dev.ana.near.limits.distances-alone`, stated in the sentences on
`x²` after the theorem "What sequences see of a map" and on `1 + 4x` in the section "What must a map
promise?".
-/

open Filter Topology
open Arche.Lessons.First.W5Near.PowersOfTwo Arche.Lessons.First.W5Near.SameLimits

/-- The map `x ↦ x²` on the real line. -/
def f (x : ℝ) : ℝ := x ^ 2

/-- The map `x ↦ 1 + 4x` on the integers. -/
def g (x : ℤ) : ℤ := 1 + 4 * x

/-- A Cauchy sequence for the usual distance is one in the sense of Mathlib. -/
theorem cauchy_iff (x : ℕ → ℝ) : IsCauchy line x ↔ CauchySeq x := by
  rw [Metric.cauchySeq_iff]
  simp only [IsCauchy, line, Real.dist_eq]

/-- Squaring sends Cauchy sequences of real numbers to Cauchy sequences, because they converge and
squaring keeps limits. -/
theorem f_cauchy {x : ℕ → ℝ} (h : IsCauchy line x) : IsCauchy line fun n => f (x n) := by
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete ((cauchy_iff x).1 h)
  exact (cauchy_iff _).2 (hp.pow 2).cauchySeq

/-- For every `δ > 0` the points `1/δ` and `1/δ + δ/2` are closer than `δ`, and their squares differ by
more than `1`. -/
theorem f_witness {δ : ℝ} (hδ : 0 < δ) :
    line (1 / δ + δ / 2) (1 / δ) < δ ∧ 1 < line (f (1 / δ + δ / 2)) (f (1 / δ)) := by
  have e : (1 / δ + δ / 2) ^ 2 - (1 / δ) ^ 2 = 1 + δ ^ 2 / 4 := by field_simp; ring
  constructor
  · rw [line, add_sub_cancel_left, abs_of_pos (by positivity)]
    linarith
  · rw [line, f, f, e, abs_of_pos (by positivity)]
    linarith [pow_pos hδ 2]

theorem f_not_unif : ¬ UnifCont line line f := by
  intro h
  obtain ⟨δ, hδ, hf⟩ := h 1 one_pos
  obtain ⟨h1, h2⟩ := f_witness hδ
  exact lt_asymm h2 (hf _ _ h1)

/-- `g` divides every halving distance by `4`. -/
theorem g_dist (x y : ℤ) : d (g x) (g y) = d x y / 4 := by
  have e : g x - g y = 2 * (2 * (x - y)) := by unfold g; ring
  rw [d, d, e, size_two_mul, size_two_mul]
  ring

/-- The walk from `0` gives the sums `1 + 4 + ⋯ + 4^{n-1}`. -/
theorem g_walk (n : ℕ) : g^[n] 0 = s n := by
  induction n with
  | zero => simp [s]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, s_succ, g]
    linarith [three_s n]

/-- The claim `m13`. Here `s n = 1 + 4 + ⋯ + 4^{n-1}`. -/
theorem certificate :
    -- on the real line `x²` keeps Cauchy sequences and is not uniformly continuous
    ((∀ x, f x = x ^ 2) ∧ (∀ x : ℕ → ℝ, IsCauchy line x → IsCauchy line fun n => f (x n)) ∧
      ¬ UnifCont line line f) ∧
    -- on the integers `1 + 4x` divides every halving distance by `4`
    ((∀ x, g x = 1 + 4 * x) ∧ ∀ x y : ℤ, d (g x) (g y) = d x y / 4) ∧
    -- the walk from `0` gives the sums `1, 5, 21, 85, …`
    ((∀ n, g^[n] 0 = s n) ∧ (∀ n, s n = ∑ i ∈ Finset.range n, (4 : ℤ) ^ i) ∧
      s 1 = 1 ∧ s 2 = 5 ∧ s 3 = 21 ∧ s 4 = 85) ∧
    -- they converge to no integer, and `g` leaves no integer alone
    ((∀ t : ℤ, ¬ Lim d s t) ∧ (∀ t : ℤ, ¬ Lim d (fun n => g^[n] 0) t) ∧ ∀ t : ℤ, g t ≠ t) :=
  ⟨⟨fun _ => rfl, fun _ => f_cauchy, f_not_unif⟩, ⟨fun _ => rfl, g_dist⟩,
    ⟨g_walk, fun _ => rfl, by decide, by decide, by decide, by decide⟩,
    s_no_limit, fun t => by simp only [g_walk]; exact s_no_limit t, fun t => by unfold g; omega⟩

end Arche.Developments.DistancesAlone.Claim13
