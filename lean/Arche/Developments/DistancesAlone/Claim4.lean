import Arche.Developments.DistancesAlone.Basic

set_option autoImplicit false

namespace Arche.Developments.DistancesAlone.Claim4

/-!
Certificate for the claim `m4` of `dev.ana.near.limits.distances-alone`, stated in
the example `1/x` of the section "What must a map promise?".
-/

open Filter Topology
open Arche.Lessons.First.W5Near.PowersOfTwo Arche.Lessons.First.W5Near.SameLimits

/-- The numbers `x` with `0 < x ≤ 1`. -/
abbrev X : Type := Set.Ioc (0 : ℝ) 1

/-- The usual distance on `X`. -/
def dX (x y : X) : ℝ := |(x : ℝ) - y|

/-- The map `f(x) = 1/x` on `X`. -/
noncomputable def f (x : X) : ℝ := 1 / (x : ℝ)

/-- The points `1, 1/2, 1/3, …`, counted from `n = 0`. -/
noncomputable def pt (n : ℕ) : X :=
  ⟨1 / ((n : ℝ) + 1), by positivity, by
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]⟩

theorem f_pt (n : ℕ) : f (pt n) = (n : ℝ) + 1 := by simp [f, pt]

/-- The estimate of the prose. -/
theorem estimate (p x : X) (h : |(x : ℝ) - p| < p / 2) :
    (p : ℝ) / 2 < x ∧ |f x - f p| = |(x : ℝ) - p| / (x * p) ∧
      |f x - f p| ≤ 2 / (p : ℝ) ^ 2 * |(x : ℝ) - p| := by
  have hp : (0 : ℝ) < p := p.2.1
  have hx : (0 : ℝ) < x := x.2.1
  have h1 : (p : ℝ) / 2 < x := by linarith [(abs_lt.1 h).1]
  have e : |f x - f p| = |(x : ℝ) - p| / (x * p) := by
    have : f x - f p = (p - x) / (x * p) := by unfold f; field_simp
    rw [this, abs_div, abs_of_pos (mul_pos hx hp), abs_sub_comm]
  refine ⟨h1, e, ?_⟩
  rw [e, div_eq_mul_inv, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [← one_div, div_le_div_iff₀ (mul_pos hx hp) (by positivity)]
  nlinarith

theorem delta (p x : X) (ε : ℝ) (h : |(x : ℝ) - p| < min (p / 2 : ℝ) ((p : ℝ) ^ 2 * ε / 2)) :
    |f x - f p| < ε := by
  have hp : (0 : ℝ) < p := p.2.1
  refine (estimate p x (h.trans_le (min_le_left _ _))).2.2.trans_lt ?_
  have h2 := h.trans_le (min_le_right _ _)
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  linarith

theorem cauchy : IsCauchy dX pt := by
  intro ε hε
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 lim.cauchySeq ε hε
  exact ⟨N, fun m hm n hn => by simpa [Real.dist_eq, dX, pt] using hN m hm n hn⟩

theorem not_cauchy : ¬ IsCauchy line fun n => f (pt n) := by
  intro h
  obtain ⟨N, hN⟩ := h 1 one_pos
  have := hN (N + 1) (by omega) N le_rfl
  simp [f_pt, line] at this

/-- The claim `m4`. -/
theorem certificate :
    -- the estimate, and the `δ` that it gives
    (∀ p x : X, |(x : ℝ) - p| < p / 2 → (p : ℝ) / 2 < x ∧
      |f x - f p| = |(x : ℝ) - p| / (x * p) ∧ |f x - f p| ≤ 2 / (p : ℝ) ^ 2 * |(x : ℝ) - p|) ∧
    (∀ (p x : X) (ε : ℝ), 0 < ε → |(x : ℝ) - p| < min (p / 2 : ℝ) ((p : ℝ) ^ 2 * ε / 2) →
      |f x - f p| < ε) ∧
    -- `f` is continuous, and not uniformly
    (∀ p, ContAt dX line f p) ∧ ¬ UnifCont dX line f ∧
    -- `1, 1/2, 1/3, …` is a Cauchy sequence, and `1, 2, 3, …` is not
    ((∀ n, (pt n : ℝ) = 1 / ((n : ℝ) + 1)) ∧ (∀ n, f (pt n) = (n : ℝ) + 1) ∧
      IsCauchy dX pt ∧ ¬ IsCauchy line fun n => f (pt n)) := by
  refine ⟨estimate, fun p x ε _ => delta p x ε, fun p ε hε => ?_,
    fun h => not_cauchy (h.cauchy cauchy), fun _ => rfl, f_pt, cauchy, not_cauchy⟩
  have hp : (0 : ℝ) < p := p.2.1
  exact ⟨_, lt_min (by positivity) (by positivity), fun x hx => delta p x ε hx⟩

end Arche.Developments.DistancesAlone.Claim4
