import Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter3.Shared

noncomputable section
open Real
namespace Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter3.Escape
set_option autoImplicit false

open Set Shared

/-- A lower bound on the derivative along the interval gives the same bound
on the secant slope, allowing one-sided data at both endpoints. -/
private theorem rise {x v : ℝ → ℝ} {T m : ℝ} (hT : 0 < T)
    (dx : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (v t) (Icc 0 T) t)
    (hv : ∀ t ∈ Ioo 0 T, m ≤ v t) : m * T ≤ x T - x 0 := by
  obtain ⟨t, ht, eq⟩ := exists_hasDerivAt_eq_slope x v hT
    (fun s hs => (dx s hs).continuousWithinAt)
    (fun s hs => (dx s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
  rw [sub_zero] at eq
  exact (le_div_iff₀ hT).mp ((hv t ht).trans_eq eq)

private theorem time_bound {x b : ℝ → ℝ} {T m : ℝ} (hT : 0 < T)
    (dx : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (rhs b t (x t)) (Icc 0 T) t)
    (hv : ∀ t ∈ Ioo 0 T, m * (1 + (x t - 1/2)^2) ≤ rhs b t (x t)) : m * T < π := by
  have le : m * T ≤ arctan (x T - 1/2) - arctan (x 0 - 1/2) := by
    refine rise (x := fun t => arctan (x t - 1/2))
      (v := fun t => 1 / (1 + (x t - 1/2)^2) * rhs b t (x t)) hT
      (fun t ht => ((dx t ht).sub_const (1/2)).arctan) ?_
    intro t ht
    rw [one_div, inv_mul_eq_div]
    exact (le_div_iff₀ (by positivity)).mpr (hv t ht)
  linarith [arctan_lt_pi_div_two (x T - 1/2), neg_pi_div_two_lt_arctan (x 0 - 1/2)]

/-- On the first eight units of time the forcing is bounded below. Even
the worst initial decline leaves sufficiently large starts high enough
to force the shifted angle to increase at least half a radian per unit. -/
theorem large (b : ℝ → ℝ) (hb : Continuous b) : ∃ M : ℝ, ∀ x, Scalar b x → x 0 ≤ M := by
  obtain ⟨u,_,hu⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 8)) hb.continuousOn
  let B := |b u|
  have hB : 0 ≤ B := abs_nonneg _
  have low (s : ℝ) (hs : s ∈ Icc (0:ℝ) 8) : -B ≤ b s :=
    (neg_abs_le _).trans (hu hs)
  refine ⟨9 * B + 12, ?_⟩
  intro x hx
  by_contra! h
  have dx (T : ℝ) (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivWithinAt x (rhs b s (x s)) (Icc 0 T) s :=
    (hx s hs.1).mono Icc_subset_Ici_self
  have fast (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 8) :
      (1/2) * (1 + (x t - 1/2)^2) ≤ rhs b t (x t) := by
    have le : (-B-1) * t ≤ x t - x 0 := by
      refine rise (v := fun s => rhs b s (x s)) ht.1 (dx t) ?_
      intro s hs
      unfold rhs
      nlinarith [low s ⟨hs.1.le,hs.2.le.trans ht.2.le⟩, sq_nonneg (x s - 1/2)]
    have high : B + 4 ≤ x t := by
      nlinarith [mul_nonneg hB (sub_nonneg.mpr ht.2.le), ht.2]
    unfold rhs
    nlinarith [low t (Ioo_subset_Icc_self ht), sq_nonneg (x t - 2)]
  have lt := time_bound (by norm_num : (0:ℝ) < 8) (dx 8) fast
  linarith [pi_lt_four]

theorem example_escape (x : ℝ → ℝ) (hx : ∀ t ∈ Icc 0 Real.pi,
    HasDerivWithinAt x (rhs (fun s => 2 * Real.exp (-(1/16) * s)) t (x t))
      (Icc 0 Real.pi) t) : False := by
  have bad := time_bound (m := 1) pi_pos hx (by
    intro t ht
    unfold rhs
    nlinarith [add_one_le_exp (-(1/16) * t), ht.2, pi_lt_four])
  linarith

end Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter3.Escape
