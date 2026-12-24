import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

open Set Metric Filter Topology Function
namespace Arche.Lessons.SmallDivisors.Shared

/-- A holomorphic function is injective near a point where its derivative is not `0`. -/
lemma injectiveNear {h : ℂ → ℂ} {a : ℂ} (an : AnalyticAt ℂ h a) (ne : deriv h a ≠ 0) :
    ∃ r > 0, InjOn h (ball a r) ∧ DifferentiableOn ℂ h (ball a r) := by
  have s := an.hasStrictDerivAt.hasStrictFDerivAt_equiv ne
  have inj : ∀ᶠ z in 𝓝 a, z ∈ (s.toOpenPartialHomeomorph h).source :=
    (s.toOpenPartialHomeomorph h).open_source.mem_nhds s.mem_toOpenPartialHomeomorph_source
  obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff_ball.mp (inj.and an.eventually_analyticAt)
  exact ⟨r, hr, (s.toOpenPartialHomeomorph h).injOn.mono fun z hz => (H z hz).1,
    fun z hz => (H z hz).2.differentiableAt.differentiableWithinAt⟩

/-- The number `e^{2πiα}` has the absolute value `1`. -/
lemma normRotation (α : ℝ) : ‖Complex.exp (2 * Real.pi * Complex.I * α)‖ = 1 := by
  have : Complex.exp (2 * Real.pi * Complex.I * α) =
      Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * Complex.I) := by
    congr 1; push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

/-- If `f (h z) = h (l z)` on a disc and `|l| = 1`, then `h` carries the iterates of the rotation
to the iterates of `f`. -/
lemma iterate {f h : ℂ → ℂ} {l : ℂ} {r : ℝ} (hl : ‖l‖ = 1)
    (eq : ∀ z ∈ ball (0 : ℂ) r, f (h z) = h (l * z)) (j : ℕ) {u : ℂ} (hu : u ∈ ball (0 : ℂ) r) :
    l ^ j * u ∈ ball (0 : ℂ) r ∧ f^[j] (h u) = h (l ^ j * u) := by
  have mem (j : ℕ) : l ^ j * u ∈ ball (0 : ℂ) r := by simpa [hl] using hu
  refine ⟨mem j, ?_⟩
  induction j with
  | zero => simp
  | succ j ih => rw [iterate_succ_apply', ih, eq _ (mem j), pow_succ', mul_assoc]

end Arche.Lessons.SmallDivisors.Shared
