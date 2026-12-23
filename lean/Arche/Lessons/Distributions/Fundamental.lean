import Arche.Lessons.Distributions.Laplace
import Arche.Lessons.Distributions.Radial
open Set Filter TopologicalSpace MeasureTheory Metric
open scoped Topology ContDiff
open Arche.Lessons.Distributions.Partial Arche.Lessons.Distributions.TestFunctions
open Arche.Lessons.Distributions.Shared Arche.Lessons.Distributions.FundamentalLine
open Arche.Lessons.Distributions.Laplace
open Arche.Lessons.Distributions.Spheres (lapR area)
namespace Arche.Lessons.Distributions.Fundamental

/-!
# Fundamental solutions of the Laplacian

Part (c) of `ana.distributions.fundamental`, and the whole statement.
-/

variable {n : ℕ}

/-- `(ΔT_k)(φ) = ∫ k Δφ`. -/
lemma lapD_ofFun {k : R n → ℂ} (hk : LocInt (⊤ : Opens (R n)) k) (φ : Test (⊤ : Opens (R n))) :
    Integrable (fun x => k x * lap φ x) ∧ lapD (ofFun k hk) φ = ∫ x, k x * lap φ x := by
  have e : (fun x => k x * lap φ x) = fun x => ∑ i, k x * dT i (dT i φ) x := by
    ext x; rw [lap, Finset.mul_sum]; rfl
  rw [e]
  have hi (i : Fin n) (_ : i ∈ Finset.univ) := integrable_mul hk (dT i (dT i φ))
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi, lapD, Distr.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dD_apply, dD_apply, neg_neg, ofFun_eq]

variable [NeZero n] {K : ℝ → ℝ}

/-- Step 3. If `K'(r) = 1/(ω_n r^{n-1})` for `r > 0`, where `ω_n` is the area of the unit sphere, then
`K(|x|)` is a fundamental solution of `Δ`. The real and the imaginary part of `φ` are treated
separately. -/
theorem radial (hK : ∀ r, 0 < r → HasDerivAt K (1 / (area n * r ^ (n - 1))) r)
    (hi : ∀ ρ, IntegrableOn (fun r => r ^ (n - 1) * K r) (Ioo 0 ρ))
    (h0 : Tendsto (fun r => K r * r ^ n) (𝓝[>] 0) (𝓝 0)) :
    ∃ h : LocInt (⊤ : Opens (R n)) (fun x : R n => ((K ‖x‖ : ℝ) : ℂ)),
      lapD (ofFun _ h) = delta 0 := by
  have h : LocInt (⊤ : Opens (R n)) (fun x : R n => ((K ‖x‖ : ℝ) : ℂ)) := fun C hC _ =>
    (locallyIntegrable_iff.1 (Radial.locallyIntegrable hi) C hC).ofReal
  refine ⟨h, Distr.ext fun φ => ?_⟩
  obtain ⟨hint, e⟩ := lapD_ofFun h φ
  have part (L : ℂ →L[ℝ] ℝ) : L (∫ x, ((K ‖x‖ : ℝ) : ℂ) * lap φ x) = L (φ 0) := by
    rw [← L.integral_comp_comm hint, ← Radial.integral_lap (ψ := fun x => L (φ x))
      (L.contDiff.comp φ.smooth) (φ.compact.comp_left (map_zero L)) hK hi h0]
    congr 1; ext x
    rw [← Complex.real_smul, map_smul, smul_eq_mul, lapR,
      lap_part L isOpen_univ φ.smooth.contDiffOn (mem_univ x)]
  rw [e, delta_apply]
  exact Complex.ext (part Complex.reCLM) (part Complex.imCLM)

/-- `(1/2π) log|x|` is a fundamental solution of `Δ` on `ℝ²`. -/
theorem plane : ∃ h : LocInt (⊤ : Opens (R 2))
    (fun x : R 2 => ((1 / (2 * Real.pi) * Real.log ‖x‖ : ℝ) : ℂ)),
      lapD (ofFun _ h) = delta 0 := by
  have hp := Real.pi_pos
  refine radial (n := 2) (K := fun r => 1 / (2 * Real.pi) * Real.log r) (fun r hr => ?_)
    (fun ρ => ?_) ?_
  · rw [Radial.area_two]
    convert (Real.hasDerivAt_log hr.ne').const_mul (1 / (2 * Real.pi)) using 1
    norm_num; field_simp
  · have : Continuous fun r : ℝ => r ^ (2 - 1) * (1 / (2 * Real.pi) * Real.log r) := by
      have e : (fun r : ℝ => r ^ (2 - 1) * (1 / (2 * Real.pi) * Real.log r)) =
          fun r => 1 / (2 * Real.pi) * (r * Real.log r) := by ext r; norm_num; ring
      rw [e]; exact continuous_const.mul Real.continuous_mul_log
    exact (this.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  · have : Continuous fun r : ℝ => 1 / (2 * Real.pi) * (r * Real.log r) * r :=
      (continuous_const.mul Real.continuous_mul_log).mul continuous_id
    refine ((this.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds).congr fun r => ?_
    ring

/-- `-1/(4π|x|)` is a fundamental solution of `Δ` on `ℝ³`. -/
theorem space : ∃ h : LocInt (⊤ : Opens (R 3))
    (fun x : R 3 => ((-(1 / (4 * Real.pi * ‖x‖)) : ℝ) : ℂ)),
      lapD (ofFun _ h) = delta 0 := by
  have hp := Real.pi_pos
  have e2 (r : ℝ) : r ^ 2 * -(1 / (4 * Real.pi * r)) = -(r / (4 * Real.pi)) := by
    rcases eq_or_ne r 0 with rfl | h
    · simp
    · field_simp
  refine radial (n := 3) (K := fun r => -(1 / (4 * Real.pi * r))) (fun r hr => ?_) (fun ρ => ?_) ?_
  · rw [Radial.area_three]
    have h := ((hasDerivAt_inv hr.ne').const_mul (1 / (4 * Real.pi))).neg
    have e : (fun r : ℝ => -(1 / (4 * Real.pi * r))) = -fun r => 1 / (4 * Real.pi) * r⁻¹ := by
      ext r; simp [mul_comm]
    rw [e]
    convert h using 1
    norm_num; field_simp
  · have : Continuous fun r : ℝ => r ^ (3 - 1) * -(1 / (4 * Real.pi * r)) := by
      simp only [show 3 - 1 = 2 from rfl, e2]
      fun_prop
    exact (this.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  · have : Continuous fun r : ℝ => -(r / (4 * Real.pi)) * r := by fun_prop
    refine ((this.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds).congr fun r => ?_
    rw [← e2]; ring

/-- `ana.distributions.fundamental.proof`. Let `P(∂) = ∑_{|α| ≤ m} a_α ∂^α`; `IsFundamental m a T`
says `P(∂)T = δ`.
(a) If the locally integrable function `k` gives a fundamental solution and `f` is a test function,
then `u(x) = ∫ k(y) f(x - y) dy` is smooth and `P(∂)u = f`.
(b) For `n = 1`, `m ≥ 1`, `a_m ≠ 0` let `v` be the solution of `P(∂)v = 0` with
`v(0) = ⋯ = v^{(m-2)}(0) = 0` and `v^{(m-1)}(0) = 1/a_m`. Then `v(x)` for `x > 0` and `0` for `x ≤ 0`
is a fundamental solution.
(c) `(1/2π) log|x|` on `ℝ²` and `-1/(4π|x|)` on `ℝ³` are fundamental solutions of `Δ`, which is the
operator with the coefficients `lapCoef`. -/
theorem fundamental {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord d E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] :
    (∀ (m : ℕ) (a : (Fin d → ℕ) → ℂ) (k : E → ℂ) (hk : LocInt (⊤ : Opens E) k),
      IsFundamental m a (ofFun k hk) → ∀ f : Test (⊤ : Opens E),
        ContDiff ℝ ∞ (fun x => ∫ y, k y * f (x - y)) ∧
          ∀ x, opF m a (fun x => ∫ y, k y * f (x - y)) x = f x) ∧
    (∀ (m : ℕ) (_ : 1 ≤ m) (a : ℕ → ℂ) (_ : a m ≠ 0) (v : ℝ → ℂ) (hv : ContDiff ℝ m v),
      (∀ x, ∑ k ∈ Finset.range (m + 1), a k * iteratedDeriv k v x = 0) →
      (∀ j, j + 1 < m → iteratedDeriv j v 0 = 0) → iteratedDeriv (m - 1) v 0 = 1 / a m →
      IsFundamental m (fun α : Fin 1 → ℕ => a (α 0))
        (ofFun ((Ioi (0 : ℝ)).indicator v) (cut_locInt hv.continuous))) ∧
    ((∃ h : LocInt (⊤ : Opens (R 2))
        (fun x : R 2 => ((1 / (2 * Real.pi) * Real.log ‖x‖ : ℝ) : ℂ)),
          lapD (ofFun _ h) = delta 0 ∧ IsFundamental 2 lapCoef (ofFun _ h)) ∧
      ∃ h : LocInt (⊤ : Opens (R 3)) (fun x : R 3 => ((-(1 / (4 * Real.pi * ‖x‖)) : ℝ) : ℂ)),
          lapD (ofFun _ h) = delta 0 ∧ IsFundamental 2 lapCoef (ofFun _ h)) := by
  refine ⟨fun m a k hk h f => average m a hk h f,
    fun m hm a ha v hv h0 hz h1 => ordinary hm a ha hv h0 hz h1, ?_, ?_⟩
  · obtain ⟨h, e⟩ := plane; exact ⟨h, e, by rw [IsFundamental, opD_lap, e]⟩
  · obtain ⟨h, e⟩ := space; exact ⟨h, e, by rw [IsFundamental, opD_lap, e]⟩

end Arche.Lessons.Distributions.Fundamental
