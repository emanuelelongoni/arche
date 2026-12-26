import Arche.Lessons.LinearOde.Stability

open Matrix NormedSpace Set MeasureTheory
open scoped Matrix.Norms.Operator
open Arche.Lessons.LinearOde.Stability Arche.Lessons.LinearOde.Exponential
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter1.Ruler

variable {n : ℕ}

def energy (z : Fin n → ℝ) := ∑ i, z i ^ 2

def future (R : RM n) (z : Fin n → ℝ) :=
  ∫ s in Ioi (0 : ℝ), energy (exp (s • R) *ᵥ z)

private lemma flow (R : RM n) (x : ℝ → Fin n → ℝ)
    (dx : ∀ t, HasDerivAt x (R *ᵥ x t) t) (s t : ℝ) :
    exp (s • R) *ᵥ x t = x (s + t) := by
  let L : RM n →L[ℝ] (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (Matrix.mulVecBilin ℝ ℝ)).toContinuousLinearMap
  let z := fun u : ℝ => exp ((s + t - u) • R) *ᵥ x u
  have dz (u : ℝ) : HasDerivAt z 0 u := by
    have d := (differentiate R (s+t-u)).1.scomp u ((hasDerivAt_id' u).const_sub (s+t))
    simp only [Function.comp_def, neg_smul, one_smul] at d
    have e := (L.hasFDerivAt.comp_hasDerivAt u d).clm_apply (dx u)
    change HasDerivAt z ((-(exp ((s+t-u) • R) * R)) *ᵥ x u +
      exp ((s+t-u) • R) *ᵥ (R *ᵥ x u)) u at e
    rwa [neg_mulVec, mulVec_mulVec, neg_add_cancel] at e
  simpa [z] using is_const_of_deriv_eq_zero (fun u => (dz u).differentiableAt)
    (fun u => (dz u).deriv) t (s+t)

def machine : RM 2 := !![-1, 10; 0, -1]

private lemma stable : Negative (complex machine) := by
  rintro μ ⟨v, hv, h⟩
  have a := congrFun h 0
  have b := congrFun h 1
  simp [complex, machine, mulVec, dotProduct, Fin.sum_univ_two] at a b
  have eq : μ = -1 := by
    by_cases h1 : v 1 = 0
    · have h0 : v 0 ≠ 0 := by
        intro z
        apply hv
        ext i
        fin_cases i <;> assumption
      apply mul_right_cancel₀ h0
      simpa [h1] using a.symm
    · apply mul_right_cancel₀ h1
      simpa using b.symm
  simp [eq]

private lemma value (z : Fin 2 → ℝ) :
    future machine z = (z 0 ^ 2 + 10 * z 0 * z 1 + 51 * z 1 ^ 2) / 2 := by
  obtain ⟨_, _, q, _, e⟩ := matrix_P stable
  unfold future energy
  refine (q z).symm.trans ?_
  have entry (i j : Fin 2) := congrArg (fun M : RM 2 => M i j) e
  have a := entry 0 0
  have b := entry 0 1
  have c := entry 1 0
  have d := entry 1 1
  generalize P machine = B at *
  simp [machine, Matrix.mul_apply, Fin.sum_univ_two] at a b c d
  simp only [mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination (norm := ring) -(z 0 ^ 2 / 2 + 5 * z 0 * z 1 + 25 * z 1 ^ 2) * a
    - (z 0 * z 1 / 2 + 5 * z 1 ^ 2 / 2) * b - (z 0 * z 1 / 2 + 5 * z 1 ^ 2 / 2) * c
    - (z 1 ^ 2 / 2) * d

theorem certificate :
    (∀ (n : ℕ) (R : RM n), Negative (complex R) →
      ∀ x : ℝ → Fin n → ℝ, (∀ t, HasDerivAt x (R *ᵥ x t) t) → ∀ t,
        IntegrableOn (fun s : ℝ => energy (exp (s • R) *ᵥ x t)) (Ioi 0) ∧
        future R (x t) = (∫ u in Ioi t, energy (x u)) ∧
        HasDerivAt (fun u => future R (x u)) (-energy (x t)) t) ∧
    (∀ z : Fin 2 → ℝ,
      future machine z = (z 0 ^ 2 + 10 * z 0 * z 1 + 51 * z 1 ^ 2) / 2) := by
  refine ⟨?_, value⟩
  intro n R h x dx t
  have int (u : ℝ) := (quadratic (decays_of_negative h) (x u)).1
  refine ⟨int t, ?_⟩
  let F := fun u => energy (x u)
  have tail (u : ℝ) : future R (x u) = ∫ v in Ioi u, F v := by
    have e := (measurePreserving_add_right volume u).setIntegral_preimage_emb
      (MeasurableEquiv.addRight u).measurableEmbedding F (Ioi u)
    have p : (· + u) ⁻¹' (Ioi u) = Ioi (0 : ℝ) := by ext s; simp
    rw [p] at e
    simpa [future, flow R x dx, F] using e
  refine ⟨tail t, ?_⟩
  have cx : Continuous x := continuous_iff_continuousAt.mpr fun u => (dx u).continuousAt
  have cf : Continuous F := by unfold F energy; fun_prop
  have i0 : IntegrableOn F (Ioi 0) := by
    have i : IntegrableOn (fun s : ℝ => energy (exp (s • R) *ᵥ x 0)) (Ioi 0) := int 0
    simpa [flow R x dx, F] using i
  have eq : (fun u => future R (x u)) = fun u => (∫ v in Ioi 0, F v) - ∫ v in (0:ℝ)..u, F v := by
    funext u
    rw [tail, sub_eq_neg_add, ← intervalIntegral.integral_symm]
    exact (intervalIntegral.integral_interval_add_Ioi' (cf.intervalIntegrable u 0) i0).symm
  rw [eq]
  exact (intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable 0 t)
    cf.aestronglyMeasurable.stronglyMeasurableAtFilter cf.continuousAt).const_sub _

end Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter1.Ruler
