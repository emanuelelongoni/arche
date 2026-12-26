import Mathlib

open MeasureTheory ProbabilityTheory

namespace Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles2.Noise

noncomputable section

def repeated (y : Fin 3 → ℝ) :=
  (∑ i, (y i - (∑ j, y j) / 3) ^ 2) / 2

def angles (y : Fin 4 → ℝ) :=
  ((∑ i, y i) - 360) ^ 2 / 4

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {σ : ℝ} {e : Fin n → Ω → ℝ}

structure Errors (P : Measure Ω) (σ : ℝ) (e : Fin n → Ω → ℝ) : Prop where
  l2 : ∀ i, MemLp (e i) 2 P
  mean : ∀ i, (∫ ω, e i ω ∂P) = 0
  var : ∀ i, Var[e i; P] = σ^2
  uncorr : ∀ i j, i ≠ j → cov[e i, e j; P] = 0

lemma sum_sq (h : Errors P σ e) :
    (∫ ω, (∑ i, e i ω)^2 ∂P) = n * σ^2 := by
  have he := memLp_finsetSum Finset.univ (fun i _ => h.l2 i)
  have hz : (∫ ω, ∑ i, e i ω ∂P) = 0 := by
    rw [integral_finsetSum _ (fun i _ => (h.l2 i).integrable (by simp))]
    simp [h.mean]
  have hv := variance_fun_sum h.l2
  rw [variance_eq_integral he.aemeasurable, hz] at hv
  have covsum (i : Fin n) : ∑ j, cov[e i, e j; P] = σ^2 := by
    rw [Finset.sum_eq_single i, covariance_self (h.l2 i).aemeasurable, h.var]
    · exact fun j _ hj => h.uncorr i j hj.symm
    · simp
  simpa [covsum] using hv

lemma repeated_mean {e : Fin 3 → Ω → ℝ} (h : Errors P σ e) (m : ℝ) :
    (∫ ω, repeated (fun i => m + e i ω) ∂P) = σ^2 := by
  have key (ω : Ω) : repeated (fun i => m + e i ω) =
      ((∑ i, (e i ω)^2) - (∑ i, e i ω)^2 / 3) / 2 := by
    simp [repeated, Fin.sum_univ_succ]
    ring
  have sq (i) : (∫ ω, (e i ω)^2 ∂P) = σ^2 := by
    simpa [variance_eq_integral (h.l2 i).aemeasurable,h.mean] using h.var i
  have hi (i) (_ : i ∈ Finset.univ) := (h.l2 i).integrable_sq
  have hs := (memLp_finsetSum Finset.univ (fun i _ => h.l2 i)).integrable_sq
  simp_rw [key]
  rw [integral_div,integral_sub (integrable_finsetSum _ hi) (hs.div_const _),integral_div,
    integral_finsetSum _ hi, sum_sq h]
  simp [sq]
  ring

lemma angles_mean {e : Fin 4 → Ω → ℝ} (h : Errors P σ e) (m : Fin 4 → ℝ)
    (hm : ∑ i, m i = 360) :
    (∫ ω, angles (fun i => m i + e i ω) ∂P) = σ^2 := by
  simp only [angles,Finset.sum_add_distrib,hm,add_sub_cancel_left]
  rw [integral_div,sum_sq h]
  norm_num

lemma fit_repeated (y : Fin 3 → ℝ) :
    IsLeast (Set.range fun c : ℝ => ∑ i, (y i - c)^2) (2 * repeated y) := by
  constructor
  · exact ⟨(∑ j, y j) / 3, by unfold repeated; ring⟩
  · rintro _ ⟨c,rfl⟩
    simp [repeated, Fin.sum_univ_succ]
    nlinarith [sq_nonneg (y 0 + y 1 + y 2 - 3*c)]

lemma fit_angles (y : Fin 4 → ℝ) :
    IsLeast ((fun z : Fin 4 → ℝ => ∑ i, (y i - z i)^2) '' {z | ∑ i, z i = 360})
      (angles y) := by
  constructor
  · refine ⟨fun i => y i - ((∑ j, y j) - 360) / 4, ?_, ?_⟩
    · simp [Finset.sum_sub_distrib]
      ring
    · simp [angles]
      ring
  · rintro _ ⟨z,hz,rfl⟩
    change ∑ i, z i = 360 at hz
    have H := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => y i - z i)
    simp only [Finset.sum_sub_distrib,hz,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] at H
    unfold angles
    linarith

theorem estimate_the_noise :
    repeated ![2,4,9] = 13 ∧ angles ![88,93,91,92] = 4 ∧
    (∀ (P : Measure Ω) [IsProbabilityMeasure P] (σ : ℝ) (e : Fin 3 → Ω → ℝ),
      Errors P σ e → ∀ m : ℝ, (∫ ω, repeated (fun i => m + e i ω) ∂P) = σ^2) ∧
    (∀ (P : Measure Ω) [IsProbabilityMeasure P] (σ : ℝ) (e : Fin 4 → Ω → ℝ),
      Errors P σ e → ∀ m : Fin 4 → ℝ, (∑ i, m i) = 360 →
      (∫ ω, angles (fun i => m i + e i ω) ∂P) = σ^2) := by
  refine ⟨?_,?_,fun _ _ _ _ h => repeated_mean h,fun _ _ _ _ h => angles_mean h⟩
  · norm_num [repeated,Fin.sum_univ_succ]
  · norm_num [angles,Fin.sum_univ_succ]

end
end Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles2.Noise
