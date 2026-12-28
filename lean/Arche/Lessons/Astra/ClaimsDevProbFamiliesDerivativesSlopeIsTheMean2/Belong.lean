import Arche.Lessons.Astra.ClaimsDevProbFamiliesDerivativesSlopeIsTheMean2.Corners
import Arche.Lessons.Astra.ClaimsDevProbFamiliesDerivativesSlopeIsTheMean2.Positive


namespace Arche.Lessons.Astra.ClaimsDevProbFamiliesDerivativesSlopeIsTheMean2.Belong

open MeasureTheory Real
noncomputable section

def tilt {X : Type*} [MeasurableSpace X] (μ : Measure X) (u : X → ℝ) :=
  μ.withDensity fun x => ENNReal.ofReal (exp (u x))

def tickets : Prop := ∃ (d : ℕ) (μ : Measure ℕ) (T : ℕ → Fin d → ℝ)
    (η : ℕ → Fin d → ℝ) (A : ℕ → ℝ), ∀ N : ℕ, 1 ≤ N → ∀ x : ℕ,
    tilt μ (fun y => η N ⬝ᵥ T y - A N) {x} =
      if 1 ≤ x ∧ x ≤ N then (N : ENNReal)⁻¹ else 0

theorem noTickets : ¬tickets := by
  rintro ⟨d,μ,T,η,A,h⟩
  have z := h 3 (by decide) 4
  have p := h 4 (by decide) 4
  norm_num at z p
  have a : μ {4} = 0 := by
    refine withDensity_absolutelyContinuous' (measurable_of_countable _).aemeasurable ?_ z
    exact .of_forall fun x => (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
  have b := withDensity_absolutelyContinuous μ
    (fun y => ENNReal.ofReal (exp (η 4 ⬝ᵥ T y - A 4))) a
  change tilt μ _ {4} = 0 at b
  rw [b] at p
  exact (ENNReal.inv_ne_zero.mpr (by norm_num : (4 : ENNReal) ≠ ⊤)) p.symm

def lap (t : ℝ) (x : ℝ) := ENNReal.ofReal (exp (-|x-t|) / 2)

def shifts : Prop := ∃ (d : ℕ) (μ : Measure ℝ) (T : ℝ → Fin d → ℝ)
    (η : ℝ → Fin d → ℝ) (A : ℝ → ℝ), Measurable T ∧ ∀ t,
    volume.withDensity (lap t) = tilt μ (fun x => η t ⬝ᵥ T x - A t)

/-- Reweight the zero shift and use uniqueness of densities relative to Lebesgue measure. -/
lemma ratio (μ : Measure ℝ) (u v : ℝ → ℝ) (hu : Measurable u) (hv : Measurable v)
    (t : ℝ) (h0 : volume.withDensity (lap 0) = tilt μ u)
    (ht : volume.withDensity (lap t) = tilt μ v) :
    ∀ᵐ x : ℝ ∂volume, |x| - |x-t| = v x - u x := by
  let r := fun x => ENNReal.ofReal (exp (v x - u x))
  have hr : Measurable r := by unfold r; fun_prop
  have hl (s : ℝ) : Measurable (lap s) := by unfold lap; fun_prop
  have he : volume.withDensity (lap t) = volume.withDensity (lap 0 * r) := by
    rw [ht,withDensity_mul volume (hl 0) hr,h0,tilt,tilt,
      ← withDensity_mul μ hu.exp.ennreal_ofReal hr]
    congr 1
    ext1 x
    simp only [Pi.mul_apply,r,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,
      add_sub_cancel]
  have hae := (withDensity_eq_iff_of_sigmaFinite (hl t).aemeasurable
    ((hl 0).mul hr).aemeasurable).mp he
  filter_upwards [hae] with x hx
  simp only [lap,Pi.mul_apply,r,sub_zero] at hx
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_eq_ofReal_iff
    (by positivity) (by positivity),div_mul_eq_mul_div,← exp_add] at hx
  have hh := exp_injective (show exp (-|x-t|) = exp (-|x| + (v x - u x)) by linarith)
  linarith

theorem noShifts : ¬shifts := by
  rintro ⟨d,μ,T,η,A,hT,h⟩
  let θ : Fin (d+2) → ℝ := fun i => (i.val : ℝ) + 1
  have hi : Function.Injective θ := by
    intro i j e
    simpa [θ,Fin.ext_iff] using e
  have hn (i) : θ i ≠ 0 := by unfold θ; positivity
  let v : Fin (d+2) → Fin (d+1) → ℝ :=
    fun i => Fin.cons (α := fun _ => ℝ) (A 0 - A (θ i)) (η (θ i) - η 0)
  let w : ℝ → Fin (d+1) → ℝ := fun x => Fin.cons (α := fun _ => ℝ) 1 (T x)
  have he (i) : ∀ᵐ x : ℝ ∂volume, |x| - |x-θ i| = v i ⬝ᵥ w x := by
    have hm (t : ℝ) : Measurable (fun x => η t ⬝ᵥ T x - A t) := by
      unfold dotProduct
      fun_prop
    filter_upwards [ratio μ _ _ (hm 0) (hm (θ i)) (θ i) (h 0) (h (θ i))] with x hx
    rw [hx]
    simp [v,w,dotProduct,Fin.sum_univ_succ,sub_mul,Finset.sum_sub_distrib]
    ring
  have li : LinearIndependent ℝ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha
    have eq : a = 0 := by
      apply Corners.corners θ hi hn
      filter_upwards [ae_all_iff.mpr he] with x hx
      simp_rw [hx,← smul_eq_mul,← smul_dotProduct,← sum_dotProduct,ha,zero_dotProduct]
    simp [eq]
  have := li.fintype_card_le_finrank
  simp at this

theorem certificate : Positive.Heads ∧ ¬tickets ∧ Positive.Normal ∧ ¬shifts :=
  ⟨Positive.heads, noTickets, Positive.normal, noShifts⟩

end

end Arche.Lessons.Astra.ClaimsDevProbFamiliesDerivativesSlopeIsTheMean2.Belong
