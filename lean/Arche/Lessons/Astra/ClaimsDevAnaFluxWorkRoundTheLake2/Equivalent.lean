import Arche.Lessons.Astra.AnaFlux1.Work

namespace Arche.Lessons.Astra.ClaimsDevAnaFluxWorkRoundTheLake2.Equivalent

open Arche.Lessons.Astra.AnaFlux1.Work
open Set Complex
open scoped RealInnerProductSpace
noncomputable section

/-- Identify the plane with ℂ. At abscissa x the field makes angle x. -/
def wind (z : ℂ) := Complex.exp (z.re * I)

lemma joined (F : ℂ → ℂ) (x y : ℂ) : ∃ w, Walk univ F x y w := by
  have h := segment (U := univ) (F := F) (x := x) 0 1 (y - x) (fun _ _ => mem_univ _)
  exact ⟨_, by simpa using h⟩

private lemma horizontal (y : ℝ) :
    Walk univ wind (y * I) (↑(Real.pi/2) + y * I)
      (∫ t in (0:ℝ)..Real.pi/2, Real.cos t) := by
  have h := segment (U := univ) (F := wind) (x := y * I) 0 (Real.pi/2) 1
    (fun _ _ => mem_univ _)
  simpa [wind, Complex.inner, Complex.real_smul, add_comm, Complex.exp_re] using h

private lemma vertical (x : ℝ) :
    Walk univ wind (x : ℂ) (x + I) (Real.sin x) := by
  have h := segment (U := univ) (F := wind) (x := x) 0 1 I (fun _ _ => mem_univ _)
  simpa [wind, Complex.inner, Complex.real_smul, Complex.exp_im] using h

lemma rectangle : Walk univ wind 0 0 1 := by
  have a := horizontal 0
  have b := vertical (Real.pi/2)
  have c := horizontal 1
  have d := vertical 0
  simp only [ofReal_zero, zero_mul, zero_add, add_zero, Real.sin_pi_div_two,
    Real.sin_zero, ofReal_one, one_mul] at a b c d
  convert ((a.join b).join c.reverse).join d.reverse using 1
  ring

theorem certificate :
    (∀ (U : Set ℂ) (F : ℂ → ℂ), IsOpen U → U.Nonempty →
      (∀ x ∈ U, ∀ y ∈ U, ∃ w, Walk U F x y w) → ContinuousOn F U →
      ((∃ f, Potential U F f) ↔ Vanishes U F) ∧
      ((∃ f, Potential U F f) ↔ Independent U F)) ∧
    (∃ F : ℂ → ℂ, Continuous F ∧ (∀ x y, ∃ w, Walk univ F x y w) ∧
      (∀ x, ‖F x‖ = 1) ∧ (∃ x, Walk univ F x x 0) ∧ ¬ ∃ f, Potential univ F f) := by
  constructor
  · intro U F hu ne hj hc
    have eq : (∃ f, Potential U F f) ↔ Independent U F := by
      constructor
      · rintro ⟨f, hf⟩ x y v w p q
        exact (p.change hc hf).trans (q.change hc hf).symm
      · intro hi
        obtain ⟨f, hf⟩ := heights ne hj hi
        exact ⟨f, gradient hu hc hf⟩
    exact ⟨eq.trans closed_iff.symm, eq⟩
  · have hc : Continuous wind := by unfold wind; fun_prop
    refine ⟨wind, hc, joined _, fun x => norm_exp_ofReal_mul_I x.re,
      ⟨0, by simpa using rectangle.join rectangle.reverse⟩, ?_⟩
    rintro ⟨f, hf⟩
    have he := rectangle.change hc.continuousOn hf
    simp at he

end
end Arche.Lessons.Astra.ClaimsDevAnaFluxWorkRoundTheLake2.Equivalent
