import Arche.Lessons.FourierSeries.Divergence
import Arche.Lessons.FourierPointwise.FejerLebesgue
open MeasureTheory Filter Topology
open Arche.Lessons.FourierPointwise Shared
open Arche.Lessons.FourierSeries
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierCarlesonRunningIntervals2.Choice

lemma counter : ¬ ∀ f : ℝ → ℂ, Per f → Continuous f →
    ∀ x, Tendsto (fun N => S f N x) atTop (𝓝 (f x)) := by
  intro h
  obtain ⟨g, _, hg⟩ := Divergence.divergence
  let f : ℝ → ℂ := fun x => (g (x : Divergence.A) : ℂ)
  have hc : Continuous f := by unfold f; fun_prop
  have hp : Per f := by
    refine ⟨?_, hc.intervalIntegrable _ _⟩
    intro x
    simp [f, Divergence.A]
  have c (k : ℤ) : coeff f k =
      AddCircle.fourierCoeff (fun x : Divergence.A => (g x : ℂ)) k := by
    rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0]
    simp only [zero_add, coeff, div_one, one_smul, smul_eq_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [AddCircle.fourier_coe_apply, mul_comm]
    simp [wave, f]
  have eq : (fun N => S f N 0) = Divergence.S g := by
    funext N
    simp only [S, wave_at, mul_one, pair, c, Divergence.S]
    congr 1
    exact Finset.sum_congr rfl fun i _ => add_comm _ _
  apply hg (f 0)
  rw [← eq]
  exact h f hp hc 0

lemma averages (f : ℝ → ℂ) (hf : Per f) :
    ∀ᵐ x, Tendsto (fun N => sigma f N x) atTop (𝓝 (f x)) :=
  (FejerLebesgue.fejerLebesgue hf).2.2.1

theorem certificate
    (carleson : ∀ f : ℝ → ℂ, Per f → Continuous f →
      ∀ᵐ x, Tendsto (fun N => S f N x) atTop (𝓝 (f x)))
    (kolmogorov : ∃ f : ℝ → ℂ, Per f ∧
      ∀ᵐ x, ∀ z : ℂ, ¬ Tendsto (fun N => S f N x) atTop (𝓝 z)) :
    (¬ ∀ f : ℝ → ℂ, Per f → Continuous f →
      ∀ x, Tendsto (fun N => S f N x) atTop (𝓝 (f x))) ∧
    (∀ f : ℝ → ℂ, Per f → Continuous f →
      ∀ᵐ x, Tendsto (fun N => S f N x) atTop (𝓝 (f x))) ∧
    (∀ f : ℝ → ℂ, Per f →
      ∀ᵐ x, Tendsto (fun N => sigma f N x) atTop (𝓝 (f x))) ∧
    (¬ ∀ f : ℝ → ℂ, Per f →
      ∀ᵐ x, Tendsto (fun N => S f N x) atTop (𝓝 (f x))) := by
  refine ⟨counter, carleson, averages, ?_⟩
  intro h
  obtain ⟨f,hf,bad⟩ := kolmogorov
  obtain ⟨x,hx,hy⟩ := (bad.and (h f hf)).exists
  exact hx _ hy

end Arche.Lessons.Astra.ClaimsDevAnaFourierCarlesonRunningIntervals2.Choice
