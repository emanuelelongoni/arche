import Arche.Lessons.Astra.AnaWavesCurves1.Kernel
import Arche.Lessons.Astra.AnaWavesCurves1.Absolute

namespace Arche.Lessons.Astra.AnaWavesCurves1.String
noncomputable section
open _root_.MeasureTheory Set Filter Topology
open scoped Real ENNReal
open Arche.Lessons.Astra.AnaWavesCurves1.Shared
open Arche.Lessons.FourierPointwise.Shared

variable {f : ℝ → ℂ}

/-- The extension is determined even outside the interval on which the
shape is prescribed. -/
lemma unique {U : ℝ → ℂ} (p : Function.Periodic U 2) (o : ∀ x, U (-x) = -U x)
    (e : EqOn U f (Icc 0 1)) (l : f 0 = 0) (r : f 1 = 0) : U = F f := by
  have b : EqOn U (F f) (Icc (-1) 1) := by
    intro x hx
    rcases le_total 0 x with a|a
    · exact (e ⟨a,hx.2⟩).trans (pinned l r ⟨a,hx.2⟩).symm
    have m : -x ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith [hx.1]⟩
    exact neg_injective (by rw [← o,← odd,e m,pinned l r m])
  funext x
  have u := AddCircle.liftIco_coe_apply_of_periodic p (-1) x
  have v := AddCircle.liftIco_coe_apply_of_periodic (period f) (-1) x
  rw [← u,← v]
  let z := AddCircle.equivIco 2 (-1) (x : AddCircle (2:ℝ))
  exact b (show z.val ∈ Icc (-1:ℝ) 1 from ⟨z.property.1,by linarith [z.property.2]⟩)

/-- The three parts for complex-valued shapes. The n-th term indexed
from zero uses sine number n+1, and the mean starts with s₀ = 0. -/
theorem certificate :
    (∀ f : ℝ → ℂ, MemLp f 2 (volume.restrict (Icc 0 1)) →
      HasSum (fun n : ℕ => ‖c f (n+1)‖^2) (2 * ∫ x in (0:ℝ)..1, ‖f x‖^2)) ∧
    (∀ f : ℝ → ℂ, ContinuousOn f (Icc 0 1) → Summable (fun n : ℕ => ‖c f (n+1)‖) →
      TendstoUniformlyOn (s f) f atTop (Icc 0 1) ∧ f 0 = 0 ∧ f 1 = 0) ∧
    (∀ f : ℝ → ℂ, ContinuousOn f (Icc 0 1) → f 0 = 0 → f 1 = 0 →
      TendstoUniformlyOn (means f) f atTop (Icc 0 1) ∧
      Continuous (F f) ∧ Function.Periodic (F f) 2 ∧ (∀ x, F f (-x) = -F f x) ∧
      EqOn (F f) f (Icc 0 1) ∧
      ∀ U : ℝ → ℂ, Function.Periodic U 2 → (∀ x, U (-x) = -U x) → EqOn U f (Icc 0 1) →
        U = F f ∧ ∀ N : ℕ, 0 < N → weight N 0 = (N:ℝ)/2 ∧
          ∀ x : ℝ, means f N x = ∫ t in (-1:ℝ)..1, U (x-t) * ↑(weight N t)) := by
  refine ⟨fun _ h => Parseval.squares h,fun _ => Absolute.recover,?_⟩
  intro f h l r
  obtain ⟨u,v⟩ := Kernel.averages h l r
  refine ⟨u,Reflection.continuous h l r,period f,odd f,pinned l r,?_⟩
  intro U p o e
  have E := unique p o e l r
  refine ⟨E, fun N hN => ⟨by simp [weight],?_⟩⟩
  rw [E]
  exact v N hN

/-- One sine has coefficient one, and its first mean contains only
the empty partial sum. -/
theorem test (x : ℝ) :
    c (sine 1) 1 = 1 ∧ s (sine 1) 1 x = sine 1 x ∧ means (sine 1) 1 x = 0 := by
  have h : c (sine 1) 1 = 1 := by
    rw [c,Absolute.integral 0 0]
    norm_num
  simp [h,s,means]
end
end Arche.Lessons.Astra.AnaWavesCurves1.String

