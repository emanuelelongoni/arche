import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Shared
import Mathlib.Geometry.Manifold.Algebra.SMul

namespace Arche.Lessons.Astra.TopSurgeryFourDimensions1.Regular
noncomputable section

open Set Metric Filter Function Module Manifold
open scoped Manifold ContDiff Topology
open Arche.Lessons.Astra.TopSurgeryFourDimensions1 Arche.Lessons.Astra.TopSurgeryFourDimensions1.Shared


variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]


attribute [local instance] finrank_real_complex_fact'

lemma eval_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (p : Param V) :
    ContMDiff (𝓡 1) 𝓘(ℝ,V) ∞ (Shared.eval p) := by
  have cz : ContMDiff (𝓡 1) 𝓘(ℝ,ℂ) ∞ (fun z : Circle => (z:ℂ)) := contMDiff_coe_sphere
  exact (contMDiff_const.add ((Complex.reCLM.contDiff.contMDiff.comp cz).smul contMDiff_const)).add
    ((Complex.imCLM.contDiff.contMDiff.comp cz).smul contMDiff_const)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ Y] in
lemma regular {c : Circle → Y} {z : Circle} (h : mfderiv (𝓡 1) I c z ≠ 0) :
    Injective (mfderiv (𝓡 1) I c z) := by
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] E := mfderiv (𝓡 1) I c z
  change Injective L
  intro u v e
  by_contra ne
  have gen : ∀ w : EuclideanSpace ℝ (Fin 1), ∃ a : ℝ, a • (u-v) = w :=
    (finrank_eq_one_iff_of_ne_zero' (K := ℝ) (u-v) (sub_ne_zero.mpr ne)).mp (by simp)
  apply h
  change L = 0
  ext w
  obtain ⟨a,rfl⟩ := gen w
  simp [map_sub,e]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ Y] in
lemma angle_test {c : Circle → Y} (hc : ContMDiff (𝓡 1) I ∞ c) (a : ℝ)
    (hz : mfderiv (𝓡 1) I c (Circle.exp a) = 0)
    (φ : Y → E) (hφ : ContMDiffAt I 𝓘(ℝ,E) ∞ φ (c (Circle.exp a))) :
    deriv (fun s => φ (c (Circle.exp s))) a = 0 := by
  have l := (contMDiff_circleExp (m := ∞) a).mdifferentiableAt (by simp)
  have m := (hc (Circle.exp a)).mdifferentiableAt (by simp)
  have r := hφ.mdifferentiableAt (by simp)
  have g := r.hasMFDerivAt.comp a (m.hasMFDerivAt.comp a l.hasMFDerivAt)
  rw [hz,ContinuousLinearMap.zero_comp,ContinuousLinearMap.comp_zero] at g
  have t : HasFDerivAt (fun s => φ (c (Circle.exp s))) (0 : ℝ →L[ℝ] E) a := g.hasFDerivAt
  exact t.hasDerivAt.deriv

variable {k : ℕ} {Φ : Vec k × Y → Y} {F : Circle × ℝ → Y}

def perturb (Φ : Vec k × Y → Y) (F : Circle × ℝ → Y) (p : Param (Vec k))
    (z : Circle × ℝ) : Y := Φ (gate z.2 • Shared.eval p z.1,F z)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ Y] in
lemma smooth (h : ContMDiff (𝓘(ℝ,Vec k).prod I) I ∞ Φ)
    (c : ContMDiff ((𝓡 1).prod 𝓘(ℝ,ℝ)) I ∞ F) (p : Param (Vec k)) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ,ℝ)) I ∞ (perturb Φ F p) :=
  h.comp (((gate_smooth.contMDiff.comp contMDiff_snd).smul
    ((eval_smooth p).comp contMDiff_fst)).prodMk c)

end
end Arche.Lessons.Astra.TopSurgeryFourDimensions1.Regular
