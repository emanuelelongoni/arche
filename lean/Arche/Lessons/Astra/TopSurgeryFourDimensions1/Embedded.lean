import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Generic
import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Regular
import Mathlib.MeasureTheory.Measure.Haar.Basic

namespace Arche.Lessons.Astra.TopSurgeryFourDimensions1.Embedded
noncomputable section

open Set Metric Filter Function Module Manifold MeasureTheory
open scoped Manifold ContDiff Topology
open Arche.Lessons.Astra.TopSurgeryFourDimensions1 Arche.Lessons.Astra.TopSurgeryFourDimensions1.Shared
open Jets Regular


variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]

variable {k : ℕ} {Φ : Vec k × Y → Y} {F : Circle × ℝ → Y}

def lift (Φ : Vec k × Y → Y) (F : Circle × ℝ → Y) (z : Z (Vec k)) :=
  Φ (z.1,F (Circle.exp z.2.1,z.2.2))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ Y] in
lemma lift_smooth (h : ContMDiff (𝓘(ℝ,Vec k).prod I) I ∞ Φ)
    (c : ContMDiff ((𝓡 1).prod 𝓘(ℝ,ℝ)) I ∞ F) :
    ContMDiff 𝓘(ℝ,Z (Vec k)) I ∞ (lift Φ F) := by
  have x : ContDiff ℝ ∞ (fun w : Z (Vec k) => w.1) := by fun_prop
  have a : ContDiff ℝ ∞ (fun w : Z (Vec k) => w.2.1) := by fun_prop
  have t : ContDiff ℝ ∞ (fun w : Z (Vec k) => w.2.2) := by fun_prop
  exact h.comp (x.contMDiff.prodMk (c.comp
    ((contMDiff_circleExp.comp a.contMDiff).prodMk t.contMDiff)))

omit [TopologicalSpace Y] in
lemma via_angles (p : Param (Vec k)) (t : ℝ) :
    (fun s => perturb Φ F p (Circle.exp s,t)) = fun s => lift Φ F (arg p s t) := by
  funext s
  change Φ (gate t • Shared.eval p (Circle.exp s),_) = _
  rw [eval_angle]
  rfl

/-- Step 3. One smooth family embedded at every time. -/
theorem remove (h : ContMDiff (𝓘(ℝ,Vec k).prod I) I ∞ Φ) (hz : ∀ y, Φ (0,y) = y)
    {ρ : ℝ} (hρ : 0 < ρ)
    (sur : ∀ v, ‖v‖ < ρ → ∀ y, Surjective (mfderiv 𝓘(ℝ, Vec k) I (fun x => Φ (x,y)) v))
    (hd : 4 ≤ finrank ℝ E) (c : ContMDiff ((𝓡 1).prod 𝓘(ℝ,ℝ)) I ∞ F)
    (ends : ∀ t : ℝ, gate t = 0 →
      Injective (fun z => F (z,t)) ∧ ∀ z, mfderiv (𝓡 1) I (fun s => F (s,t)) z ≠ 0) :
    ∃ B : Circle × ℝ → Y, ContMDiff ((𝓡 1).prod 𝓘(ℝ,ℝ)) I ∞ B ∧
      (∀ t, gate t = 0 → ∀ z, B (z,t) = F (z,t)) ∧
      (∀ t, Injective (fun z => B (z,t)) ∧ ∀ z, mfderiv (𝓡 1) I (fun s => B (s,t)) z ≠ 0) := by
  have ample : Generic.Ample I (lift Φ F) ρ := fun v hv a t => sur v hv (F (Circle.exp a,t))
  obtain ⟨p,_,good⟩ := Generic.good (lift_smooth h c) ample
    (Measure.addHaar : Measure (Param (Vec k))) hd hρ
  have cc := smooth h c p
  have e (t : ℝ) (gt : gate t = 0) (z : Circle) : perturb Φ F p (z,t) = F (z,t) := by
    simp [perturb,gt,hz]
  refine ⟨perturb Φ F p,cc,e,fun t => ?_⟩
  by_cases gt : gate t = 0
  · rw [show (fun z => perturb Φ F p (z,t)) = fun z => F (z,t) from funext (e t gt)]
    exact ends t gt
  obtain ⟨i,reg⟩ := good t gt
  have eq (s : ℝ) := congrFun (via_angles (Φ := Φ) (F := F) p t) s
  constructor
  · intro z w e'
    obtain ⟨a,rfl⟩ := Circle.exp_surjective z
    obtain ⟨b,rfl⟩ := Circle.exp_surjective w
    exact i a b ((eq a).symm.trans (e'.trans (eq b)))
  · intro z zero
    obtain ⟨a,rfl⟩ := Circle.exp_surjective z
    have cs : ContMDiff (𝓡 1) I ∞ (fun s => perturb Φ F p (s,t)) :=
      cc.comp (contMDiff_id.prodMk contMDiff_const)
    apply reg a
    intro φ hφ
    have ca := angle_test cs a zero φ (by rw [eq]; exact hφ)
    simp_rw [eq] at ca
    exact ca

end
end Arche.Lessons.Astra.TopSurgeryFourDimensions1.Embedded
