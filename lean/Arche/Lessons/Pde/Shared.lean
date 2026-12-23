import Mathlib
import Arche.Lessons.Pde.MeanValue

/-! Auxiliary facts on `Harm` used by several files of this folder: it is a
local property, and it survives a shift with a change of scale. -/

open MeasureTheory Metric Set Filter
open scoped Topology
noncomputable section
namespace Arche.Lessons.Pde.Shared
open Arche.Lessons.Pde.MeanValue
variable {n : ℕ} {U V : Set (E n)} {f g : E n → ℝ}

/-- Functions that agree near each point of an open set are harmonic together. -/
lemma harmLocal (h : ∀ x ∈ U, ∃ g : E n → ℝ, f =ᶠ[𝓝 x] g ∧ ContDiffAt ℝ 2 g x ∧
    ∑ i, D (D g i) i x = 0) : Harm U f := by
  intro x hx
  obtain ⟨g,eq,c,z⟩ := h x hx
  refine ⟨c.congr_of_eventuallyEq eq,Eq.trans (Finset.sum_congr rfl fun i _ => ?_) z⟩
  have d : D f i =ᶠ[𝓝 x] D g i :=
    (eq.fderiv (𝕜 := ℝ)).mono fun _ h => congrArg (· (e i)) h
  exact congrArg (· (e i)) (d.fderiv_eq (𝕜 := ℝ))

lemma harmCongr (op : IsOpen U) (hg : Harm U g) (eq : EqOn f g U) : Harm U f :=
  harmLocal fun x hx => ⟨g,eq.eventuallyEq_of_mem (op.mem_nhds hx),hg x hx⟩

lemma dConst (f : E n → ℝ) (c : ℝ) (i : Fin n) :
    D (fun y => c * f y) i = fun y => c * D f i y := by
  funext y
  unfold D
  change fderiv ℝ (c • f) y (e i) = _
  rw [fderiv_const_smul_field]
  rfl

/-- The chain rule for a shift and a change of scale. -/
lemma dAffine (u : E n → ℝ) (a : E n) (t : ℝ) (i : Fin n) :
    D (fun y => u (a+t • y)) i = fun y => t * D u i (a+t • y) := by
  funext y
  unfold D
  have h := fderiv_comp_smul (𝕜 := ℝ) (f := fun z => u (a+z)) (x := y) t
  rw [h,fderiv_comp_add_left]
  rfl

lemma ddAffine (u : E n → ℝ) (a : E n) (t : ℝ) (i : Fin n) (y : E n) :
    D (D (fun y => u (a+t • y)) i) i y = t * (t * D (D u i) i (a+t • y)) := by
  rw [dAffine,dConst (fun y => D u i (a+t • y)),dAffine]

lemma harmAffine (hf : Harm U f) (a : E n) (t : ℝ)
    (sub : ∀ y ∈ V, a+t • y ∈ U) : Harm V (fun y => f (a+t • y)) := by
  intro y hy
  refine ⟨(hf _ (sub y hy)).1.comp y (by fun_prop :
    ContDiffAt ℝ 2 (fun y : E n => a+t • y) y),?_⟩
  simp_rw [ddAffine,← Finset.mul_sum,(hf _ (sub y hy)).2,mul_zero]

end Arche.Lessons.Pde.Shared
