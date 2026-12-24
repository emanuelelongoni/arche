import Arche.Lessons.Fibrations.Boundary
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Maps of a cube to `ℝ^(n+1)` without zero give maps to the sphere of dimension `n`, and homotopies
that avoid zero give homotopies in the sphere. -/

namespace Arche.Lessons.Fibrations.Normalise
open Set Topology Shared Boundary
open scoped unitInterval Topology.Homotopy
noncomputable section

/-- The standard sphere of dimension `n`. -/
abbrev Std (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

variable {n : ℕ} {N : Type*} (e : Std n)

lemma norm_std (x : Std n) : ‖(x : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 :=
  mem_sphere_zero_iff_norm.1 x.2

lemma std_ne (x : Std n) : (x : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 :=
  ne_zero_of_mem_unit_sphere x

open Classical in
/-- Divide a vector by its length. The value at `0` is `e` and has no meaning. -/
def nor (z : EuclideanSpace ℝ (Fin (n + 1))) : Std n :=
  if h : z = 0 then e else ⟨‖z‖⁻¹ • z, by simp [norm_smul, h]⟩

lemma nor_val {z : EuclideanSpace ℝ (Fin (n + 1))} (h : z ≠ 0) :
    (nor e z : EuclideanSpace ℝ (Fin (n + 1))) = ‖z‖⁻¹ • z := by simp [nor, h]

@[simp] lemma nor_self (x : Std n) : nor e x = x :=
  Subtype.ext (by rw [nor_val e (std_ne x), norm_std, inv_one, one_smul])

lemma nor_smul {c : ℝ} (hc : 0 < c) (z : EuclideanSpace ℝ (Fin (n + 1))) :
    nor e (c • z) = nor e z := by
  by_cases h : z = 0
  · simp [h]
  · refine Subtype.ext ?_
    rw [nor_val e h, nor_val e (smul_ne_zero hc.ne' h), norm_smul, Real.norm_of_nonneg hc.le,
      smul_smul]
    congr 1
    field_simp

lemma nor_continuous {Y : Type*} [TopologicalSpace Y] {H : Y → EuclideanSpace ℝ (Fin (n + 1))}
    (cH : Continuous H) (h : ∀ y, H y ≠ 0) : Continuous fun y => nor e (H y) := by
  refine continuous_induced_rng.2 (Continuous.congr (f := fun y => ‖H y‖⁻¹ • H y) ?_ fun y => ?_)
  · exact (cH.norm.inv₀ fun y => norm_ne_zero_iff.2 (h y)).smul cH
  · exact (nor_val e (h y)).symm

/-- A homotopy that avoids `0`, and is a positive multiple of `e` on the border at all times, gives
a homotopy of cubes in the sphere. -/
theorem homotopic {a b : Ω^ N (Std n) e} (H : I × (N → I) → EuclideanSpace ℝ (Fin (n + 1)))
    (cH : Continuous H) (h : ∀ z, H z ≠ 0)
    (bd : ∀ t, ∀ x ∈ Cube.boundary N, nor e (H (t, x)) = e)
    (ha : ∀ x, a x = nor e (H (0, x))) (hb : ∀ x, b x = nor e (H (1, x))) :
    GenLoop.Homotopic a b :=
  ⟨⟨⟨⟨fun z => nor e (H z), nor_continuous e cH h⟩, fun x => (ha x).symm, fun x => (hb x).symm⟩,
    fun t x hx => (bd t x hx).trans (GenLoop.boundary a x hx).symm⟩⟩

end
end Arche.Lessons.Fibrations.Normalise
