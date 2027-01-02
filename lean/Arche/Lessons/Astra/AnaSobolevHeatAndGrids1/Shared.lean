import Arche.Lessons.SobolevSpaces.Dirichlet
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Planar Dirichlet solutions. The polygon is specified by its sides and the angles at their ends. -/

noncomputable section
namespace Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Shared

open Set Metric Filter Topology
open _root_.MeasureTheory Arche.Lessons.SobolevSpaces.Basic
open Arche.Lessons.SobolevSpaces.Dirichlet
open scoped Classical ContDiff Gradient RealInnerProductSpace ENNReal
set_option maxHeartbeats 650000


abbrev Plane := E 2
abbrev Scalar := Plane → ℝ
abbrev Vector := Plane → Plane
abbrev L (U : Set Plane) := Lp ℝ 2 (volume.restrict U)
abbrev G (U : Set Plane) := Lp Plane 2 (volume.restrict U)

/-- Signed distance from the supporting line with inward unit normal `n`. -/
def height (p n x : Plane) : ℝ := ⟪x - p, n⟫

/-- In coordinates along the bisector, the angle is π/α. -/
def sector (α : ℝ) : Set ℂ := {z | z ≠ 0 ∧ |z.arg| < Real.pi / (2 * α)}

/-- Geometric data of a bounded polygon. The open half-planes describe the interior.
On an open edge just one inequality is active. The remaining boundary points are
the vertices, where a rigid motion identifies the local angle with a sector.
The condition α > 1 is exactly that each interior angle is less than π. -/
structure Polygon (U : Set Plane) where
  bounded : Bornology.IsBounded U
  sides : ℕ
  p : Fin sides → Plane
  n : Fin sides → Plane
  normal : ∀ i, ‖n i‖ = 1
  mem : ∀ x, x ∈ U ↔ ∀ i, 0 < height (p i) (n i) x
  vertices : Finset Plane
  boundary : ∀ v ∈ vertices, v ∈ frontier U
  edge : ∀ x ∈ frontier U, x ∉ vertices →
    ∃ i, height (p i) (n i) x = 0 ∧ ∀ j, j ≠ i → 0 < height (p j) (n j) x
  corner : ∀ v ∈ vertices, ∃ (e : ℂ ≃ₗᵢ[ℝ] Plane) (α R : ℝ), 1 < α ∧ 0 < R ∧
    ∀ z : ℂ, ‖z‖ < R → (v + e z ∈ U ↔ z ∈ sector α)

variable {U : Set Plane}

lemma height_cont (p n : Plane) : Continuous (height p n) :=
  (continuous_id.sub continuous_const).inner continuous_const

lemma Polygon.isOpen (P : Polygon U) : IsOpen U := by
  rw [show U = ⋂ i, {x | 0 < height (P.p i) (P.n i) x} by
    ext x; simp [P.mem]]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (height_cont _ _)

/-- The three entries give all four second weak derivatives, including equality
of the two orders of mixed differentiation. With the given H¹ gradient this
is membership in H²(U), with the asserted *integral* identity. -/
def Regular (U : Set Plane) (F : Scalar) (g : Vector) : Prop :=
  ∃ a b c : Scalar,
    MemLp a 2 (volume.restrict U) ∧ MemLp b 2 (volume.restrict U) ∧
    MemLp c 2 (volume.restrict U) ∧
    WeakDeriv U 0 (fun x => g x 0) a ∧ WeakDeriv U 1 (fun x => g x 0) b ∧
    WeakDeriv U 0 (fun x => g x 1) b ∧ WeakDeriv U 1 (fun x => g x 1) c ∧
    (∫ x in U, a x ^ 2 + 2 * b x ^ 2 + c x ^ 2) = ∫ x in U, F x ^ 2

def SmoothCase (U : Set Plane) : Prop :=
  ∀ (F u : Scalar) (g : Vector), IsTest U F → HasGrad0 U 2 u g → WeakEq U F g → Regular U F g

lemma weak_congr {f f' g g' : Scalar} {i : Fin 2} (h : WeakDeriv U i f g)
    (e : f =ᵐ[volume.restrict U] f') (d : g =ᵐ[volume.restrict U] g') :
    WeakDeriv U i f' g' := by
  intro φ t
  exact (integral_congr_ae (e.mul (EventuallyEq.refl _ (partial' i φ)))).symm.trans
    ((h φ t).trans (congrArg Neg.neg (integral_congr_ae (d.mul (EventuallyEq.refl _ φ)))))

lemma ae_zero_test (o : IsOpen U) {f : Scalar} (hf : LocallyIntegrableOn f U)
    (h : ∀ φ, IsTest U φ → (∫ x in U, f x * φ x) = 0) :
    f =ᵐ[volume.restrict U] 0 := by
  refine (ae_restrict_iff' o.measurableSet).mpr
    (o.ae_eq_zero_of_integral_contDiff_smul_eq_zero hf fun φ s k t => ?_)
  have hφ : IsTest U φ := ⟨s, k, t⟩
  have a := h φ hφ
  rw [hφ.setIntegral] at a
  simpa [mul_comm] using a

end Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Shared
