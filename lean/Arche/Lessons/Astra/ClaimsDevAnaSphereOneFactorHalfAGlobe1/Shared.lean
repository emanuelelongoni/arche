import Mathlib
import Arche.Lessons.Astra.AnaSphereBallAndSquare2.Slices
import Arche.Lessons.Approximation.Legendre

/-! The sphere, normalized cap means, and homogeneous harmonic polynomials. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Shared

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal

set_option maxHeartbeats 600000

open MvPolynomial Arche.Lessons.Astra.AnaSphereBallAndSquare2

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev S := sphere (0 : E) 1
abbrev σ : Measure S := (volume : Measure E).toSphere

def height (a x : S) : ℝ := ⟪a.val, x.val⟫

lemma symm (a x : S) : height a x = height x a := real_inner_comm _ _
lemma height_cont (a : S) : Continuous (height a) := by unfold height; fun_prop
lemma height_mem (a x : S) : height a x ∈ Icc (-1 : ℝ) 1 := (Slices.height a x).property

def cap (a : S) (c : ℝ) := {x : S | c ≤ height a x}
lemma measurable_cap (a : S) (c : ℝ) : MeasurableSet (cap a c) :=
  measurableSet_le measurable_const (height_cont a).measurable

def avg (c : ℝ) (f : S → ℂ) (a : S) := (∫ x in cap a c, f x ∂σ) / (σ.real (cap a c) : ℂ)

open Arche.Lessons.Approximation.Legendre (P)
def G (l : ℕ) (c : ℝ) := ∫ t in c..1, (P l).eval t
def factor (l : ℕ) (c : ℝ) := G l c / (1 - c)
def zonal (l : ℕ) (a x : S) : ℂ := ((P l).eval (height a x) : ℝ)

abbrev Poly := MvPolynomial (Fin 3) ℂ
def ev (x : E) : Poly →+* ℂ := eval (fun i => (x i : ℂ))
def value (p : Poly) (x : S) := ev x.val p

@[simp] lemma ev_X (x : E) (i : Fin 3) : ev x (X i) = (x i : ℂ) := by simp [ev]
@[simp] lemma ev_C (x : E) (z : ℂ) : ev x (C z) = z := by simp [ev]

lemma ev_cont (p : Poly) : Continuous (fun x => ev x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [ev_C]; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, ev_X]; fun_prop

lemma value_cont (p : Poly) : Continuous (value p) := (ev_cont _).comp continuous_subtypeVal

def lap (p : Poly) := ∑ i, pderiv i (pderiv i p)
def Pattern (l : ℕ) (f : S → ℂ) : Prop :=
  ∃ p : Poly, p.IsHomogeneous l ∧ lap p = 0 ∧ f = value p

def L (i j : Fin 3) (p : Poly) := X i * pderiv j p - X j * pderiv i p
def angular (p : Poly) := L 0 1 (L 0 1 p) + L 0 2 (L 0 2 p) + L 1 2 (L 1 2 p)

def Eigen (l : ℕ) (f : S → ℂ) : Prop :=
  ∃ p : Poly, f = value p ∧ ∀ x : S, value (angular p) x = -((l:ℂ) * (l+1)) * f x

lemma Eigen.cont {l : ℕ} {f : S → ℂ} (h : Eigen l f) : Continuous f := by
  obtain ⟨p, rfl, _⟩ := h
  exact value_cont _

end Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Shared
