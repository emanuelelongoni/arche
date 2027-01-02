import Arche.Lessons.Astra.ClaimsDevAnaComplexGoursatRoundTrip1.Shared
import Arche.Lessons.ComplexAnalysis.Goursat

namespace Arche.Lessons.Astra.ClaimsDevAnaComplexGoursatRoundTrip1.Flow
open Arche.Lessons.Astra.ClaimsDevAnaComplexGoursatRoundTrip1.Shared
open Arche.Lessons.ComplexAnalysis.Primitive Arche.Lessons.ComplexAnalysis.Goursat
open Complex Metric
open scoped ComplexConjugate Real

lemma step (p q x y : ℝ) :
    ((p - I*q)*(x + I*y)).re = p*x + q*y ∧
    ((p - I*q)*(x + I*y)).im = p*y - q*x ∧
    (-I)*(x + I*y) = y + I*((-x : ℝ) : ℂ) ∧
    ‖(-I)*(x + I*y)‖ = ‖(x:ℂ) + I*y‖ := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [Complex.mul_re, Complex.mul_im]
  · simp [Complex.mul_re, Complex.mul_im]; ring
  · apply Complex.ext <;> simp
  · simp

lemma tangential (x y : ℂ) :
    seg (fun z => conj (I*z)) x y = -I * seg conj x y := by
  simp only [seg, map_mul, conj_I, intervalIntegral.integral_const_mul, mul_assoc]

lemma triangles (x y z : ℂ) :
    seg conj x y + seg conj y z + seg conj z x = 2*I*(area x y z : ℂ) ∧
    seg (fun u => conj (I*u)) x y + seg (fun u => conj (I*u)) y z +
      seg (fun u => conj (I*u)) z x = 2*(area x y z : ℂ) := by
  refine ⟨triangle x y z, ?_⟩
  rw [tangential, tangential, tangential, ← mul_add, ← mul_add, triangle]
  linear_combination -2 * (area x y z : ℂ) * Complex.I_sq

lemma closed_paths (v : ℂ → ℂ) (a : ℂ) (r : ℝ)
    (hv : DifferentiableOn ℂ (fun z => conj (v z)) (ball a r)) :
    ∀ x u, Pieces (ball a r) (fun z => conj (v z)) x x u → u = 0 := by
  apply (primitive _ a r hv.continuousOn ?_).2
  intro x hx y hy z hz
  apply goursat _ isOpen_ball x hx _ hv.continuousOn (fun w hw _ => hv w hw) ⟨x,y,z⟩
  apply convexHull_min _ (convex_ball a r)
  exact Set.insert_subset hx (Set.insert_subset hy (Set.singleton_subset_iff.mpr hz))

lemma source (z : ℂ) :
    conj (z / (‖z‖ : ℂ)^2) = 1 / z ∧ conj (1/z) = z / (‖z‖ : ℂ)^2 := by
  have h : conj (z / (‖z‖ : ℂ)^2) = 1 / z := by
    by_cases hz : z = 0
    · simp [hz]
    rw [map_div₀, map_pow, conj_ofReal, ← Complex.mul_conj']
    have hn : conj z ≠ 0 := by simpa
    field_simp
  exact ⟨h, by rw [← h, starRingEnd_self_apply]⟩

lemma source_circle (r : ℝ) (hr : 0 < r) :
    (∮ z in C(0, r), conj (z / (‖z‖ : ℂ)^2)) = 2 * π * I := by
  simp_rw [fun z => (source z).1]
  simpa only [sub_zero, one_div] using circleIntegral.integral_sub_center_inv 0 hr.ne'

theorem flow :
    (∀ p q x y : ℝ, ((p - I*q)*(x + I*y)).re = p*x + q*y ∧
      ((p - I*q)*(x + I*y)).im = p*y - q*x ∧
      (-I)*(x + I*y) = y + I*((-x : ℝ) : ℂ) ∧
      ‖(-I)*(x + I*y)‖ = ‖(x:ℂ) + I*y‖) ∧
    (∀ x y z : ℂ, seg conj x y + seg conj y z + seg conj z x = 2*I*(area x y z : ℂ) ∧
      seg (fun u => conj (I*u)) x y + seg (fun u => conj (I*u)) y z +
        seg (fun u => conj (I*u)) z x = 2*(area x y z : ℂ)) ∧
    (∀ (v : ℂ → ℂ) (a : ℂ) (r : ℝ), DifferentiableOn ℂ (fun z => conj (v z)) (ball a r) →
      ∀ x u, Pieces (ball a r) (fun z => conj (v z)) x x u → u = 0) ∧
    (∀ z : ℂ, conj (z / (‖z‖ : ℂ)^2) = 1 / z ∧ conj (1/z) = z / (‖z‖ : ℂ)^2) ∧
    (∀ r : ℝ, 0 < r → (∮ z in C(0, r), conj (z / (‖z‖ : ℂ)^2)) = 2 * π * I) :=
  ⟨step,triangles,closed_paths,source,source_circle⟩

end Arche.Lessons.Astra.ClaimsDevAnaComplexGoursatRoundTrip1.Flow
