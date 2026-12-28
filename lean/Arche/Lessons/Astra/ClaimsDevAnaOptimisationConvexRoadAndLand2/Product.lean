import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaOptimisationConvexRoadAndLand2.Product
open Set
def f (x : ℝ) := x^2
def g (x : ℝ) := (x-1)^2

lemma square (c : ℝ) : ConvexOn ℝ univ (fun x : ℝ => (x-c)^2) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb ab
  simp only [smul_eq_mul]
  have eq : a*(x-c)^2+b*(y-c)^2-(a*x+b*y-c)^2 = a*b*(x-y)^2 := by
    rw [show b = 1-a by linarith]
    ring
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x-y))]

theorem certificate :
    ConvexOn ℝ univ f ∧ ConvexOn ℝ univ g ∧ (∀ x, 0 ≤ f x ∧ 0 ≤ g x) ∧
    (f*g) 0 = 0 ∧ (f*g) 1 = 0 ∧ (f*g) (1/2) = 1/16 ∧ ¬ ConvexOn ℝ univ (f*g) := by
  refine ⟨by unfold f; simpa using square 0,square 1,fun x => ⟨sq_nonneg _,sq_nonneg _⟩,
    by norm_num [f,g],by norm_num [f,g],by norm_num [f,g],?_⟩
  intro h
  have q := h.2 (mem_univ 0) (mem_univ 1) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  norm_num [smul_eq_mul,f,g] at q
end Arche.Lessons.Astra.ClaimsDevAnaOptimisationConvexRoadAndLand2.Product
