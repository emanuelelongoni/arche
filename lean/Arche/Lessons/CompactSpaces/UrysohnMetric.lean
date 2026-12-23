import Mathlib

namespace Arche.Lessons.CompactSpaces.UrysohnMetric
open Set Metric
variable {X : Type*} [MetricSpace X]

private lemma distanceFacts {C : Set X} (hc : IsClosed C) (hn : C.Nonempty) :
    Continuous (fun x => infDist x C) ∧ ∀ x, infDist x C = 0 ↔ x ∈ C := by
  have bound (x y : X) : infDist x C - dist x y ≤ infDist y C := by
    apply (le_infDist hn).2
    intro z hz
    linarith [infDist_le_dist_of_mem (x := x) hz, dist_triangle x y z]
  constructor
  · apply LipschitzWith.continuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
    constructor <;> linarith [bound x y, bound y x, dist_comm x y]
  intro x
  refine ⟨fun h => ?_, infDist_zero_of_mem⟩
  rw [← hc.closure_eq, Metric.mem_closure_iff]
  intro r hr
  exact (infDist_lt_iff hn).1 (h ▸ hr : infDist x C < r)

/-- top.compact.urysohn-metric.proof. Distance ratio with exact endpoint fibres. -/
theorem ratio {A B : Set X} (ha : IsClosed A) (hb : IsClosed B)
    (an : A.Nonempty) (bn : B.Nonempty) (hd : Disjoint A B) :
    let f := fun x => infDist x A / (infDist x A + infDist x B)
    Continuous f ∧ ∀ x, 0 < infDist x A + infDist x B ∧ f x ∈ Icc (0 : ℝ) 1 ∧
      (f x = 0 ↔ x ∈ A) ∧ (f x = 1 ↔ x ∈ B) := by
  obtain ⟨ca, za⟩ := distanceFacts ha an
  obtain ⟨cb, zb⟩ := distanceFacts hb bn
  have pos (x : X) : 0 < infDist x A + infDist x B := by
    by_contra! h
    have a : 0 ≤ infDist x A := infDist_nonneg
    have b : 0 ≤ infDist x B := infDist_nonneg
    exact disjoint_left.1 hd ((za x).1 (by linarith)) ((zb x).1 (by linarith))
  refine ⟨ca.div (ca.add cb) (fun x => (pos x).ne'), fun x => ⟨pos x,
    ⟨div_nonneg infDist_nonneg (pos x).le, (div_le_one (pos x)).2
      (le_add_of_nonneg_right infDist_nonneg)⟩, ?_, ?_⟩⟩
  · simp [div_eq_zero_iff, (pos x).ne', za x]
  · rw [div_eq_one_iff_eq (pos x).ne', ← zb x]
    constructor <;> intro h <;> linarith
end Arche.Lessons.CompactSpaces.UrysohnMetric
