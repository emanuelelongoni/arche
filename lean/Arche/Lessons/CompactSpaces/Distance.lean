import Mathlib

open Set Filter Topology Metric

namespace Arche.Lessons.CompactSpaces.Distance

abbrev Plane := EuclideanSpace ℝ (Fin 2)
def axis : Set Plane := {x | x 1 = 0}
def curve : Set Plane := {x | x 0 * x 1 = 1}

/-- x.top.compact.distance.solution -/
theorem solution {X : Type*} [MetricSpace X] (A B : Set X)
    (hd : Disjoint A B) (_ha : A.Nonempty) (_hb : B.Nonempty)
    (_hA : IsClosed A) (hB : IsClosed B) (hc : IsCompact A) :
    (∃ δ > 0, ∀ a ∈ A, ∀ b ∈ B, δ ≤ dist a b) ∧
    IsClosed axis ∧ IsClosed curve ∧ Disjoint axis curve ∧
    axis.Nonempty ∧ curve.Nonempty ∧
    (∀ δ > 0, ∃ a ∈ axis, ∃ b ∈ curve, dist a b < δ) := by
  have small : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  constructor
  · by_contra! h
    choose a ha b hb hab using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨x, hx, φ, hm, ht⟩ := hc.tendsto_subseq ha
    have bt : Tendsto (b ∘ φ) atTop (𝓝 x) := by
      apply Metric.tendsto_nhds.mpr
      intro ε he
      filter_upwards [Metric.tendsto_nhds.mp ht _ (half_pos he),
        (small.comp hm.tendsto_atTop).eventually (gt_mem_nhds (half_pos he))] with k hk hk'
      simp only [Function.comp_apply] at *
      linarith [hab (φ k), dist_triangle_left (b (φ k)) x (a (φ k)), dist_comm (b (φ k)) (a (φ k))]
    exact Set.disjoint_left.mp hd hx (hB.mem_of_tendsto bt (Eventually.of_forall fun k => hb _))
  have close (δ : ℝ) (he : 0 < δ) : ∃ a ∈ axis, ∃ b ∈ curve, dist a b < δ := by
    obtain ⟨n, hn⟩ := (small.eventually (gt_mem_nhds he)).exists
    let t := (n : ℝ) + 1
    have hp : 0 < t := by unfold t; positivity
    refine ⟨!₂[t, 0], rfl, !₂[t, 1/t], ?_, ?_⟩
    · change t * (1/t) = 1
      field_simp
    · rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      change Real.sqrt (dist t t ^ 2 + dist (0 : ℝ) (1/t) ^ 2) < δ
      rw [dist_self, zero_pow (by decide : 2 ≠ 0), zero_add, Real.sqrt_sq dist_nonneg,
        dist_zero_left, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact hn
  obtain ⟨a, ha, b, hb, _⟩ := close 1 one_pos
  refine ⟨isClosed_eq (by fun_prop) continuous_const, isClosed_eq (by fun_prop) continuous_const,
    Set.disjoint_left.mpr ?_, ⟨a, ha⟩, ⟨b, hb⟩, close⟩
  intro x hx hy
  change x 1 = 0 at hx
  change x 0 * x 1 = 1 at hy
  simp [hx] at hy


end Arche.Lessons.CompactSpaces.Distance
