import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.FastestKilometre.Claim5

/-!
Certificate for the claim `m5` of `dev.ana.cont.extreme.fastest-kilometre`: the note on something that
holds near each point, and the note on coverings of `(0, 1]`.
-/

open Set

/-- The claim `m5`. A function on `[a, b]`, continuous or not, that is bounded near each point of
`[a, b]` is bounded on `[a, b]`. The open intervals from `1 / n` to `2` with `n ≥ 1` cover `(0, 1]`, and
no finite number of them does. -/
theorem certificate :
    (∀ (a b : ℝ) (f : ℝ → ℝ),
      (∀ x ∈ Icc a b, ∃ δ > 0, ∃ M, ∀ y ∈ Icc a b, |y - x| < δ → |f y| ≤ M) →
      ∃ M, ∀ y ∈ Icc a b, |f y| ≤ M) ∧
    (Ioc (0 : ℝ) 1 ⊆ ⋃ n : ℕ, ⋃ _ : 1 ≤ n, Ioo (1 / (n : ℝ)) 2) ∧
    ∀ s : Finset ℕ, (∀ n ∈ s, 1 ≤ n) → ¬ Ioc (0 : ℝ) 1 ⊆ ⋃ n ∈ s, Ioo (1 / (n : ℝ)) 2 := by
  refine ⟨fun a b f h => ?_, fun x hx => ?_, fun s hs h => ?_⟩
  · choose! δ hδ M hM using h
    obtain ⟨t, ht, cover⟩ := isCompact_Icc.elim_nhds_subcover (fun x => Metric.ball x (δ x))
      (fun x hx => Metric.ball_mem_nhds x (hδ x hx))
    -- finitely many bounds have a largest one
    obtain ⟨B, hB⟩ := (t.image M).bddAbove
    refine ⟨B, fun y hy => ?_⟩
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (cover hy)
    rw [Metric.mem_ball, Real.dist_eq] at hxy
    exact (hM x (ht x hx) y hy hxy).trans (hB (Finset.mem_coe.2 (Finset.mem_image_of_mem M hx)))
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx.1
    refine mem_iUnion₂.2 ⟨n + 1, by omega, ?_, by linarith [hx.2]⟩
    push_cast
    exact hn
  · -- a point to the left of all these intervals
    obtain ⟨N, hN⟩ := s.bddAbove
    have p : (0 : ℝ) < N + 1 := by positivity
    have hp : 1 / ((N : ℝ) + 1) ∈ Ioc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one p).2 (by linarith [N.cast_nonneg (α := ℝ)])⟩
    obtain ⟨n, hn, lt, -⟩ := mem_iUnion₂.1 (h hp)
    have n0 : (0 : ℝ) < n := by exact_mod_cast hs n hn
    have le : (n : ℝ) ≤ N := by exact_mod_cast hN (Finset.mem_coe.2 hn)
    have := (one_div_lt_one_div n0 p).1 lt
    linarith

end Arche.Developments.FastestKilometre.Claim5
