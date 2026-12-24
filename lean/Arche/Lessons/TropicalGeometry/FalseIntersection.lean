import Arche.Lessons.TropicalGeometry.Lines

open Topology Filter Set
namespace Arche.Lessons.TropicalGeometry.FalseIntersection
open Lines

/-- The line with the vertex `(1, ε)`. -/
def moved (ε : ℝ) : Set (ℝ × ℝ) := L (-1) (-ε) 0

lemma vertex_zero : vertex 0 0 0 = (0, 0) := by simp [vertex]
lemma vertex_moved (ε : ℝ) : vertex (-1) (-ε) 0 = (1, ε) := by simp [vertex]

/-- All points `(t, 0)` with `t ≥ 1` lie on both lines. -/
lemma common {t : ℝ} (h : 1 ≤ t) : (t, 0) ∈ L 0 0 0 ∩ moved 0 := by
  rw [moved, rays, rays, vertex_zero, vertex_moved]
  exact ⟨Or.inl (Or.inl ⟨t, by linarith, by simp⟩),
    Or.inl (Or.inl ⟨t - 1, by linarith, by simp⟩)⟩

lemma origin_not_mem : ((0, 0) : ℝ × ℝ) ∉ moved 0 := by
  rw [moved, mem_L]; norm_num [Twice]

lemma origin_mem : ((0, 0) : ℝ × ℝ) ∈ L 0 0 0 := by rw [mem_L]; norm_num [Twice]

lemma not_special {ε : ℝ} (h : ε ≠ 0) (k : ε < 1) :
    ¬ Special (vertex 0 0 0) (vertex (-1) (-ε) 0) := by
  rw [vertex_zero, vertex_moved, special_iff]
  simp only [sub_zero]
  rintro (e | e | e)
  · exact h e
  · exact one_ne_zero e
  · exact k.ne e.symm

/-- For `0 < ε < 1` the common point is `(1 - ε, 0)`. -/
lemma pos_point {ε : ℝ} (h : 0 < ε) (k : ε < 1) : L 0 0 0 ∩ moved ε = {(1 - ε, 0)} := by
  obtain ⟨p, -, u⟩ := one_point (not_special h.ne' k)
  have m : ((1 - ε, 0) : ℝ × ℝ) ∈ L 0 0 0 ∩ moved ε := by
    refine ⟨mem_L.2 (Or.inl ⟨by simp, by simp only; linarith⟩),
      mem_L.2 (Or.inr (Or.inr ⟨by simp only; ring, by simp only; linarith⟩))⟩
  exact Set.eq_singleton_iff_unique_mem.2 ⟨m, fun q hq => (u q hq).trans (u _ m).symm⟩

/-- For `ε < 0` the common point is `(1, 0)`. -/
lemma neg_point {ε : ℝ} (h : ε < 0) : L 0 0 0 ∩ moved ε = {(1, 0)} := by
  obtain ⟨p, -, u⟩ := one_point (not_special h.ne (by linarith))
  have m : ((1, 0) : ℝ × ℝ) ∈ L 0 0 0 ∩ moved ε := by
    refine ⟨mem_L.2 (Or.inl ⟨by simp, by simp⟩),
      mem_L.2 (Or.inr (Or.inl ⟨by simp, by simp only; linarith⟩))⟩
  exact Set.eq_singleton_iff_unique_mem.2 ⟨m, fun q hq => (u q hq).trans (u _ m).symm⟩

/-- geo.tropical.false-intersection.witness -/
theorem falseIntersection :
    ¬ (∀ M M' : Set (ℝ × ℝ), IsLine M → IsLine M' → M ≠ M' → ∃! p, p ∈ M ∩ M') ∧
    (vertex 0 0 0 = (0, 0) ∧ vertex (-1) (-0) 0 = (1, 0) ∧ L 0 0 0 ≠ moved 0 ∧
      (0, 0) ∉ moved 0 ∧ ∀ t : ℝ, 1 ≤ t → (t, 0) ∈ L 0 0 0 ∩ moved 0) ∧
    (∀ a b c a' b' c' : ℝ, vertex a b c ≠ vertex a' b' c' →
      (∃ p, L a b c ∩ L a' b' c' = {p}) ∨
        ∃ v d : ℝ × ℝ, d ≠ 0 ∧ L a b c ∩ L a' b' c' = ray v d) ∧
    (∀ ε : ℝ, vertex (-1) (-ε) 0 = (1, ε)) ∧
    (∀ ε : ℝ, ε ≠ 0 → ε < 1 → ¬ Special (0, 0) (1, ε)) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 → L 0 0 0 ∩ moved ε = {(1 - ε, 0)}) ∧
    (∀ ε : ℝ, ε < 0 → L 0 0 0 ∩ moved ε = {(1, 0)}) ∧
    ∀ p : ℝ → ℝ × ℝ, (∀ ε, ε ≠ 0 → ε < 1 → p ε ∈ L 0 0 0 ∩ moved ε) →
      Tendsto p (𝓝[≠] 0) (𝓝 (1, 0)) := by
  have ne : L 0 0 0 ≠ moved 0 := fun e => origin_not_mem (e ▸ origin_mem)
  refine ⟨fun h => ?_, ⟨vertex_zero, vertex_moved 0, ne, origin_not_mem, fun t => common⟩,
    fun a b c a' b' c' n => ?_, vertex_moved, fun ε h k => ?_, fun ε => pos_point,
    fun ε => neg_point, fun p hp => ?_⟩
  · have u := (h _ _ ⟨_, _, _, rfl⟩ ⟨_, _, _, rfl⟩ ne).unique (common le_rfl)
      (common (one_le_two))
    exact absurd (congrArg Prod.fst u) (by norm_num)
  · by_cases s : Special (vertex a b c) (vertex a' b' c')
    · exact Or.inr (common_ray n s)
    · obtain ⟨p, hp, u⟩ := one_point s
      exact Or.inl ⟨p, Set.eq_singleton_iff_unique_mem.2 ⟨hp, u⟩⟩
  · have := not_special h k
    rwa [vertex_zero, vertex_moved] at this
  · have c : Tendsto (fun ε : ℝ => ((1 - max ε 0, 0) : ℝ × ℝ)) (𝓝[≠] 0) (𝓝 (1, 0)) := by
      have : Continuous fun ε : ℝ => ((1 - max ε 0, 0) : ℝ × ℝ) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine c.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with ε h k
    have m := hp ε h k
    rcases lt_or_gt_of_ne (show ε ≠ 0 from h) with s | s
    · rw [neg_point s] at m
      rw [show p ε = _ from m, max_eq_right s.le, sub_zero]
    · rw [pos_point s k] at m
      rw [show p ε = _ from m, max_eq_left s.le]

end Arche.Lessons.TropicalGeometry.FalseIntersection
