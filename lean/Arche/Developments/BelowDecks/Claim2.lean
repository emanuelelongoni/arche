import Arche.Lessons.Physics.Frames

set_option autoImplicit false

namespace Arche.Developments.BelowDecks.Claim2

open Filter Topology Arche.Lessons.Physics.Frames

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The equation of the fall that begins again. Functions on `[0, ∞)` are functions on `ℝ` of which only
the values at `t ≥ 0` are used. -/
def Again (s v : ℝ → V) : Prop :=
  ∀ t h : ℝ, 0 ≤ t → 0 ≤ h → s (t + h) = s t + h • v t + s h

/-- `s(h)/h → 0` as `h > 0` tends to `0`. -/
def FromRest (s : ℝ → V) : Prop := Tendsto (fun h : ℝ => h⁻¹ • s h) (𝓝[>] 0) (𝓝 0)

/-- Claim m2. The first part uses the equation alone. The second adds the condition `s(h)/h → 0`. The
third says that `s(t) = t² c + t b`, `v(t) = 2 t c` solves the equation for all `b` and `c`; for `b ≠ 0`
the condition fails, and `s(t) = t² s(1)` and `v(1) = 2 s(1)` are false. -/
theorem certificate :
    (∀ s v : ℝ → V, Again s v →
      (∀ t h : ℝ, 0 ≤ t → 0 ≤ h → h • v t = t • v h) ∧ ∀ t : ℝ, 0 ≤ t → v t = t • v 1) ∧
    (∀ s v : ℝ → V, Again s v → FromRest s →
      (∀ t : ℝ, 0 ≤ t → s t = t ^ 2 • s 1) ∧ v 1 = (2 : ℝ) • s 1) ∧
    (∀ b c : V, Again (fun t => t ^ 2 • c + t • b) (fun t => (2 * t) • c) ∧
      (b ≠ 0 → ¬ FromRest (fun t : ℝ => t ^ 2 • c + t • b) ∧
        (¬ ∀ t : ℝ, 0 ≤ t → t ^ 2 • c + t • b = t ^ 2 • ((1 : ℝ) ^ 2 • c + (1 : ℝ) • b)) ∧
        ((2 : ℝ) * 1) • c ≠ (2 : ℝ) • ((1 : ℝ) ^ 2 • c + (1 : ℝ) • b))) := by
  refine ⟨fun s v H => ?_, fun s v H R => ?_, fun b c => ⟨fun t h _ _ => by module, fun hb => ?_⟩⟩
  · have swap : ∀ t h : ℝ, 0 ≤ t → 0 ≤ h → h • v t = t • v h := by
      intro t h ht hh
      have h1 := H t h ht hh
      rw [add_comm t h, H h t hh ht] at h1
      have h2 : t • v h + (s h + s t) = h • v t + (s h + s t) := by
        calc _ = s h + t • v h + s t := by abel
          _ = _ := h1
          _ = _ := by abel
      exact (add_right_cancel h2).symm
    exact ⟨swap, fun t ht => by simpa using swap t 1 ht zero_le_one⟩
  · obtain ⟨c, hc, -⟩ := free_fall.1 s v ⟨R, H⟩
    have h1 : s 1 = c := by simpa using (hc 1 zero_le_one).1
    exact ⟨fun t ht => by rw [h1, (hc t ht).1], by rw [h1, (hc 1 zero_le_one).2, mul_one]⟩
  · have bad : ((2 : ℝ) * 1) • c ≠ (2 : ℝ) • ((1 : ℝ) ^ 2 • c + (1 : ℝ) • b) := by
      intro h
      have h' := sub_eq_zero.2 h.symm
      have e : (2 : ℝ) • ((1 : ℝ) ^ 2 • c + (1 : ℝ) • b) - ((2 : ℝ) * 1) • c = (2 : ℝ) • b := by
        module
      rw [e] at h'
      exact hb ((smul_eq_zero.1 h').resolve_left two_ne_zero)
    refine ⟨fun R => ?_, fun h => ?_, bad⟩
    · -- `s(h)/h = h c + b` tends to `b`
      have h1 : Tendsto (fun h : ℝ => h⁻¹ • (h ^ 2 • c + h • b)) (𝓝[>] 0) (𝓝 (0 + b)) := by
        refine ((square_small c).add_const b).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with h hh
        rw [smul_add, inv_smul_smul₀ (ne_of_gt hh)]
      rw [zero_add] at h1
      exact hb (tendsto_nhds_unique h1 R)
    · have h' := sub_eq_zero.2 (h 2 zero_le_two).symm
      have e : (2 : ℝ) ^ 2 • ((1 : ℝ) ^ 2 • c + (1 : ℝ) • b) - ((2 : ℝ) ^ 2 • c + (2 : ℝ) • b) =
          (2 : ℝ) • b := by module
      rw [e] at h'
      exact hb ((smul_eq_zero.1 h').resolve_left two_ne_zero)

end Arche.Developments.BelowDecks.Claim2
