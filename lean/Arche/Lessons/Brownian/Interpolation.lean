import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic

/-! Piecewise linear interpolation, for the construction of Brownian motion by midpoints. -/

open Finset
open scoped NNReal

namespace Arche.Lessons.Brownian.Interpolation

/-- The part of `[0, x]` in the interval `[i, i+1]`. -/
noncomputable def cut (x : ℝ≥0) (i : ℕ) : ℝ≥0 := min 1 (x - i)

theorem cut_le (x : ℝ≥0) (i : ℕ) : cut x i ≤ 1 := min_le_left _ _

theorem cut_one {x : ℝ≥0} {i : ℕ} (h : ((i + 1 : ℕ) : ℝ≥0) ≤ x) : cut x i = 1 :=
  min_eq_left (le_tsub_of_add_le_left (by push_cast at h; exact h))

theorem cut_zero {x : ℝ≥0} {i : ℕ} (h : x ≤ i) : cut x i = 0 := by
  rw [cut, tsub_eq_zero_of_le h, min_eq_right zero_le_one]

theorem cut_mid {x : ℝ≥0} {i : ℕ} (h : x ≤ (i + 1 : ℕ)) : cut x i = x - i :=
  min_eq_right (tsub_le_iff_left.2 (by push_cast at h; exact h))

theorem continuous_cut (i : ℕ) : Continuous fun x => cut x i := by
  unfold cut; fun_prop

theorem cut_min (x y : ℝ≥0) (i : ℕ) : min (cut x i) (cut y i) = cut (min x y) i := by
  have mono : Monotone fun x => cut x i := fun x y h => min_le_min le_rfl (tsub_le_tsub_right h _)
  exact (mono.map_min).symm

theorem sum_cut {x : ℝ≥0} {N : ℕ} (h : x ≤ N) : ∑ i ∈ range N, cut x i = x := by
  have (N : ℕ) : ∑ i ∈ range N, cut x i = min (N : ℝ≥0) x := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, ih]
      rcases le_total x N with h | h
      · rw [cut_zero h, min_eq_right h, min_eq_right (h.trans (by simp)), add_zero]
      · rw [min_eq_left h, cut, ← min_add_add_left, add_tsub_cancel_of_le h]
        push_cast; rfl
  rw [this, min_eq_right h]

/-- The function that has the value `a j` at `j = 0, …, N` and is linear between these points. -/
noncomputable def interp (a : ℕ → ℝ) (N : ℕ) (x : ℝ≥0) : ℝ :=
  a 0 + ∑ i ∈ range N, (a (i + 1) - a i) * cut x i

theorem continuous_interp (a : ℕ → ℝ) (N : ℕ) : Continuous (interp a N) := by
  have := continuous_cut
  unfold interp
  fun_prop

theorem interp_above (a : ℕ → ℝ) {N : ℕ} {x : ℝ≥0} (h : (N : ℝ≥0) ≤ x) : interp a N x = a N := by
  induction N with
  | zero => simp [interp]
  | succ N ih =>
    have := ih (le_trans (by simp) h)
    rw [interp] at this ⊢
    rw [sum_range_succ, ← add_assoc, this, cut_one h]
    simp

theorem interp_eq (a : ℕ → ℝ) {N j : ℕ} {x : ℝ≥0} (hj : j < N) (h1 : (j : ℝ≥0) ≤ x)
    (h2 : x ≤ (j + 1 : ℕ)) : interp a N x = a j + (a (j + 1) - a j) * (x - j) := by
  induction N, hj using Nat.le_induction with
  | base =>
    have := interp_above a h1
    rw [interp] at this ⊢
    rw [sum_range_succ, ← add_assoc, this, cut_mid h2, NNReal.coe_sub h1]
    simp
  | succ N hN ih =>
    rw [interp] at ih ⊢
    rw [sum_range_succ, ← add_assoc, ih, cut_zero (h2.trans (by exact_mod_cast hN))]
    simp

theorem interp_nat (a : ℕ → ℝ) {N j : ℕ} (hj : j ≤ N) : interp a N j = a j := by
  rcases hj.eq_or_lt with rfl | hj
  · exact interp_above a le_rfl
  · rw [interp_eq a hj le_rfl (by simp)]; simp

theorem exists_piece {N : ℕ} (hN : 0 < N) {x : ℝ≥0} (hx : x ≤ N) :
    ∃ j < N, (j : ℝ≥0) ≤ x ∧ x ≤ (j + 1 : ℕ) := by
  rcases hx.eq_or_lt with rfl | hx
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    exact ⟨m, by simp, by simp, le_rfl⟩
  · exact ⟨⌊x⌋₊, (Nat.floor_lt zero_le).2 hx, Nat.floor_le zero_le, by
      push_cast; exact (Nat.lt_floor_add_one x).le⟩

/-- If new points are inserted in the middle, with the average of the neighbours and an error of at
most `M`, then the piecewise linear function changes by at most `M`. -/
theorem refine_midpoints {a b e : ℕ → ℝ} {N : ℕ} (hN : 0 < N) (h0 : ∀ j, b (2 * j) = a j)
    (h1 : ∀ j, b (2 * j + 1) = 1 / 2 * (a j + a (j + 1)) + e j) {M : ℝ}
    (hM : ∀ j < N, |e j| ≤ M) {x : ℝ≥0} (hx : x ≤ N) :
    |interp b (2 * N) (2 * x) - interp a N x| ≤ M := by
  obtain ⟨j, hj, j1, j2⟩ := exists_piece hN hx
  have j1' : (j : ℝ) ≤ x := by exact_mod_cast j1
  have j2' : (x : ℝ) ≤ j + 1 := by exact_mod_cast j2
  have h2 : b (2 * j + 1 + 1) = a (j + 1) := h0 (j + 1)
  rw [interp_eq a hj j1 j2]
  -- The difference is `θ e_j` with `0 ≤ θ ≤ 1`.
  obtain ⟨θ, t0, t1, hθ⟩ : ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ interp b (2 * N) (2 * x) -
      (a j + (a (j + 1) - a j) * (x - j)) = θ * e j := by
    rcases le_total (2 * (x : ℝ)) (2 * j + 1) with h | h
    · refine ⟨2 * (x - j), by linarith, by linarith, ?_⟩
      rw [interp_eq b (j := 2 * j) (by omega) (by push_cast; gcongr)
        (by rw [← NNReal.coe_le_coe]; push_cast; exact h), h0, h1]
      push_cast
      ring
    · refine ⟨2 - 2 * (x - j), by linarith, by linarith, ?_⟩
      rw [interp_eq b (j := 2 * j + 1) (by omega)
        (by rw [← NNReal.coe_le_coe]; push_cast; exact h)
        (by rw [← NNReal.coe_le_coe]; push_cast; linarith), h2, h1]
      push_cast
      ring
  rw [hθ, abs_mul, abs_of_nonneg t0]
  calc θ * |e j| ≤ 1 * |e j| := by gcongr
    _ ≤ M := by rw [one_mul]; exact hM j hj

end Arche.Lessons.Brownian.Interpolation
