import Mathlib
open Metric Filter Set Topology
namespace Arche.Lessons.FourierSeries.UniformBoundedness

variable {K X ι : Type*} [RCLike K] [NormedAddCommGroup X] [NormedSpace K X]
  {Y : ι → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace K (Y i)]
  [CompleteSpace X] (T : ∀ i, X →L[K] Y i)

omit [CompleteSpace X] in
private lemma scale {r : ℝ} (hr : 0 < r) (y : X) :
    ‖(r : K) • y‖ = r * ‖y‖ := by
  rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hr]

/-- ana.fourier.uniform-boundedness.proof-by-baire. -/
theorem byCategory (hp : ∀ x, ∃ C : ℝ, ∀ i, ‖T i x‖ ≤ C) :
    ∃ C : ℝ, ∀ i, ‖T i‖ ≤ C := by
  -- Step 1. Closed levels cover X.
  let F (m : ℕ) := {x : X | ∀ i, ‖T i x‖ ≤ (m : ℝ) + 1}
  have closed (m : ℕ) : IsClosed (F m) := by
    unfold F
    rw [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (T i).continuous.norm continuous_const
  have full : ⋃ m, F m = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨C, hC⟩ := hp x
    obtain ⟨m, hm⟩ := exists_nat_gt C
    exact mem_iUnion.mpr ⟨m, fun i => (hC i).trans (by linarith)⟩
  obtain ⟨m, x, hx⟩ := nonempty_interior_of_iUnion_of_closed closed full
  obtain ⟨r, hr, sub⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  -- Step 2. Subtract the value at the centre.
  refine ⟨2 * (m + 1 : ℝ) / r, fun i => ?_⟩
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro y hy
  let v := (r : K) • y
  have hv : x + v ∈ closedBall x r := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, scale hr y, hy, mul_one]
  have h := (norm_sub_le (T i (x+v)) (T i x)).trans
    (add_le_add (sub hv i) (sub (mem_closedBall_self hr.le) i))
  rw [← map_sub, add_sub_cancel_left, show v = (r : K) • y from rfl, map_smul, scale hr] at h
  rw [le_div_iff₀ hr]
  linarith

-- Step 1 of the second proof, in upper-bound form.
omit [CompleteSpace X] in
private lemma localBound (i : ι) (x : X) {r M : ℝ} (hr : 0 < r) (hm : 0 ≤ M)
    (h : ∀ z, ‖z-x‖ ≤ r → ‖T i z‖ ≤ M) : r * ‖T i‖ ≤ M := by
  rw [mul_comm, ← le_div_iff₀ hr]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro y hy
  let v := (r : K) • y
  have hv : ‖v‖ = r := by simp [v, scale hr, hy]
  have hp := h (x+v) (by simp [hv])
  have hn := h (x-v) (by rw [sub_right_comm, sub_self, zero_sub, norm_neg, hv])
  have hh := (norm_sub_le _ _).trans (add_le_add hp hn)
  rw [← map_sub, show x+v-(x-v) = (2 : K) • v by rw [two_smul]; abel,
    map_smul, norm_smul, RCLike.norm_ofNat] at hh
  unfold v at hh
  rw [map_smul, scale hr] at hh
  rw [le_div_iff₀ hr]
  linarith

/-- ana.fourier.uniform-boundedness.proof-by-a-gliding-hump. -/
theorem byHumps (hp : ∀ x, ∃ C : ℝ, ∀ i, ‖T i x‖ ≤ C) :
    ∃ C : ℝ, ∀ i, ‖T i‖ ≤ C := by
  by_contra! h
  -- Step 2. Choose the operators and then the successive displacements.
  choose j hj using fun n : ℕ => h (4^(n+1))
  let r : ℝ := 1/3
  have hr : 0 < r := by norm_num [r]
  have small : r < 1 := by norm_num [r]
  have move (n : ℕ) (x : X) : ∃ z, ‖z-x‖ ≤ r^(n+1) ∧
      2/3 * r^(n+1) * ‖T (j n)‖ ≤ ‖T (j n) z‖ := by
    by_contra! bad
    have big := hj n
    have pos : 0 < ‖T (j n)‖ := lt_trans (by positivity) big
    have ub := localBound T (j n) x (pow_pos hr (n+1))
      (M := 2/3 * r^(n+1) * ‖T (j n)‖) (by positivity)
      (fun z hz => (bad z hz).le)
    linarith [mul_pos (pow_pos hr (n+1)) pos]
  choose advance ha using move
  let x : ℕ → X := Nat.rec 0 advance
  have jump (n : ℕ) : dist (x n) (x (n+1)) ≤ r * r^n := by
    rw [dist_comm, dist_eq_norm, ← pow_succ']
    exact (ha n (x n)).1
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r r small jump)
  obtain ⟨C, hC⟩ := hp z
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1 : ℝ) < 4/3)).eventually (eventually_gt_atTop (6*C))).exists
  have tail : ‖x (n+1) - z‖ ≤ 1/2 * r^(n+1) := by
    rw [← dist_eq_norm]
    apply (dist_le_of_le_geometric_of_tendsto r r small jump hz (n+1)).trans
    unfold r
    apply le_of_eq
    ring
  have err := (T (j n)).le_opNorm (x (n+1)-z)
  rw [map_sub] at err
  have upper := (norm_le_norm_sub_add (T (j n) (x (n+1))) (T (j n) z)).trans
    (add_le_add (err.trans (mul_le_mul_of_nonneg_left tail (norm_nonneg _))) (hC _))
  have lower : 2/3 * r^(n+1) * ‖T (j n)‖ ≤ ‖T (j n) (x (n+1))‖ := (ha n (x n)).2
  have growth := mul_lt_mul_of_pos_left (hj n) (pow_pos hr (n+1))
  rw [← mul_pow, show r * 4 = 4/3 by norm_num [r], pow_succ] at growth
  linarith [show 0 < (4/3 : ℝ)^n by positivity]
end Arche.Lessons.FourierSeries.UniformBoundedness
