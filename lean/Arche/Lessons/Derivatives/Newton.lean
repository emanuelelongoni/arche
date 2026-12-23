import Mathlib

open Set Filter Topology Metric
namespace Arche.Lessons.Derivatives.Newton

noncomputable def step (f : ℝ → ℝ) (x : ℝ) := x - f x / deriv f x

/-- ana.deriv.newton.proof. Local quadratic error and convergence for every start. -/
theorem newton {I : Set ℝ} (ho : IsOpen I) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f I)
    {z : ℝ} (hz : z ∈ I) (hzero : f z = 0) (hn : deriv f z ≠ 0) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ a : ℝ, |a-z| ≤ δ →
      let u := fun n : ℕ => (step f)^[n] a
      (∀ n, u n ∈ I ∧ deriv f (u n) ≠ 0 ∧ |u n-z| ≤ δ ∧
        |u (n+1)-z| ≤ K * |u n-z|^2) ∧ Tendsto u atTop (𝓝 z) := by
  -- 1. Restrict to a compact interval where the derivative stays away from zero.
  have hd : ContDiffOn ℝ 1 (deriv f) I :=
    ((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) ho).mp hf).2.2
  have hdd : ContinuousOn (deriv (deriv f)) I :=
    ((contDiffOn_succ_iff_deriv_of_isOpen (n := 0) ho).mp hd).2.2.continuousOn
  let m := |deriv f z| / 2
  have hm : 0 < m := half_pos (abs_pos.mpr hn)
  have he : ∀ᶠ x in 𝓝 z, x ∈ I ∧ m < |deriv f x| :=
    (eventually_mem_set.mpr (ho.mem_nhds hz)).and
      ((hd.continuousOn.continuousAt (ho.mem_nhds hz)).abs.eventually
        (lt_mem_nhds (half_lt_self (abs_pos.mpr hn))))
  obtain ⟨r, hr, hb⟩ := nhds_basis_closedBall.eventually_iff.mp he
  have sub : closedBall z r ⊆ I := fun _ h => (hb h).1
  obtain ⟨w, _, hw⟩ := (isCompact_closedBall z r).exists_isMaxOn
    ⟨z, mem_closedBall_self hr.le⟩ (hdd.abs.mono sub)
  let M := |deriv (deriv f) w|
  have hM : 0 ≤ M := abs_nonneg _
  let K := (M+1)/(2*m)
  have hk : 0 < K := by unfold K; positivity
  -- 2. Expand at the iterate, including the stationary case separately.
  have oneStep (x : ℝ) (hx : |x-z| ≤ r) :
      x ∈ I ∧ deriv f x ≠ 0 ∧ |step f x-z| ≤ K * |x-z|^2 := by
    have bx : x ∈ closedBall z r := by rwa [mem_closedBall, Real.dist_eq]
    obtain ⟨hi, hl⟩ := hb bx
    have ne := abs_pos.mp (hm.trans hl)
    refine ⟨hi, ne, ?_⟩
    by_cases h : x = z
    · simp [h, step, hzero]
    have seg : uIcc x z ⊆ closedBall z r :=
      (convex_closedBall z r).ordConnected.uIcc_subset bx (mem_closedBall_self hr.le)
    obtain ⟨t, ht, eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
      (n := 1) h (hf.mono (seg.trans sub))
    have bound : |deriv (deriv f) t| ≤ M := hw (seg (Ioo_subset_Icc_self ht))
    have dx := (hf.differentiableOn (by norm_num)).differentiableAt (ho.mem_nhds hi)
    rw [hzero, show (1 : ℕ) = 0+1 from rfl, taylorWithinEval_succ] at eq
    simp [iteratedDerivWithin_one, dx.derivWithin (uniqueDiffOn_uIcc h x left_mem_uIcc),
      iteratedDeriv_succ, Nat.factorial] at eq
    have identity : step f x-z = deriv (deriv f) t / (2*deriv f x) * (z-x)^2 := by
      unfold step
      field_simp
      linarith
    rw [identity, abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_pow, abs_sub_comm z x]
    exact mul_le_mul_of_nonneg_right
      (div_le_div₀ (by positivity) (by linarith : |deriv (deriv f) t| ≤ M+1)
        (by positivity) (by linarith : 2*m ≤ 2*|deriv f x|)) (sq_nonneg _)
  -- 3. Invariance and a geometric majorant.
  let δ := min r (1/(2*K))
  have hp : 0 < δ := by unfold δ; positivity
  have small : δ * (2*K) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨δ, K, hp, hk, ?_⟩
  intro a ha u
  have recu (n : ℕ) : u (n+1) = step f (u n) := Function.iterate_succ_apply' _ _ _
  have decay (n : ℕ) : |u n-z| ≤ δ ∧ |u n-z| ≤ (1/2:ℝ)^n * δ := by
    induction n with
    | zero => simpa [u] using ha
    | succ n ih =>
      have e := (oneStep (u n) (ih.1.trans (min_le_left _ _))).2.2
      have c : K * |u n-z| ≤ 1/2 := by
        nlinarith [mul_le_mul_of_nonneg_left ih.1 hk.le]
      have d : |u (n+1)-z| ≤ 1/2 * |u n-z| := by
        rw [recu]
        exact e.trans (by rw [sq, ← mul_assoc]; gcongr)
      constructor
      · linarith [ih.1]
      · rw [pow_succ', mul_assoc]
        exact d.trans (by gcongr; exact ih.2)
  constructor
  · intro n
    obtain ⟨i, j, k⟩ := oneStep (u n) ((decay n).1.trans (min_le_left _ _))
    exact ⟨i, j, (decay n).1, by rw [recu]; exact k⟩
  · rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun n => show dist (u n) z ≤ (1/2:ℝ)^n * δ from by rw [Real.dist_eq]; exact (decay n).2)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const δ)

end Arche.Lessons.Derivatives.Newton
