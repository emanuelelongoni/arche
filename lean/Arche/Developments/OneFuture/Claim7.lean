import Arche.Developments.OneFuture.Basic

set_option autoImplicit false

namespace Arche.Developments.OneFuture.Claim7

/-!
Certificate for the claim `m7` of `dev.ana.contract.picard.one-future`, stated in
the section "If the law is not so tame".
-/

open Set Filter Topology Function

/-- A film whose speed is at most `M` as long as it is in the ball of radius `r` round its first
picture stays in this ball up to the time `r/M`, and is at the time `s` at most `Ms` away. -/
theorem stays {n : ℕ} {x v : ℝ → States n} {t M r : ℝ} (hM : 0 < M) (ht : t ≤ r / M)
    (hx : ∀ s ∈ Icc 0 t, HasDerivWithinAt x (v s) (Icc 0 t) s)
    (hv : ∀ s ∈ Icc 0 t, ‖x s - x 0‖ ≤ r → ‖v s‖ ≤ M) :
    ∀ s ∈ Icc 0 t, ‖x s - x 0‖ ≤ M * s := by
  have cont : ContinuousOn x (Icc 0 t) := fun s hs => (hx s hs).continuousWithinAt
  have der : ∀ s ∈ Ico 0 t, HasDerivWithinAt x (v s) (Ici s) s := fun s hs =>
    (hx s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
  -- before the time `t` the film is below the line that reaches `r` at the time `u`
  have inside : ∀ u ∈ Ico 0 t, ‖x u - x 0‖ ≤ r := by
    intro u hu
    have hr : 0 < r := by
      have := (hu.1.trans_lt hu.2).trans_le ht
      rwa [lt_div_iff₀ hM, zero_mul] at this
    rcases hu.1.eq_or_lt with rfl | hpos
    · simpa using hr.le
    have := image_norm_le_of_norm_deriv_right_lt_deriv_boundary (f := fun s => x s - x 0) (f' := v)
      (a := 0) (b := u) (B := fun s => r / u * s) (B' := fun _ => r / u)
      ((cont.mono (Icc_subset_Icc_right hu.2.le)).sub continuousOn_const)
      (fun s hs => (der s ⟨hs.1, hs.2.trans hu.2⟩).sub_const _) (by simp)
      (fun s => by simpa using (hasDerivAt_id s).const_mul (r / u))
      (fun s hs he => by
        have h1 : r / u * s ≤ r := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
          exact mul_le_mul_of_nonneg_left hs.2.le hr.le
        refine (hv s ⟨hs.1, (hs.2.trans hu.2).le⟩ (he.trans_le h1)).trans_lt ?_
        rw [lt_div_iff₀ hpos, mul_comm, ← lt_div_iff₀ hM]
        exact hu.2.trans_le ht)
      (right_mem_Icc.mpr hpos.le)
    rwa [div_mul_cancel₀ _ hpos.ne'] at this
  intro s hs
  have := norm_image_sub_le_of_norm_deriv_right_le_segment cont der
    (fun u hu => hv u (Ico_subset_Icc_self hu) (inside u hu)) s hs
  simpa using this

/-- The claim `m7`. -/
theorem certificate :
    -- the speed is continuous
    Continuous (fun h : ℝ => 2 * √|h|) ∧
    -- two different true films from `0`
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun _ => (0 : ℝ)) (2 * √|0|) (Icc 0 1) t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ => t ^ 2) (2 * √|t ^ 2|) (Icc 0 1) t) ∧
    ((0 : ℝ) ^ 2 = 0 ∧ ∃ t ∈ Icc (0 : ℝ) 1, (0 : ℝ) ≠ t ^ 2) ∧
    -- with a speed of at most `M` one gets no farther than `Mt`
    (∀ (n : ℕ) (x v : ℝ → States n) (t M : ℝ), 0 ≤ t →
      (∀ s ∈ Icc 0 t, HasDerivWithinAt x (v s) (Icc 0 t) s) → (∀ s ∈ Icc 0 t, ‖v s‖ ≤ M) →
        ‖x t - x 0‖ ≤ M * t) ∧
    -- so in a ball of radius `r` round the first picture one is safe for the time `r/M`, also if the
    -- speed is known to be at most `M` only in this ball
    ∀ (n : ℕ) (x v : ℝ → States n) (t M r : ℝ), 0 < M → t ≤ r / M →
      (∀ s ∈ Icc 0 t, HasDerivWithinAt x (v s) (Icc 0 t) s) →
      (∀ s ∈ Icc 0 t, ‖x s - x 0‖ ≤ r → ‖v s‖ ≤ M) → ∀ s ∈ Icc 0 t, ‖x s - x 0‖ ≤ r := by
  refine ⟨by fun_prop, fun t _ => by simpa using (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt,
    fun t ht => ?_, ⟨by norm_num, 1, by norm_num, by norm_num⟩, fun n x v t M ht hx hv => ?_,
    fun n x v t M r hM ht hx hv s hs => (stays hM ht hx hv s hs).trans ?_⟩
  · rw [abs_of_nonneg (sq_nonneg t), Real.sqrt_sq ht.1]
    simpa using (hasDerivAt_pow 2 t).hasDerivWithinAt (s := Icc 0 1)
  · simpa [abs_of_nonneg ht] using
      (convex_Icc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le hx hv
        (left_mem_Icc.2 ht) (right_mem_Icc.2 ht)
  · rw [mul_comm, ← le_div_iff₀ hM]
    exact hs.2.trans ht

end Arche.Developments.OneFuture.Claim7
