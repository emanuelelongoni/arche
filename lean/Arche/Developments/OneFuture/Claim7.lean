import Arche.Developments.OneFuture.Basic

set_option autoImplicit false

namespace Arche.Developments.OneFuture.Claim7

/-!
Certificate for the claim `m7` of `dev.ana.contract.picard.one-future`, stated in
the section "If the law is not so tame".
-/

open Set Filter Topology Function

/-- The claim `m7`. -/
theorem certificate :
    -- the speed is continuous
    Continuous (fun h : ℝ => 2 * √|h|) ∧
    -- two different true films from `0`
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun _ => (0 : ℝ)) (2 * √|0|) (Icc 0 1) t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ => t ^ 2) (2 * √|t ^ 2|) (Icc 0 1) t) ∧
    ((0 : ℝ) ^ 2 = 0 ∧ ∃ t ∈ Icc (0 : ℝ) 1, (0 : ℝ) ≠ t ^ 2) ∧
    -- with a speed of at most `M` one gets no farther than `Mt`
    ∀ (n : ℕ) (x v : ℝ → States n) (t M : ℝ), 0 ≤ t →
      (∀ s ∈ Icc 0 t, HasDerivWithinAt x (v s) (Icc 0 t) s) → (∀ s ∈ Icc 0 t, ‖v s‖ ≤ M) →
        ‖x t - x 0‖ ≤ M * t := by
  refine ⟨by fun_prop, fun t _ => by simpa using (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt,
    fun t ht => ?_, ⟨by norm_num, 1, by norm_num, by norm_num⟩, fun n x v t M ht hx hv => ?_⟩
  · rw [abs_of_nonneg (sq_nonneg t), Real.sqrt_sq ht.1]
    simpa using (hasDerivAt_pow 2 t).hasDerivWithinAt (s := Icc 0 1)
  · simpa [abs_of_nonneg ht] using
      (convex_Icc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le hx hv
        (left_mem_Icc.2 ht) (right_mem_Icc.2 ht)

end Arche.Developments.OneFuture.Claim7
