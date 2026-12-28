import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevPhysForceTwoBodiesThrowTheRoadAway2.Carts

open Set intervalIntegral

private lemma conserved {T : ℝ} {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt f 0 t) (t : ℝ) (ht : t ∈ Icc 0 T) : f t = f 0 := by
  have e := integral_eq_sub_of_hasDerivAt_of_le (f' := fun _ => (0 : ℝ)) ht.1
    (hc.mono (Icc_subset_Icc_right ht.2))
    (fun s hs => hd s ⟨hs.1, hs.2.trans_le ht.2⟩) intervalIntegrable_const
  exact sub_eq_zero.mp (by simpa using e.symm)

/-- Orient the track from the heavy cart to the light one. The rope tension
F can vary arbitrarily. Only interior times need the equations of motion.
At a meeting both signed displacements and integrals of speed are determined. -/
theorem meeting_place (T : ℝ) (hT : 0 < T) (x y v w F : ℝ → ℝ)
    (cx : ContinuousOn x (Icc 0 T)) (cy : ContinuousOn y (Icc 0 T))
    (cv : ContinuousOn v (Icc 0 T)) (cw : ContinuousOn w (Icc 0 T))
    (dx : ∀ t ∈ Ioo 0 T, HasDerivAt x (v t) t)
    (dy : ∀ t ∈ Ioo 0 T, HasDerivAt y (w t) t)
    (dv : ∀ t ∈ Ioo 0 T, HasDerivAt v (F t / 3) t)
    (dw : ∀ t ∈ Ioo 0 T, HasDerivAt w (-F t) t)
    (pull : ∀ t ∈ Ioo 0 T, 0 ≤ F t)
    (gap : y 0 - x 0 = 8) (rest : v 0 = 0 ∧ w 0 = 0) (meet : x T = y T) :
    (∀ t ∈ Icc 0 T, 3 * v t + w t = 0 ∧ |w t| = 3 * |v t| ∧
        (3 * x t + y t) / 4 = x 0 + 2) ∧
    x T - x 0 = 2 ∧ y 0 - y T = 6 ∧
    (∫ t in (0 : ℝ)..T, |v t|) = 2 ∧ (∫ t in (0 : ℝ)..T, |w t|) = 6 := by
  have momentum (t : ℝ) (ht : t ∈ Icc 0 T) : 3 * v t + w t = 0 := by
    have e := conserved (f := fun s => 3 * v s + w s)
      ((continuousOn_const.mul cv).add cw)
      (fun s hs => (((dv s hs).const_mul 3).add (dw s hs)).congr_deriv (by ring)) t ht
    simpa [rest.1, rest.2] using e
  have centre (t : ℝ) (ht : t ∈ Icc 0 T) : (3 * x t + y t) / 4 = x 0 + 2 := by
    have e := conserved (f := fun s => 3 * x s + y s)
      ((continuousOn_const.mul cx).add cy)
      (fun s hs => (((dx s hs).const_mul 3).add (dy s hs)).congr_deriv
        (momentum s (Ioo_subset_Icc_self hs))) t ht
    linarith
  have c := centre T (right_mem_Icc.mpr hT.le)
  have ex : x T - x 0 = 2 := by linarith
  have ey : y 0 - y T = 6 := by linarith
  have mono : MonotoneOn v (Icc 0 T) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => F t / 3)
      (convex_Icc _ _) cv
    · rw [interior_Icc]
      exact fun t ht => (dv t ht).hasDerivWithinAt
    · rw [interior_Icc]
      exact fun t ht => div_nonneg (pull t ht) (by norm_num)
  have pos (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ v t := by
    rw [← rest.1]
    exact mono (left_mem_Icc.mpr hT.le) ht ht.1
  refine ⟨?_, ex, ey, ?_, ?_⟩
  · intro t ht
    refine ⟨momentum t ht, ?_, centre t ht⟩
    rw [show w t = -(3 * v t) by linarith [momentum t ht], abs_neg, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  · rw [← ex]
    apply integral_eq_sub_of_hasDerivAt_of_le hT.le cx _ (cv.abs.intervalIntegrable_of_Icc hT.le)
    intro t ht
    rw [abs_of_nonneg (pos t (Ioo_subset_Icc_self ht))]
    exact dx t ht
  · rw [← ey, show y 0 - y T = -y T - -y 0 by ring]
    apply integral_eq_sub_of_hasDerivAt_of_le (f := fun t => -y t) hT.le cy.neg _
      (cw.abs.intervalIntegrable_of_Icc hT.le)
    intro t ht
    have h := Ioo_subset_Icc_self ht
    rw [abs_of_nonpos (show w t ≤ 0 by linarith [pos t h, momentum t h])]
    exact (dy t ht).neg


noncomputable def μ (m n : ℝ) := m * n / (m + n)

/-- At every instant, subtraction gives the relative acceleration. This
holds in particular when the force is any function of relative position. -/
theorem reduced_mass :
    μ 4 4 = 2 ∧ μ 2 6 = 3/2 ∧ μ 7 42 = 6 ∧
    ∀ m n : ℝ, 0 < m → 0 < n →
      0 < μ m n ∧ μ m n < min m n ∧ 1 / μ m n = 1/m + 1/n ∧
      ∀ {V : Type} [AddCommGroup V] [Module ℝ V] (F : V → V) (x y u v : V),
        m • u = F (x-y) → n • v = -F (x-y) → μ m n • (u-v) = F (x-y) := by
  refine ⟨by norm_num [μ], by norm_num [μ], by norm_num [μ], ?_⟩
  intro m n hm hn
  have add : 0 < m+n := by positivity
  have inv : 1 / μ m n = 1/m + 1/n := by unfold μ; field_simp; ring
  refine ⟨by unfold μ; positivity, lt_min ?_ ?_, inv, ?_⟩
  · exact (div_lt_iff₀ add).mpr (by nlinarith [sq_pos_of_pos hm])
  · exact (div_lt_iff₀ add).mpr (by nlinarith [sq_pos_of_pos hn])
  intro V _ _ F x y u v hu hv
  have U : (1/m) • F (x-y) = u := by rw [← hu, smul_smul, one_div, inv_mul_cancel₀ hm.ne', one_smul]
  have W : (1/n) • F (x-y) = -v := by
    rw [show F (x-y) = -(n • v) by rw [hv, neg_neg], smul_neg, smul_smul, one_div,
      inv_mul_cancel₀ hn.ne', one_smul]
  have hμ : 0 < μ m n := by unfold μ; positivity
  rw [sub_eq_add_neg, ← U, ← W, ← add_smul, ← inv, smul_smul, one_div,
    mul_inv_cancel₀ hμ.ne', one_smul]

end Arche.Lessons.Astra.ClaimsDevPhysForceTwoBodiesThrowTheRoadAway2.Carts
