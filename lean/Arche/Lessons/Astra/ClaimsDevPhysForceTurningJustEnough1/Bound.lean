import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevPhysForceTurningJustEnough1.Bound
open MeasureTheory Set Real Filter Topology
noncomputable section

private lemma increasing {a b : ℝ} {f d : ℝ → ℝ}
    (h : ∀ s ∈ Icc a b, HasDerivWithinAt f (d s) (Icc a b) s)
    (p : ∀ s ∈ Icc a b, 0 ≤ d s) : MonotoneOn f (Icc a b) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (f' := d)
    (fun s hs => (h s hs).continuousWithinAt)
    (fun s hs => (h s (interior_subset hs)).mono interior_subset)
    (fun s hs => p s (interior_subset hs))

theorem certificate {V D A : ℝ → ℝ} {b u K : ℝ} (hu : 0 < u) (hk : 0 < K)
    (dv : ∀ s ∈ Icc (b-u) b, HasDerivWithinAt V (D s) (Icc (b-u) b) s)
    (dd : ∀ s ∈ Icc (b-u) b, HasDerivWithinAt D (A s) (Icc (b-u) b) s)
    (bound : ∀ s ∈ Icc (b-u) b, |A s| ≤ K) (flat : D b = 0) :
    (∀ s ∈ Icc (b-u) b, V b - V s ≤ K/2*(b-s)^2) ∧
    ∀ {m w l r : ℝ}, 0 < m → 0 < w → w < u →
      (∫ y in w..u, √(m/K)*(1/y)) = √(m/K)*log (u/w) ∧
      ∀ (x v : ℝ → ℝ), l ≤ r → x l = b-u → x r = b-w →
        (∀ t ∈ Icc l r, HasDerivWithinAt x (v t) (Icc l r) t) →
        (∀ t ∈ Icc l r, m/2*v t^2 + V (x t) = V b) →
        √(m/K)*log (u/w) ≤ r-l := by
  have hb : b ∈ Icc (b-u) b := ⟨by linarith,le_rfl⟩
  have inc : MonotoneOn (fun s => D s + K*(s-b)) (Icc (b-u) b) := by
    apply increasing (d := fun s => A s + K)
    · intro s hs
      exact ((dd s hs).add (((hasDerivAt_id' s).sub_const b).const_mul K).hasDerivWithinAt).congr_deriv
        (by simp)
    · intro s hs
      linarith [(abs_le.mp (bound s hs)).1]
  have inc' : MonotoneOn (fun s => -(V s + K/2*(s-b)^2)) (Icc (b-u) b) := by
    apply increasing (d := fun s => -(D s + K*(s-b)))
    · intro s hs
      exact ((dv s hs).add ((((hasDerivAt_id' s).sub_const b).pow 2).const_mul (K/2)).hasDerivWithinAt).neg.congr_deriv
        (by ring)
    · intro s hs
      have e := inc hs hb hs.2
      simp only [flat, sub_self, mul_zero, add_zero] at e
      exact neg_nonneg.mpr e
  have gap (s) (hs : s ∈ Icc (b-u) b) : V b - V s ≤ K/2*(b-s)^2 := by
    have e := inc' hs hb hs.2
    dsimp at e
    linarith
  refine ⟨gap, ?_⟩
  intro m w l r hm hw hwu
  constructor
  · rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos hw hu]
  intro x v lr xl xr dx en
  have cx : ContinuousOn x (Icc l r) := fun t ht => (dx t ht).continuousWithinAt
  obtain ⟨a, ⟨ha, ea⟩, last⟩ := (isCompact_Icc.of_isClosed_subset
    (cx.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left).exists_isMaxOn
      (show (Icc l r ∩ x ⁻¹' {b-u}).Nonempty from ⟨l,left_mem_Icc.mpr lr,xl⟩) continuousOn_id
  change x a = b-u at ea
  obtain ⟨z, ⟨hz, ez⟩, first⟩ := (isCompact_Icc.of_isClosed_subset
    ((cx.mono (Icc_subset_Icc_left ha.1)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left).exists_isMinOn
      (show (Icc a r ∩ x ⁻¹' {b-w}).Nonempty from ⟨r,right_mem_Icc.mpr ha.2,xr⟩) continuousOn_id
  change x z = b-w at ez
  have sub : Icc a z ⊆ Icc l r := Icc_subset_Icc ha.1 hz.2
  have range' (t) (ht : t ∈ Icc a z) : x t ∈ Ico (b-u) b := by
    constructor
    · by_contra! h
      obtain ⟨s,hs,e⟩ := intermediate_value_Icc (sub ht).2
        (cx.mono (Icc_subset_Icc_left (sub ht).1)) (show b-u ∈ Icc (x t) (x r) from ⟨h.le,by linarith⟩)
      have se : s ≤ a := last ⟨⟨(sub ht).1.trans hs.1,hs.2⟩,e⟩
      exact h.ne (by rwa [le_antisymm (hs.1.trans se) ht.1])
    · by_contra! h
      obtain ⟨s,hs,e⟩ := intermediate_value_Icc ht.1
        (cx.mono (Icc_subset_Icc ha.1 (sub ht).2)) (show b-w ∈ Icc (x a) (x t) from ⟨by linarith,by linarith⟩)
      have se : z ≤ s := first ⟨⟨hs.1,hs.2.trans (sub ht).2⟩,e⟩
      rw [le_antisymm ht.2 (se.trans hs.2)] at h
      linarith
  have mono : MonotoneOn (fun t => t + √(m/K)*log (b-x t)) (Icc a z) := by
    apply increasing (d := fun t => 1 + √(m/K)*(-v t/(b-x t)))
    · intro t ht
      exact (hasDerivAt_id' t).hasDerivWithinAt.add
        (((((dx t (sub ht)).mono sub).const_sub b).log
          (sub_pos.mpr (range' t ht).2).ne').const_mul _)
    · intro t ht
      have p := sub_pos.mpr (range' t ht).2
      have g := gap _ (Ico_subset_Icc_self (range' t ht))
      have speed : √(m/K)*v t ≤ b-x t := by
        apply le_of_sq_le_sq _ p.le
        rw [mul_pow, sq_sqrt (by positivity), div_mul_eq_mul_div, div_le_iff₀ hk]
        linarith [en t (sub ht)]
      rw [← mul_div_assoc, add_div' _ _ _ p.ne']
      exact div_nonneg (by linarith) p.le
  have e := mono (left_mem_Icc.mpr hz.1) (right_mem_Icc.mpr hz.1) hz.1
  dsimp at e
  rw [ea,ez,sub_sub_cancel,sub_sub_cancel] at e
  rw [log_div hu.ne' hw.ne']
  linarith [ha.1,hz.2]

end
end Arche.Lessons.Astra.ClaimsDevPhysForceTurningJustEnough1.Bound
