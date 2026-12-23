import Mathlib

open Set
namespace Arche.Lessons.Pde.Perron

/-- ana.pde.perron.proof, Step 4. The boundary estimate needs only compactness,
continuity and the strict positivity of the barrier off its contact point. -/
theorem boundaryEstimate {X : Type*} [TopologicalSpace X] {S : Set X}
    (k : IsCompact S) {b : X} (hb : b ∈ S) {g w : X → ℝ}
    (cg : ContinuousOn g S) (cw : ContinuousOn w S)
    (zero : w b = 0) (pos : ∀ x ∈ S, x ≠ b → 0 < w x)
    {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ S, |g x - g b| ≤ ε + K * w x := by
  let f := fun x => |g x - g b|
  have cf : ContinuousOn f S := (cg.sub continuousOn_const).abs
  obtain ⟨p,hp,m⟩ := k.exists_isMaxOn ⟨b,hb⟩ cf
  let A := S ∩ f ⁻¹' Ici ε
  have ka : IsCompact A := cf.upperSemicontinuousOn.isCompact_inter_preimage_Ici k ε
  by_cases h : A.Nonempty
  · obtain ⟨q,hq,l⟩ := ka.exists_isMinOn h (cw.mono inter_subset_left)
    have ne : q ≠ b := by
      intro eq
      have bad : ε ≤ f q := hq.2
      simp [f,eq,he.not_ge] at bad
    have d := pos q hq.1 ne
    have kp : 0 ≤ f p / w q := div_nonneg (abs_nonneg _) d.le
    refine ⟨_,kp,fun x hx => ?_⟩
    by_cases small : f x < ε
    · have nn : 0 ≤ w x := by
        by_cases e : x = b
        · simp [e,zero]
        exact (pos x hx e).le
      exact small.le.trans (le_add_of_nonneg_right (mul_nonneg kp nn))
    have low : w q ≤ w x := l (show x ∈ A from ⟨hx,show ε ≤ f x from le_of_not_gt small⟩)
    have upper : f p ≤ f p / w q * w x := by
      calc
        f p = f p / w q * w q := (div_mul_cancel₀ _ d.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left low kp
    exact (m hx).trans (upper.trans (le_add_of_nonneg_left he.le))
  · refine ⟨0,le_rfl,fun x hx => ?_⟩
    have small : f x < ε := lt_of_not_ge fun H => h ⟨x,hx,H⟩
    simpa [f] using small.le

/-- ana.pde.perron.proof, Step 5. Both exterior sphere profiles vanish
at contact and are strictly positive at every greater distance. -/
theorem profiles {r : ℝ} (hr : 0 < r) (m : ℕ) (hm : 0 < m) :
    Real.log (r/r) = 0 ∧ (r^m)⁻¹ - (r^m)⁻¹ = 0 ∧
    ∀ s : ℝ, r < s → 0 < Real.log (s/r) ∧ 0 < (r^m)⁻¹ - (s^m)⁻¹ := by
  refine ⟨by simp [hr.ne'],sub_self _,fun s hs => ?_⟩
  refine ⟨Real.log_pos ((one_lt_div hr).mpr hs),sub_pos.mpr ?_⟩
  simpa only [one_div] using one_div_lt_one_div_of_lt (pow_pos hr m)
    (pow_lt_pow_left₀ hs hr.le hm.ne')

end Arche.Lessons.Pde.Perron
