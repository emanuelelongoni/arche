import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate1.Slope

/-- The secant through the two neighbours gives the exact derivative for degree at most two. -/
theorem m4 (f : Polynomial ℝ) (hf : f.natDegree ≤ 2) (x h : ℝ) (hh : h ≠ 0) :
    (f.eval (x+h) - f.eval (x-h)) / (2*h) = deriv (fun y => f.eval y) x := by
  rw [f.deriv, f.as_sum_range_C_mul_X_pow' (show f.natDegree < 3 by omega)]
  simp [Finset.sum_range_succ, Polynomial.derivative_mul]
  field_simp
  ring

noncomputable def update (r v : ℝ → ℝ) (h x : ℝ) :=
  (1-r x)*v x + r x*v (x-h)

/-- The supremum in the extended reals allows arbitrary data. For bounded-above data
we also state the inequality for the real supremum. The overshoot needs distinct places. -/
theorem m6 (r : ℝ → ℝ) (h : ℝ) :
    ((∀ y, 0 ≤ r y ∧ r y ≤ 1) → ∀ (v : ℝ → ℝ) (x : ℝ),
      update r v h x ≤ max (v x) (v (x-h)) ∧
      (update r v h x : EReal) ≤ ⨆ y, (v y : EReal) ∧
      (BddAbove (Set.range v) → update r v h x ≤ ⨆ y, v y)) ∧
    (h ≠ 0 → ∀ x, 1 < r x → ∃ v : ℝ → ℝ, (∀ y, v y ≤ 0) ∧
      v (x-h) = 0 ∧ 0 < update r v h x) := by
  constructor
  · intro hr v x
    have hu : update r v h x ≤ max (v x) (v (x-h)) := by
      unfold update
      calc
        _ ≤ (1-r x)*max (v x) (v (x-h)) + r x*max (v x) (v (x-h)) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr (hr x).2))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (hr x).1)
        _ = _ := by ring
    refine ⟨hu, ?_, fun hv => hu.trans (max_le (le_ciSup hv x) (le_ciSup hv (x-h)))⟩
    rcases le_max_iff.mp hu with hx | hx
    · exact (EReal.coe_le_coe_iff.mpr hx).trans (le_iSup (fun y => (v y : EReal)) x)
    · exact (EReal.coe_le_coe_iff.mpr hx).trans (le_iSup (fun y => (v y : EReal)) (x-h))
  · intro hh x hx
    have hne : x-h ≠ x := by intro he; exact hh (by linarith)
    refine ⟨fun y => if y = x then -1 else 0, fun y => ?_, by simp [hne], ?_⟩
    · by_cases hy : y = x <;> simp [hy]
    · simp [update, hne]
      linarith

/-- For river speeds from 0 to 3 the longest safe time step is h/3. -/
theorem rapids (h k : ℝ) (hh : 0 < h) (hk : 0 ≤ k) :
    (∀ c : ℝ → ℝ, (∀ y, 0 ≤ c y ∧ c y ≤ 3) → ∀ (v : ℝ → ℝ) (x : ℝ),
      update (fun y => c y*k/h) v h x ≤ max (v x) (v (x-h))) ↔ k ≤ h/3 := by
  constructor
  · intro hs
    by_contra! hbad
    have hr : 1 < 3*k/h := (lt_div_iff₀ hh).mpr (by linarith)
    obtain ⟨v,hv,_,hp⟩ := (m6 (fun _ => 3*k/h) h).2 hh.ne' 0 hr
    exact hp.not_ge ((hs (fun _ => 3) (by intro; norm_num) v 0).trans (max_le (hv _) (hv _)))
  · intro ht c hc v x
    refine ((m6 (fun y => c y*k/h) h).1 ?_ v x).1
    intro y
    exact ⟨div_nonneg (mul_nonneg (hc y).1 hk) hh.le,
      (div_le_iff₀ hh).mpr ((mul_le_mul_of_nonneg_right (hc y).2 hk).trans (by linarith))⟩

end Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate1.Slope
