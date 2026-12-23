import Mathlib

noncomputable section
open Set Filter MeasureTheory Metric Function Topology
namespace Arche.Lessons.Contractions.NonUnique

def speed (x : ℝ) := 3 * (x^2) ^ (1/3 : ℝ)

lemma speed_cube (s : ℝ) : speed (s^3) = 3*s^2 := by
  unfold speed
  rw [← pow_mul, Nat.mul_comm, pow_mul, ← Real.rpow_natCast_mul (sq_nonneg s)]
  norm_num

lemma rest : speed 0 = 0 := by simpa using speed_cube 0

def wait (c t : ℝ) := if t ≤ c then 0 else (t-c)^3

lemma moving (c t : ℝ) : HasDerivAt (fun z => (z-c)^3) (3*(t-c)^2) t := by
  simpa using ((hasDerivAt_id' t).sub_const c).fun_pow 3

lemma delayed (c t : ℝ) : HasDerivAt (wait c) (speed (wait c t)) t := by
  rcases lt_trichotomy t c with h | h | h
  · rw [show wait c t = 0 from ite_eq_left h.le, rest]
    apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with z hz using ite_eq_left (le_of_lt hz)
  · subst t
    rw [show wait c c = 0 from ite_eq_left le_rfl, rest]
    have left : HasDerivWithinAt (wait c) 0 (Iic c) c :=
      (hasDerivAt_const c (0 : ℝ)).hasDerivWithinAt.congr
        (fun _ hz => ite_eq_left hz) (ite_eq_left le_rfl)
    have right : HasDerivWithinAt (wait c) 0 (Ici c) c := by
      have d := moving c c
      simp only [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero] at d
      apply d.hasDerivWithinAt.congr
      · intro z hz
        rcases eq_or_lt_of_le (show c ≤ z from hz) with rfl | hl
        · simp [wait]
        · exact ite_eq_right hl.not_ge
      · simp [wait]
    simpa using left.union right
  · rw [show wait c t = (t-c)^3 from ite_eq_right h.not_ge, speed_cube]
    apply (moving c t).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with z hz using ite_eq_right (not_le.mpr hz)

def solves (x : ℝ → ℝ) :=
  x 0 = 0 ∧ ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt x (speed (x t)) (Icc 0 1) t

/-- ana.contract.false-unique.witness. Both explicit motions and every waiting time. -/
theorem witness : Continuous speed ∧ solves (fun _ => 0) ∧ solves (fun t => t^3) ∧
    ¬ EqOn (fun _ => (0:ℝ)) (fun t => t^3) (Icc 0 1) ∧
    ∀ c ∈ Icc (0:ℝ) 1, solves (wait c) := by
  refine ⟨continuous_const.mul ((Real.continuous_rpow_const (q := 1/3)).comp
    (continuous_id.pow 2)), ⟨rfl, ?_⟩, ⟨by simp, ?_⟩, ?_, ?_⟩
  · intro t _
    rw [rest]
    exact (hasDerivAt_const t (0:ℝ)).hasDerivWithinAt
  · intro t _
    rw [speed_cube]
    simpa using (moving 0 t).hasDerivWithinAt (s := Icc 0 1)
  · intro he
    simpa using he (right_mem_Icc.mpr zero_le_one)
  · exact fun c hc => ⟨ite_eq_left hc.1, fun t _ => (delayed c t).hasDerivWithinAt⟩

lemma slope {s : ℝ} (hs : s ≠ 0) : (speed (s^3) - speed 0) / s^3 = 3/s := by
  rw [speed_cube, rest, sub_zero]
  field_simp

/-- ana.contract.false-unique.witness. Secants through zero are unbounded. -/
theorem steep (L δ : ℝ) (hd : 0 < δ) :
    ∃ x ∈ Ioo (0:ℝ) δ, L < (speed x - speed 0) / x := by
  obtain ⟨s, hs, small⟩ := exists_between (show 0 < min (min δ 1) (1/(|L|+1)) by positivity)
  obtain ⟨⟨sd, so⟩, sl⟩ := (lt_min_iff.mp small).imp_left lt_min_iff.mp
  have ls := (lt_div_iff₀ (by positivity : 0 < |L|+1)).mp sl
  have ls' : L*s < 3 := by nlinarith [mul_le_mul_of_nonneg_right (le_abs_self L) hs.le]
  refine ⟨s^3, ⟨by positivity, (pow_le_of_le_one hs.le so.le (by decide : 3 ≠ 0)).trans_lt sd⟩, ?_⟩
  rw [slope hs.ne',lt_div_iff₀ hs]
  exact ls'

end Arche.Lessons.Contractions.NonUnique
