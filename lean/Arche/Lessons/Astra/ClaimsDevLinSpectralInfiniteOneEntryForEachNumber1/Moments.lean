import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevLinSpectralInfiniteOneEntryForEachNumber1.Moments

open Set MeasureTheory intervalIntegral

private noncomputable def prim (a b c m h s t : ℝ) :=
  (a*(t-m) + (b + s*a/h)*(t-m)^2/2 +
    (c + s*b/h)*(t-m)^3/3 + s*c/h*(t-m)^4/4)/h

private theorem slope (a b c m h s t : ℝ) :
    HasDerivAt (prim a b c m h s)
      ((a + b*(t-m) + c*(t-m)^2) * ((1+s*(t-m)/h)/h)) t := by
  unfold prim
  have d := (hasDerivAt_id' t).sub_const m
  convert ((((d.const_mul a).add (((d.pow 2).const_mul (b+s*a/h)).div_const 2)).add
    (((d.pow 3).const_mul (c+s*b/h)).div_const 3)).add
    (((d.pow 4).const_mul (s*c/h)).div_const 4)).div_const h using 1
  ring

set_option maxHeartbeats 800000 in
private theorem moment (a b c m h : ℝ) (hh : 0 < h) (hl : h ≤ m) (hr : m ≤ 1-h) :
    (∫ t in (0:ℝ)..1, (a+b*(t-m)+c*(t-m)^2) * (max 0 (1-|t-m|/h)/h)) =
      a + c*h^2/6 := by
  let g := fun t : ℝ => (a+b*(t-m)+c*(t-m)^2) * (max 0 (1-|t-m|/h)/h)
  have gc : Continuous g := by unfold g; fun_prop
  have gi := fun u v => gc.intervalIntegrable u v (μ := volume)
  have outside (t : ℝ) (ht : h ≤ |t-m|) : g t = 0 := by
    simp [g, max_eq_left (sub_nonpos.mpr ((one_le_div hh).mpr ht))]
  have vanish (u v : ℝ) (hu : u ≤ v) (hv : ∀ t ∈ Icc u v, h ≤ |t-m|) :
      (∫ t in u..v, g t) = 0 := by
    rw [integral_congr (g := fun _ => (0:ℝ))]
    · simp
    · rw [uIcc_of_le hu]
      exact fun t ht => outside t (hv t ht)
  have side (u v s : ℝ) (hu : u ≤ v)
      (hs : ∀ t ∈ Icc u v, |t-m| ≤ h ∧ s*(t-m) = -|t-m|) :
      (∫ t in u..v, g t) = prim a b c m h s v - prim a b c m h s u := by
    apply integral_eq_sub_of_hasDerivAt _ (gi u v)
    rw [uIcc_of_le hu]
    intro t ht
    obtain ⟨h1,h2⟩ := hs t ht
    have d := slope a b c m h s t
    rw [h2, neg_div, ← sub_eq_add_neg] at d
    unfold g
    rw [max_eq_right (sub_nonneg.mpr ((div_le_one hh).mpr h1))]
    exact d
  change (∫ t in (0:ℝ)..1, g t) = _
  rw [← integral_add_adjacent_intervals (gi 0 (m-h)) (gi _ 1),
      ← integral_add_adjacent_intervals (gi (m-h) m) (gi _ 1),
      ← integral_add_adjacent_intervals (gi m (m+h)) (gi _ 1),
      vanish 0 (m-h) (by linarith) (fun t ht => by linarith [ht.2, neg_le_abs (t-m)]),
      vanish (m+h) 1 (by linarith) (fun t ht => by linarith [ht.1, le_abs_self (t-m)]),
      side (m-h) m 1 (by linarith) (fun t ht => by
        rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]; constructor <;> linarith [ht.1]),
      side m (m+h) (-1) (by linarith) (fun t ht => by
        rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]; constructor <;> linarith [ht.2])]
  unfold prim
  field_simp
  ring

theorem certificate (m h : ℝ) (hh : 0 < h) (hl : h ≤ m) (hr : m ≤ 1-h)
    (f : ℝ → ℝ) (_hn : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ f t)
    (hin : ∀ t ∈ Icc (0:ℝ) 1, |t-m| ≤ h → f t ^ 2 = (1-|t-m|/h)/h)
    (hout : ∀ t ∈ Icc (0:ℝ) 1, h < |t-m| → f t = 0) :
    (∫ t in (0:ℝ)..1, f t ^ 2) = 1 ∧
    (∫ t in (0:ℝ)..1, t * f t ^ 2) = m ∧
    ∀ x : ℝ, (∫ t in (0:ℝ)..1, (t-x)^2 * f t ^ 2) = h^2/6 + (m-x)^2 := by
  have sq (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      f t ^ 2 = max 0 (1-|t-m|/h)/h := by
    rw [uIcc_of_le zero_le_one] at ht
    rcases le_or_gt |t-m| h with he|he
    · rw [hin t ht he, max_eq_right (sub_nonneg.mpr ((div_le_one hh).mpr he))]
    · simp [hout t ht he, max_eq_left (sub_nonpos.mpr ((one_le_div hh).mpr he.le))]
  refine ⟨?_, ?_, fun x => ?_⟩
  · convert moment 1 0 0 m h hh hl hr using 1
    · apply intervalIntegral.integral_congr
      intro t ht
      simp only [sq t ht]; ring
    · ring
  · convert moment m 1 0 m h hh hl hr using 1
    · apply intervalIntegral.integral_congr
      intro t ht
      simp only [sq t ht]; ring
    · ring
  · convert moment ((m-x)^2) (2*(m-x)) 1 m h hh hl hr using 1
    · apply intervalIntegral.integral_congr
      intro t ht
      simp only [sq t ht]; ring
    · ring

end Arche.Lessons.Astra.ClaimsDevLinSpectralInfiniteOneEntryForEachNumber1.Moments
