import Mathlib

namespace Arche.Lessons.Astra.ClaimsStraightLine1.Round
noncomputable section
open MeasureTheory

-- Extend the additive function on the half-line by differences, then use
-- continuity to pass from rational to real multiples of 1.
private theorem linear (h : ℝ → ℝ) (hc : Continuous h) (hz : h 0 = 0)
    (ha : ∀ u v, 0 ≤ u → 0 ≤ v → h (u+v) = h u + h v)
    (x : ℝ) (hx : 0 ≤ x) : h x = x * h 1 := by
  let p (x : ℝ) := max x 0
  have hp (x : ℝ) : 0 ≤ p x := le_max_right _ _
  have sub (t : ℝ) : p t - p (-t) = t := by
    unfold p
    rcases le_total t 0 with ht|ht
    · rw [max_eq_right ht, max_eq_left (neg_nonneg.mpr ht)]; ring
    · rw [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht)]; ring
  let g : ℝ →+ ℝ := {
    toFun := fun t => h (p t) - h (p (-t))
    map_zero' := by simp
    map_add' := by
      intro u v
      have e : p (u+v) + (p (-u) + p (-v)) = p (-(u+v)) + (p u + p v) := by
        linarith [sub (u+v), sub u, sub v]
      have he := congrArg h e
      rw [ha _ _ (hp _) (add_nonneg (hp _) (hp _)), ha _ _ (hp _) (hp _),
        ha _ _ (hp _) (add_nonneg (hp _) (hp _)), ha _ _ (hp _) (hp _)] at he
      linarith }
  have cg : Continuous g := by
    change Continuous (fun t => h (p t) - h (p (-t)))
    unfold p
    fun_prop
  have eg (t : ℝ) (ht : 0 ≤ t) : g t = h t := by
    change h (max t 0) - h (max (-t) 0) = h t
    rw [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht), hz, sub_zero]
  simpa only [smul_eq_mul, mul_one, eg x hx, eg 1 zero_le_one] using map_real_smul g cg x 1

theorem certificate (f : ℝ → ℝ) (hc : Continuous f) (hp : ∀ t, 0 < f t)
    (hd : (∫ t, f t) = 1)
    (hr : ∀ x y u v : ℝ, x^2+y^2 = u^2+v^2 → f x * f y = f u * f v) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, f x = f 0 * Real.exp (-c*x^2) := by
  let h (t : ℝ) := Real.log (f (Real.sqrt t)) - Real.log (f 0)
  have hc' : Continuous h := by
    unfold h
    exact ((hc.comp Real.continuous_sqrt).log (fun t => (hp _).ne')).sub continuous_const
  have hz : h 0 = 0 := by simp [h]
  have hsum (x y : ℝ) :
      h (x^2 + y^2) = Real.log (f x) - Real.log (f 0) + (Real.log (f y) - Real.log (f 0)) := by
    have e := hr x y (Real.sqrt (x^2 + y^2)) 0 (by rw [Real.sq_sqrt (by positivity)]; ring)
    have he := congrArg Real.log e
    rw [Real.log_mul (hp _).ne' (hp _).ne', Real.log_mul (hp _).ne' (hp _).ne'] at he
    unfold h
    linarith
  have ha (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) : h (u+v) = h u + h v := by
    simpa only [Real.sq_sqrt hu, Real.sq_sqrt hv] using hsum (Real.sqrt u) (Real.sqrt v)
  have formula (x : ℝ) : f x = f 0 * Real.exp (-(-h 1)*x^2) := by
    have he := hsum x 0
    rw [zero_pow (by decide : 2 ≠ 0), add_zero, linear h hc' hz ha _ (sq_nonneg x)] at he
    apply Real.log_injOn_pos (hp _) (mul_pos (hp _) (Real.exp_pos _))
    change Real.log (f x) = Real.log (f 0 * Real.exp (-(-h 1)*x^2))
    rw [Real.log_mul (hp _).ne' (Real.exp_pos _).ne', Real.log_exp]
    linarith
  refine ⟨-h 1, ?_, formula⟩
  by_contra! hbad
  have hi : Integrable f := by
    by_contra hi
    rw [integral_undef hi] at hd
    norm_num at hd
  have hconst : Integrable (fun _ : ℝ => f 0) := by
    apply hi.mono' (by fun_prop)
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_pos (hp 0), formula x]
    exact le_mul_of_one_le_right (hp _).le (Real.one_le_exp_iff.mpr
      (mul_nonneg (neg_nonneg.mpr hbad) (sq_nonneg x)))
  have hfin := (integrable_const_iff_isFiniteMeasure (hp 0).ne').mp hconst
  exact (measure_ne_top (volume : Measure ℝ) Set.univ) Real.volume_univ

end
end Arche.Lessons.Astra.ClaimsStraightLine1.Round
