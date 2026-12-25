import Arche.Developments.OneFuture.Basic

set_option autoImplicit false

namespace Arche.Developments.OneFuture.Claim15

/-!
Certificate for the claim `m15` of `dev.ana.contract.picard.one-future`, stated in
the note "Enough, not necessary" and in the solutions of the last two problems.
-/

open Set Filter Topology Function

/-- The law `(x, v)' = (v, x)`. -/
noncomputable def swap (z : States 2) : States 2 := pair (z 1) (z 0)

/-- The law `(x, v)' = (v, x)` keeps all distances. -/
theorem swap_isometry (p q : States 2) : ‖swap p - swap q‖ = ‖p - q‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [swap, pair, Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  simp
  ring

theorem swap_tame : Tame 1 swap := fun p q => by rw [swap_isometry, one_mul]

/-- The function `(e^t + e^(-t))/2`. -/
noncomputable def c (t : ℝ) : ℝ := (Real.exp t + Real.exp (-t)) / 2

theorem hasDerivAt_c (t : ℝ) : HasDerivAt c ((Real.exp t - Real.exp (-t)) / 2) t := by
  have := ((Real.hasDerivAt_exp t).add (hasDerivAt_neg' t).exp).div_const 2
  exact this.congr_deriv (by ring)

theorem hasDerivAt_deriv_c (t : ℝ) : HasDerivAt (deriv c) (c t) t := by
  have e : deriv c = fun t => (Real.exp t - Real.exp (-t)) / 2 :=
    funext fun t => (hasDerivAt_c t).deriv
  rw [e]
  have := ((Real.hasDerivAt_exp t).sub (hasDerivAt_neg' t).exp).div_const 2
  exact this.congr_deriv (by rw [c]; ring)

/-- The difference of the speeds of the bucket has the sign that brings two films together. -/
theorem sign (a b : ℝ) : -4 * (a - b) * (√a - √b) ≤ 0 := by
  rcases le_total a b with h | h
  · nlinarith [Real.sqrt_le_sqrt h]
  · nlinarith [Real.sqrt_le_sqrt h]

/-- The claim `m15`. -/
theorem certificate :
    -- (a) two films of the bucket: the square of the difference never grows
    (∀ (T : ℝ) (g h : ℝ → ℝ), (∀ t ∈ Icc 0 T, 0 ≤ g t) → (∀ t ∈ Icc 0 T, 0 ≤ h t) →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt g (-2 * √(g t)) (Icc 0 T) t) →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt h (-2 * √(h t)) (Icc 0 T) t) →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => (g s - h s) ^ 2)
          (-4 * (g t - h t) * (√(g t) - √(h t))) (Icc 0 T) t ∧
        -4 * (g t - h t) * (√(g t) - √(h t)) ≤ 0) ∧
      (g 0 = h 0 → ∀ t ∈ Icc 0 T, g t = h t)) ∧
    -- and still the law of the bucket is not tame
    (¬ ∃ L : ℝ, ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → |-2 * √p - -2 * √q| ≤ L * |p - q|) ∧
    -- (b) the tea, with a speed that is wrong by at most `ε`
    (∀ (T ε : ℝ) (x y y' : ℝ → ℝ), (∀ t ∈ Icc 0 T, HasDerivWithinAt x (-x t) (Icc 0 T) t) →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt y (y' t) (Icc 0 T) t) →
      (∀ t ∈ Icc 0 T, |y' t + y t| ≤ ε) → x 0 = y 0 → ∀ t ∈ Icc 0 T, |x t - y t| ≤ ε) ∧
    -- (c) the law `(x, v)' = (v, x)`: for all real times, and from `0` to `T`
    (∀ p q : States 2, ‖swap p - swap q‖ = ‖p - q‖) ∧
    (∀ z : ℝ → States 2, ((∀ t, HasDerivAt z (swap (z t)) t) ∧ z 0 = pair 1 0) ↔
      z = fun t => pair (c t) (deriv c t)) ∧
    (∀ (T : ℝ) (z : ℝ → States 2), (∀ t ∈ Icc 0 T, HasDerivWithinAt z (swap (z t)) (Icc 0 T) t) →
      z 0 = pair 1 0 → ∀ t ∈ Icc 0 T, z t = pair (c t) (deriv c t)) := by
  have film : TrueFilm swap fun t => pair (c t) (deriv c t) := fun t => by
    have := hasDerivAt_pair (hasDerivAt_c t) (hasDerivAt_deriv_c t)
    rw [← (hasDerivAt_c t).deriv] at this
    simpa [swap, pair] using this
  have start : pair (c 0) (deriv c 0) = pair 1 0 := by
    rw [(hasDerivAt_c 0).deriv]; norm_num [c]
  refine ⟨fun T g h _ _ dg dh => ?_, ?_, fun T ε x y y' dx dy hε h0 t ht => ?_, swap_isometry,
    fun z => ⟨fun ⟨hz, z0⟩ => trueFilm_unique swap_tame hz film (z0.trans start.symm), ?_⟩,
    fun T z hz z0 => trueOn_unique swap_tame hz (film.trueOn T) (z0.trans start.symm)⟩
  · have d : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => (g s - h s) ^ 2)
        (-4 * (g t - h t) * (√(g t) - √(h t))) (Icc 0 T) t := fun t ht =>
      (((dg t ht).fun_sub (dh t ht)).fun_pow 2).congr_deriv (by push_cast; ring)
    refine ⟨fun t ht => ⟨d t ht, sign _ _⟩, fun h0 t ht => ?_⟩
    have anti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun t ht => (d t ht).continuousWithinAt)
      (fun t ht => (d t (interior_subset ht)).mono interior_subset) (fun t _ => sign _ _)
    have := anti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
    simp only [h0, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _)))
  · rintro ⟨L, hL⟩
    -- compare `0` with `r²`, where `r = 1/(|L| + 1)`
    have hr : 0 < 1 / (|L| + 1) := by positivity
    have e : 1 / (|L| + 1) * (|L| + 1) = 1 := by field_simp
    set r := 1 / (|L| + 1)
    have := hL (r ^ 2) 0 (by positivity) le_rfl
    rw [Real.sqrt_sq hr.le, Real.sqrt_zero, mul_zero, sub_zero, sub_zero, abs_mul, abs_neg,
      abs_two, abs_of_pos hr, abs_of_pos (by positivity)] at this
    have h1 : 2 ≤ L * r := le_of_mul_le_mul_right (by linarith) hr
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self L) hr.le]
  · -- `e^t (y - x)` has a rate of change of at most `ε e^t`
    have e0 : 0 ≤ ε := (abs_nonneg _).trans (hε t ht)
    have d : ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun s => Real.exp s * (y s - x s))
        (Real.exp s * (y' s + y s)) (Icc 0 T) s := fun s hs =>
      ((Real.hasDerivAt_exp s).hasDerivWithinAt.fun_mul
        ((dy s hs).fun_sub (dx s hs))).congr_deriv (by ring)
    have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := T)
      (f := fun s => Real.exp s * (y s - x s)) (f' := fun s => Real.exp s * (y' s + y s))
      (B := fun s => ε * (Real.exp s - 1)) (B' := fun s => ε * Real.exp s)
      (fun s hs => (d s hs).continuousWithinAt)
      (fun s hs => (d s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs)) (by simp [h0])
      (fun s => ((Real.hasDerivAt_exp s).sub_const 1).const_mul ε)
      (fun s hs => by
        rw [Real.norm_eq_abs, abs_mul, Real.abs_exp, mul_comm]
        exact mul_le_mul_of_nonneg_right (hε s (Ico_subset_Icc_self hs)) (Real.exp_pos s).le) ht
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp, abs_sub_comm] at key
    have p := Real.exp_pos t
    exact le_of_mul_le_mul_left (by linarith) p
  · rintro rfl
    exact ⟨film, start⟩

end Arche.Developments.OneFuture.Claim15
