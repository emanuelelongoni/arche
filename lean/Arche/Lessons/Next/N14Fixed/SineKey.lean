import Arche.Lessons.Next.N14Fixed.Slow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.Tactic

/-! The sine key: the numbers go to zero like `√(3 / n)`. -/

namespace Arche.Lessons.Next.N14Fixed.SineKey

open Filter Topology Set Real

/-- The start `-x` gives the opposite numbers. -/
theorem iterate_neg (x : ℝ) (n : ℕ) : sin^[n] (-x) = -sin^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, sin_neg]

theorem iterate_zero' (n : ℕ) : sin^[n] 0 = 0 := Function.iterate_fixed sin_zero n

/-- For `0 < x ≤ 1` we have `0 < sin x < x`. -/
theorem sin_between {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) : 0 < sin x ∧ sin x < x :=
  ⟨sin_pos_of_pos_of_le_one hx.1 hx.2, sin_lt hx.1⟩

/-- Step 1. If the first number is not zero, then up to the sign it lies in `(0, 1]`. -/
theorem reduce {x : ℝ} (h : sin x ≠ 0) :
    |sin x| ∈ Ioc (0 : ℝ) 1 ∧ ∀ n, |sin^[n + 1] x| = |sin^[n] (|sin x|)| := by
  refine ⟨⟨abs_pos.2 h, abs_sin_le_one x⟩, fun n => ?_⟩
  rw [Function.iterate_succ_apply]
  rcases abs_choice (sin x) with h1 | h1 <;> rw [h1]
  rw [iterate_neg, abs_neg]

/-- Step 2, for a start in `(0, 1]`. -/
theorem falls {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    (∀ n, sin^[n] x ∈ Ioc (0 : ℝ) 1) ∧ Tendsto (fun n : ℕ => sin^[n] x) atTop (𝓝 0) :=
  Slow.falls (f := sin) (x := fun n => sin^[n] x) (fun _ => sin_between)
    continuous_sin.continuousOn hx fun _ => Function.iterate_succ_apply' _ _ _

/-- Step 3, the number `c`: the sine loses a sixth of the cube. -/
theorem sixth : Tendsto (fun x : ℝ => (x - sin x) / x ^ ((2 : ℝ) + 1)) (𝓝[>] 0) (𝓝 (1 / 6)) := by
  have h1 : Tendsto (fun x : ℝ => 1 / 6 - x ^ 2 / 120) (𝓝[>] 0) (𝓝 (1 / 6)) := by
    have : Continuous fun x : ℝ => 1 / 6 - x ^ 2 / 120 := by fun_prop
    have h := this.tendsto 0
    norm_num at h
    exact (h.mono_left nhdsWithin_le_nhds).congr' (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [self_mem_nhdsWithin] with x hx <;>
    (have hx : (0 : ℝ) < x := hx
     have h3 : 0 < x ^ 3 := pow_pos hx 3
     rw [show (2 : ℝ) + 1 = (3 : ℕ) by norm_num, rpow_natCast])
  · rw [le_div_iff₀ h3]
    have := sin_lt_sub_cube_add_pow_five hx
    nlinarith
  · rw [div_le_iff₀ h3]
    have := sin_gt_sub_cube hx
    linarith

/-- Step 3, for a start in `(0, 1]`, by `top.fixed.slow` (b) with `q = 2` and `c = 1 / 6`. -/
theorem rate {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => √n * sin^[n] x) atTop (𝓝 √3) := by
  obtain ⟨hmem, hlim⟩ := falls hx
  have h := Slow.rate (x := fun n => sin^[n] x) (by norm_num : (0 : ℝ) < 1 / 6) two_pos sixth
    hmem (fun n => Function.iterate_succ_apply' _ _ _) hlim
  have h3 : 1 / ((2 : ℝ) * (1 / 6)) ^ ((1 : ℝ) / 2) = √3 := by
    rw [← sqrt_eq_rpow, show (2 : ℝ) * (1 / 6) = 3⁻¹ by norm_num, sqrt_inv, one_div, inv_inv]
  rw [h3] at h
  simpa only [← sqrt_eq_rpow] using h

/-- If `x` is a multiple of `π`, one press is enough. -/
theorem multiple {x : ℝ} (h : sin x = 0) {n : ℕ} (hn : 1 ≤ n) : sin^[n] x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Function.iterate_succ_apply, h, iterate_zero']

/-- Part (a). -/
theorem part_a (x : ℝ) : Tendsto (fun n : ℕ => sin^[n] x) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  by_cases h : sin x = 0
  · exact tendsto_const_nhds.congr fun n => (multiple h (Nat.le_add_left 1 n)).symm
  · obtain ⟨h1, h2⟩ := reduce h
    refine squeeze_zero_norm (fun n => ?_) (falls h1).2
    rw [Real.norm_eq_abs, h2, abs_of_pos ((falls h1).1 n).1]

/-- Part (b). Beginning one step later does not change the limit. -/
theorem part_b {x : ℝ} (h : sin x ≠ 0) :
    Tendsto (fun n : ℕ => √n * |sin^[n] x|) atTop (𝓝 √3) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  obtain ⟨h1, h2⟩ := reduce h
  -- `√(n + 1) / √n → 1`
  have hq : Tendsto (fun n : ℕ => √(1 + 1 / (n : ℝ))) atTop (𝓝 1) := by
    have h3 := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
    simpa using h3.sqrt
  have h4 := hq.mul (rate h1)
  rw [one_mul] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [h2, abs_of_pos ((falls h1).1 n).1, ← mul_assoc, ← sqrt_mul (by positivity)]
  congr 2
  push_cast
  field_simp

/-- All numbers are different from `0`, if the start is no multiple of `π`. -/
theorem ne_zero {x : ℝ} (h : sin x ≠ 0) (n : ℕ) : sin^[n] x ≠ 0 := by
  cases n with
  | zero => rintro rfl; exact h sin_zero
  | succ n =>
    obtain ⟨h1, h2⟩ := reduce h
    rw [← abs_pos, h2]
    exact abs_pos.2 ((falls h1).1 n).1.ne'

/-- The absolute values never increase. -/
theorem antitone_abs (x : ℝ) : Antitone fun n : ℕ => |sin^[n] x| :=
  antitone_nat_of_succ_le fun n => by
    rw [Function.iterate_succ_apply']; exact abs_sin_le_abs

/-- The number of presses until `|x_n| < η`. -/
noncomputable def presses (x η : ℝ) : ℕ := sInf {n : ℕ | |sin^[n] x| < η}

/-- From this press on, and not before, the number is smaller than `η`. -/
theorem presses_le_iff (x : ℝ) {η : ℝ} (hη : 0 < η) (n : ℕ) :
    presses x η ≤ n ↔ |sin^[n] x| < η := by
  have hne : {n : ℕ | |sin^[n] x| < η}.Nonempty := by
    have h := (part_a x).abs
    rw [abs_zero] at h
    exact (h.eventually (gt_mem_nhds hη)).exists
  exact ⟨fun h => (antitone_abs x h).trans_lt (Nat.sInf_mem hne), fun h => Nat.sInf_le h⟩

/-- Step 4. The number of presses divided by `3 / η²` tends to `1` for `η → 0`. -/
theorem part_c {x : ℝ} (h : sin x ≠ 0) :
    Tendsto (fun η : ℝ => presses x η / (3 / η ^ 2)) (𝓝[>] 0) (𝓝 1) := by
  -- the number of presses grows beyond every bound
  have hN : Tendsto (presses x) (𝓝[>] 0) atTop := by
    refine tendsto_atTop.2 fun M => ?_
    filter_upwards [Ioo_mem_nhdsGT (abs_pos.2 (ne_zero h M))] with η hη
    by_contra hlt
    exact absurd ((presses_le_iff x hη.1 M).1 (not_le.1 hlt).le) (not_lt.2 hη.2.le)
  -- `n x_n ^ 2 → 3`
  have h3 : Tendsto (fun n : ℕ => (n : ℝ) * |sin^[n] x| ^ 2) atTop (𝓝 3) := by
    have := (part_b h).pow 2
    rw [sq_sqrt (by norm_num)] at this
    exact this.congr fun n => by rw [mul_pow, sq_sqrt n.cast_nonneg]
  have hlow := h3.comp hN
  have hup := h3.comp ((tendsto_sub_atTop_nat 1).comp hN)
  have hη2 : Tendsto (fun η : ℝ => η ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have := (continuous_pow 2).tendsto (0 : ℝ)
    rw [zero_pow two_ne_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hup' := hup.add hη2
  rw [add_zero] at hup'
  have hmain : Tendsto (fun η : ℝ => presses x η * η ^ 2) (𝓝[>] 0) (𝓝 3) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with η hη
      have h1 := (presses_le_iff x hη _).1 le_rfl
      simp only [Function.comp]
      gcongr
    · filter_upwards [self_mem_nhdsWithin, hN.eventually_ge_atTop 1] with η hη h1
      have hη : (0 : ℝ) < η := hη
      have h2 : η ≤ |sin^[presses x η - 1] x| := not_lt.1 fun h2 => by
        have := (presses_le_iff x hη _).2 h2
        lia
      simp only [Function.comp]
      have h4 : ((presses x η - 1 : ℕ) : ℝ) * η ^ 2 ≤
          ((presses x η - 1 : ℕ) : ℝ) * |sin^[presses x η - 1] x| ^ 2 := by gcongr
      have h5 : ((presses x η - 1 : ℕ) : ℝ) = presses x η - 1 := by push_cast [h1]; ring
      rw [h5] at h4 ⊢
      linarith
  have := hmain.div_const 3
  rw [div_self three_ne_zero] at this
  exact this.congr fun η => by rw [div_div_eq_mul_div]

/-- `x.top.fixed.sine-key.solution`: (a), (b), and Step 4 for (c). -/
theorem sine_key :
    (∀ x : ℝ, Tendsto (fun n : ℕ => sin^[n] x) atTop (𝓝 0)) ∧
    (∀ x : ℝ, (∀ k : ℤ, x ≠ k * π) →
      Tendsto (fun n : ℕ => √n * |sin^[n] x|) atTop (𝓝 √3)) ∧
    (∀ x η : ℝ, 0 < η → ∀ n, presses x η ≤ n ↔ |sin^[n] x| < η) ∧
    (∀ x : ℝ, (∀ k : ℤ, x ≠ k * π) →
      Tendsto (fun η : ℝ => presses x η / (3 / η ^ 2)) (𝓝[>] 0) (𝓝 1)) ∧
    (3 : ℝ) / (1 / 1000) ^ 2 = 3000000 ∧
    (∀ x : ℝ, (∃ k : ℤ, x = k * π) → ∀ n ≥ 1, sin^[n] x = 0) := by
  have key : ∀ x : ℝ, (∀ k : ℤ, x ≠ k * π) → sin x ≠ 0 := fun x hx h => by
    obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 h
    exact hx k hk.symm
  refine ⟨part_a, fun x hx => part_b (key x hx), fun x η hη n => presses_le_iff x hη n,
    fun x hx => part_c (key x hx), by norm_num, ?_⟩
  rintro _ ⟨k, rfl⟩ n hn
  exact multiple (sin_int_mul_pi k) hn

/-- For the fixed bound `1 / 1000` the number of presses does depend on the start: `1 / 2000` is no
multiple of `π`, and no press at all is needed. So "about three million" is not true for every
start that is no multiple of `π`. -/
theorem small_start : (∀ k : ℤ, (1 / 2000 : ℝ) ≠ k * π) ∧ presses (1 / 2000) (1 / 1000) = 0 := by
  refine ⟨fun k hk => ?_, Nat.le_zero.1 ((presses_le_iff _ (by norm_num) 0).2 ?_)⟩
  · have h1 : sin (1 / 2000) = 0 := by rw [hk]; exact sin_int_mul_pi k
    exact (sin_between ⟨by norm_num, by norm_num⟩).1.ne' h1
  · rw [Function.iterate_zero_apply, abs_of_pos (by norm_num)]; norm_num

end Arche.Lessons.Next.N14Fixed.SineKey
