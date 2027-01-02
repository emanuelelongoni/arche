import Mathlib

open Real MeasureTheory Set Filter Topology Finset
noncomputable section
namespace Arche.Lessons.Astra.ClaimsExchange1.Dice

def moment (k : ℕ) (x : ℝ) := ∑' n : ℕ, (n:ℝ)^k * x^n

private lemma powerSum (k : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (1/4:ℝ) (3/4)) :
    Summable fun n : ℕ => (n:ℝ)^k * x^n := by
  apply summable_pow_mul_geometric_of_norm_lt_one
  rw [Real.norm_eq_abs, abs_of_pos (by linarith [hx.1] : 0 < x)]
  linarith [hx.2]

private lemma slope (k : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (1/4:ℝ) (3/4)) :
    HasDerivAt (moment k) (moment (k+1) x / x) x := by
  unfold moment
  rw [← tsum_div_const]
  have cap := (summable_pow_mul_geometric_of_norm_lt_one (k+1)
    (show ‖(3/4:ℝ)‖ < 1 by norm_num)).mul_right 4
  apply hasDerivAt_tsum_of_isPreconnected
    (g := fun n : ℕ => fun y : ℝ => (n:ℝ)^k * y^n)
    (g' := fun n : ℕ => fun y : ℝ => (n:ℝ)^(k+1) * y^n / y)
    cap isOpen_Ioo isPreconnected_Ioo _ _ hx (powerSum k hx) hx
  · intro n y hy
    have hp : 0 < y := by linarith [hy.1]
    convert (hasDerivAt_pow n y).const_mul ((n:ℝ)^k) using 1
    cases n with
    | zero => simp
    | succ n => simp only [Nat.add_sub_cancel, pow_succ]; field_simp
  · intro n y hy
    have hp : 0 < y := by linarith [hy.1]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_mul_inv]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hy.2.le n)
      (by positivity)) ((inv_le_iff_one_le_mul₀ hp).2 (by linarith [hy.1])) (by positivity) (by positivity)

private lemma first {x : ℝ} (hx : x ∈ Set.Ioo (1/4:ℝ) (3/4)) :
    moment 1 x = x / (1-x)^2 := by
  have h : moment 0 =ᶠ[𝓝 x] fun y => (1-y)⁻¹ := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    simpa [moment] using (hasSum_geometric_of_lt_one (show 0 ≤ y by linarith [hy.1])
      (by linarith [hy.2])).tsum_eq
  have d := ((slope 0 hx).congr_of_eventuallyEq h.symm).unique
    (((hasDerivAt_id' x).const_sub 1).inv (by dsimp; linarith [hx.2]))
  have hp : 0 < x := by linarith [hx.1]
  simp at d
  rw [div_eq_iff hp.ne'] at d
  rw [d]
  ring

theorem certificate :
    HasSum (fun n : ℕ => (n:ℝ) / 2^n) 2 ∧
    HasSum (fun n : ℕ => (n:ℝ)^2 / 2^n) 6 := by
  have hx : (1/2:ℝ) ∈ Set.Ioo (1/4:ℝ) (3/4) := by norm_num
  have h : moment 1 =ᶠ[𝓝 (1/2:ℝ)] fun y => y / (1-y)^2 :=
    by filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using first hy
  have d := ((slope 1 hx).congr_of_eventuallyEq h.symm).unique
    ((hasDerivAt_id' (1/2:ℝ)).div (((hasDerivAt_id' (1/2:ℝ)).const_sub 1).pow 2) (by norm_num [Pi.pow_apply]))
  norm_num [Pi.pow_apply] at d
  have m : moment 2 (1/2) = 6 := by linarith
  have a : moment 1 (1/2) = 2 := by rw [first hx]; norm_num
  have aux (k : ℕ) : HasSum (fun n : ℕ => (n:ℝ)^k / 2^n) (moment k (1/2)) := by
    simpa only [moment, div_eq_mul_inv, one_mul, inv_pow] using (powerSum k hx).hasSum
  exact ⟨by simpa only [a, pow_one] using aux 1, by simpa only [m] using aux 2⟩

end Arche.Lessons.Astra.ClaimsExchange1.Dice
