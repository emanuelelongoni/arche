import Arche.Lessons.Pde.Sines

open MeasureTheory Real Set Filter
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaEndsBasisTurnedRound2.Pointwise

def mode (n : ℕ) (x : ℝ) := sin (n*π*x)
def coef (f : ℝ → ℝ) (n : ℕ) := ∫ x in (0:ℝ)..1, f x * mode n x
def Everywhere (f : ℝ → ℝ) := ∀ x ∈ Icc (0:ℝ) 1,
  HasSum (fun n : ℕ => 2 * coef f n * mode n x) (f x)

private theorem ibp (f g h : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, HasDerivAt g (h x) x)
    (hc : Continuous h) (h0 : f 0 = 0) (h1 : f 1 = 0) (n : ℕ) :
    (n*π)^2 * coef f n = -coef h n := by
  let a := (n:ℝ)*π
  let C := fun x => cos (a*x)
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have cs : Continuous (mode n) := by unfold mode; fun_prop
  have cc : Continuous C := by unfold C; fun_prop
  have ds (x : ℝ) : HasDerivAt (mode n) (a*C x) x := by
    convert! ((hasDerivAt_id' x).const_mul a).sin using 1
    change a * cos (a*x) = cos (a*x) * (a*1)
    ring
  have dc (x : ℝ) : HasDerivAt C (-a*mode n x) x := by
    convert! ((hasDerivAt_id' x).const_mul a).cos using 1
    change -a * sin (a*x) = -sin (a*x) * (a*1)
    ring
  have e := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := 1) (u' := g) (v' := fun x => -a*mode n x)
    cf.continuousOn cc.continuousOn (fun x _ => hf x) (fun x _ => dc x)
    (cg.intervalIntegrable _ _) ((continuous_const.mul cs).intervalIntegrable _ _)
  have e' := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := 1) (u' := h) (v' := fun x => a*C x)
    cg.continuousOn cs.continuousOn (fun x _ => hg x) (fun x _ => ds x)
    (hc.intervalIntegrable _ _) ((continuous_const.mul cc).intervalIntegrable _ _)
  simp only [h0,h1, zero_mul, sub_zero, zero_sub, mul_left_comm (f _) (-a),
    intervalIntegral.integral_const_mul] at e
  simp only [show mode n 0 = 0 by simp [mode], show mode n 1 = 0 by simp [mode],
    mul_zero, sub_zero, zero_sub, mul_left_comm (g _) a, intervalIntegral.integral_const_mul] at e'
  change a^2 * coef f n = _
  unfold coef
  linear_combination e' - a*e


private theorem ortho (m n : ℕ) (hn : 1 ≤ n) :
    coef (mode m) n = if m = n then 1/2 else 0 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  split
  · rename_i he
    subst m
    unfold coef mode
    simp_rw [← sq]
    rw [intervalIntegral.integral_comp_mul_left (fun t => sin t ^ 2) (by positivity : (n:ℝ)*π ≠ 0),
      integral_sin_sq,smul_eq_mul]
    simp
    field_simp
  · rename_i he
    let a := m*π
    have hd (x : ℝ) : HasDerivAt (mode m) (a*cos (a*x)) x := by
      convert! ((hasDerivAt_id' x).const_mul a).sin using 1
      change a * cos (a*x) = cos (a*x) * (a*1)
      ring
    have hd' (x : ℝ) : HasDerivAt (fun y => a*cos (a*y)) (-(a^2)*mode m x) x := by
      convert! (((hasDerivAt_id' x).const_mul a).cos.const_mul a) using 1
      change -(a^2)*sin (a*x) = a * (-sin (a*x) * (a*1))
      ring
    have hh := ibp (mode m) _ (fun x => -(a^2)*mode m x) hd hd' (by unfold mode; fun_prop)
      (by simp [mode]) (by simp [mode]) n
    unfold coef at *
    simp only [mul_assoc,intervalIntegral.integral_const_mul] at hh
    have hne : ((n:ℝ)*π)^2 ≠ a^2 := by
      have hmn : (n:ℝ) ≠ m := by exact_mod_cast Ne.symm he
      unfold a; rw [mul_pow,mul_pow]
      exact ne_of_apply_ne (· / π^2) (by
        field_simp
        intro eq
        apply hmn
        exact (sq_eq_sq₀ hn'.le (by positivity)).mp eq)
    apply (mul_left_cancel₀ (sub_ne_zero.mpr hne))
    linarith

private theorem majorant (f g h : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, HasDerivAt g (h x) x)
    (hc : Continuous h) (h0 : f 0 = 0) (h1 : f 1 = 0) :
    Summable (fun n => |2 * coef f n|) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0:ℝ) 1) hc.continuousOn
  have hm : Summable (fun n : ℕ => (2*M/π^2) * (1 / (n:ℝ)^2)) :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left _
  apply Summable.of_norm_bounded hm
  intro n
  have hle : |coef h n| ≤ M := by
    have hh : ∀ x ∈ uIoc (0:ℝ) 1, ‖h x * mode n x‖ ≤ M := by
      intro x hx
      rw [norm_mul]
      rw [uIoc_of_le zero_le_one] at hx
      exact (mul_le_of_le_one_right (norm_nonneg _) (abs_sin_le_one _)).trans
        (hM x (Ioc_subset_Icc_self hx))
    simpa [Real.norm_eq_abs,coef] using intervalIntegral.norm_integral_le_of_norm_le_const hh
  by_cases hn : n = 0
  · simp [hn,coef,mode]
  have hne : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hb : ((n:ℝ)*π)^2 * |coef f n| ≤ M := by
    rw [← abs_of_nonneg (sq_nonneg ((n:ℝ)*π)), ← abs_mul, ibp f g h hf hg hc h0 h1 n,abs_neg]
    exact hle
  rw [Real.norm_eq_abs, abs_abs, abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  field_simp
  nlinarith

