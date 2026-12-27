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

private theorem expansion (f g h : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, HasDerivAt g (h x) x)
    (hc : Continuous h) (h0 : f 0 = 0) (h1 : f 1 = 0) : Everywhere f := by
  have hs := majorant f g h hf hg hc h0 h1
  let F := fun (n : ℕ) x => 2 * coef f n * mode n x
  let G := fun x => ∑' n, F n x
  have hb (n : ℕ) (x : ℝ) : ‖F n x‖ ≤ |2 * coef f n| := by
    unfold F
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_sin_le_one _)
  have ha (x : ℝ) : HasSum (fun n => F n x) (G x) :=
    (Summable.of_norm_bounded hs (fun n => hb n x)).hasSum
  have cF (n : ℕ) : Continuous (F n) := by unfold F mode; fun_prop
  have cG : Continuous G := continuous_tsum cF hs hb
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have eq (k : ℕ) (hk : 1 ≤ k) : coef G k = coef f k := by
    have hi : HasSum (fun n => ∫ x in (0:ℝ)..1, F n x * mode k x) (coef G k) := by
      refine intervalIntegral.hasSum_integral_of_dominated_convergence
        (F := fun n x => F n x * mode k x) (f := fun x => G x * mode k x)
        (fun n _ => |2 * coef f n|) ?_ ?_ ?_ ?_ ?_
      · intro n; exact ((cF n).mul (by unfold mode; fun_prop)).aestronglyMeasurable
      · intro n; exact ae_of_all _ fun x _ => by
          rw [norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg _) (abs_sin_le_one _)).trans (hb n x)
      · exact ae_of_all _ fun x _ => hs
      · exact intervalIntegrable_const
      · exact ae_of_all _ fun x _ => (ha x).mul_right _
    refine hi.unique ?_
    convert! hasSum_ite_eq k (coef f k) using 1
    ext n
    unfold F
    simp_rw [mul_assoc (2*coef f n),intervalIntegral.integral_const_mul]
    change 2 * coef f n * coef (mode n) k = _
    rw [ortho n k hk]
    split
    · rename_i hnk; rw [hnk]; ring
    · ring
  have he : ∀ x ∈ Icc (0:ℝ) 1, (G-f) x = 0 := by
    apply Arche.Lessons.Pde.Sines.oneVar zero_lt_one (cG.sub cf)
    · simp [G,F,mode,h0]
    · simp [G,F,mode,h1]
    · intro k hk
      have ck : Continuous (mode k) := by unfold mode; fun_prop
      simp only [Pi.sub_apply,div_one, sub_mul]
      erw [intervalIntegral.integral_sub ((cG.mul ck).intervalIntegrable _ _)
        ((cf.mul ck).intervalIntegrable _ _)]
      exact sub_eq_zero.mpr (eq k hk)
  intro x hx
  rw [← sub_eq_zero.mp (show G x - f x = 0 from he x hx)]
  exact ha x

private theorem smooth {f : ℝ → ℝ} (h : ContDiff ℝ 2 f)
    (h0 : f 0 = 0) (h1 : f 1 = 0) : Everywhere f := by
  have h' : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp h).2.2
  exact expansion f (deriv f) (deriv (deriv f))
    (fun x => (h.differentiable (by norm_num) x).hasDerivAt)
    (fun x => (h'.differentiable one_ne_zero x).hasDerivAt) (h'.continuous_deriv le_rfl) h0 h1

private theorem ends {f : ℝ → ℝ} (h : Everywhere f) : f 0 = 0 ∧ f 1 = 0 := by
  constructor
  · simpa [mode] using (h 0 ⟨le_rfl,zero_le_one⟩).tsum_eq.symm
  · simpa [mode] using (h 1 ⟨zero_le_one,le_rfl⟩).tsum_eq.symm

theorem at_every_point :
    ¬ Everywhere (fun _ => 1) ∧ Everywhere (fun x => x*(1-x)) ∧
    ¬ Everywhere (fun x => x) ∧ Everywhere (fun x => sin (π*x)^2) ∧
    ¬ Everywhere (fun x => cos (π*x)) := by
  refine ⟨fun h => ?_,smooth (by fun_prop) (by norm_num) (by norm_num),
    fun h => ?_,smooth (by fun_prop) (by simp) (by simp),fun h => ?_⟩
  · exact one_ne_zero (ends h).1
  · exact one_ne_zero (ends h).2
  · simpa using (ends h).1

end Arche.Lessons.Astra.ClaimsDevAnaEndsBasisTurnedRound2.Pointwise
end
