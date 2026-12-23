import Mathlib

namespace Arche.Lessons.Transcendence.EIntegral
open Polynomial Real
noncomputable section

-- Reflect the variable so that summing derivatives gives alternating signs.
private def g (n : ℕ) : ℤ[X] := (-X)^n * (1+X)^n
private def integrand (n : ℕ) (x : ℝ) :=
  x^n * (1-x)^n / (n.factorial : ℝ) * exp x

private lemma endpoint (n : ℕ) (r : ℤ) (hr : r = 0 ∨ r = -1) :
    ∃ z : ℤ, (sumIDeriv ((g n).map (Int.castRingHom ℝ))).eval (r : ℝ) /
      (n.factorial : ℝ) = z := by
  obtain ⟨q,_,hq⟩ := eval_sumIDeriv_of_pos (g n) (Nat.succ_pos n)
  have hd : (X - C r)^n ∣ g n := by
    rcases hr with rfl|rfl
    · refine ⟨(-1)^n * (1+X)^n, ?_⟩
      rw [g, map_zero, sub_zero, neg_pow]; ring
    · refine ⟨(-X)^n, ?_⟩
      simp [g, sub_neg_eq_add, add_comm, mul_comm]
  obtain ⟨u,hu⟩ := hd
  refine ⟨u.eval r + (n+1 : ℤ) * q.eval r, ?_⟩
  rw [sumIDeriv_map, eval_intCast_map, Int.cast_id, hq r hu]
  simp only [Nat.succ_sub_one, nsmul_eq_mul, Nat.factorial_succ, Int.coe_castRingHom]
  push_cast
  field_simp

private lemma combination (n : ℕ) :
    ∃ a b : ℤ, (∫ x in (0 : ℝ)..1, integrand n x) = a * exp 1 + b := by
  let p := (g n).map (Int.castRingHom ℝ)
  let F (x : ℝ) := (sumIDeriv p).eval (-x) / (n.factorial : ℝ)
  have der (x : ℝ) : HasDerivAt (fun y => F y * exp y) (integrand n x) x := by
    have d := ((sumIDeriv p).hasDerivAt (-x)).comp x (hasDerivAt_id' x).fun_neg
    convert! (d.div_const (n.factorial : ℝ)).mul (Real.hasDerivAt_exp x) using 1
    have eq := congrArg (eval (-x)) (sumIDeriv_eq_self_add p)
    rw [eval_add] at eq
    have val : p.eval (-x) = x^n * (1-x)^n := by simp [p,g,sub_eq_add_neg]
    rw [val] at eq
    simp only [Function.comp_apply, integrand]
    rw [eq]
    ring
  obtain ⟨a,ha⟩ := endpoint n (-1) (.inr rfl)
  obtain ⟨b,hb⟩ := endpoint n 0 (.inl rfl)
  have h1 : F 1 = a := by simpa [F,p] using ha
  have h0 : F 0 = b := by simpa [F,p] using hb
  refine ⟨a,-b,?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => der x)
    (Continuous.intervalIntegrable (by unfold integrand; fun_prop) _ _)]
  simp [h1,h0,sub_eq_add_neg]

private lemma size (n : ℕ) :
    0 < (∫ x in (0 : ℝ)..1, integrand n x) ∧
      (∫ x in (0 : ℝ)..1, integrand n x) ≤ exp 1 / n.factorial := by
  have hc : Continuous (integrand n) := by unfold integrand; fun_prop
  constructor
  · apply intervalIntegral.integral_pos zero_lt_one hc.continuousOn
    · intro x hx
      have := hx.1
      have := sub_nonneg.mpr hx.2
      unfold integrand
      positivity
    · refine ⟨1/2, by norm_num, ?_⟩
      unfold integrand
      norm_num
      positivity
  · have h (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
        integrand n x ≤ exp 1 / n.factorial := by
      have hu := pow_le_one₀ hx.1 hx.2 (n := n)
      have hv := pow_le_one₀ (sub_nonneg.mpr hx.2) (sub_le_self 1 hx.1) (n := n)
      unfold integrand
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (mul_le_of_le_one_left (exp_pos x).le
        (mul_le_of_le_one_left (pow_nonneg (sub_nonneg.mpr hx.2) _) hu |>.trans hv)).trans (exp_le_exp.mpr hx.2)
    simpa using intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
      (hc.intervalIntegrable _ _) intervalIntegrable_const h

/-- nt.approx.e.proof-by-an-integral. Clearing the denominator traps an integer in (0,1). -/
theorem irrationalE : Irrational (exp 1) := by
  rintro ⟨r,hr⟩
  have hq : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  rw [Rat.cast_def, div_eq_iff hq.ne'] at hr
  obtain ⟨n,hn⟩ := exists_nat_gt (exp 1 * r.den)
  have hf := hn.trans_le (show (n : ℝ) ≤ n.factorial by exact_mod_cast Nat.self_le_factorial n)
  obtain ⟨a,b,he⟩ := combination n
  obtain ⟨hp,hu⟩ := size n
  have hi : (∫ x in (0 : ℝ)..1, integrand n x) * r.den =
      ((a*r.num + b*r.den : ℤ) : ℝ) := by
    rw [he]; push_cast; rw [hr]; ring
  have hpos := mul_pos hp hq
  have hlt := (mul_le_mul_of_nonneg_right hu hq.le).trans_lt
    (show exp 1 / n.factorial * r.den < 1 by
      rw [div_mul_eq_mul_div, div_lt_one (by positivity)]; exact hf)
  rw [hi] at hpos hlt
  norm_cast at hpos hlt
  omega

end
end Arche.Lessons.Transcendence.EIntegral
