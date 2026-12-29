import Mathlib

set_option autoImplicit false
open Complex Function Finset
open scoped Real ContDiff
noncomputable section

namespace Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate2.Blast

def rule (h : ℝ) (v : ℝ → ℝ) (x : ℝ) := v x + (v (x+h) - v (x-h))/4

def h (n : ℕ) : ℝ := 2*π/(4*n)
private def wave (m : ℕ) (x : ℝ) : ℂ := exp (↑((m:ℝ)*x) * I)
private def coeff (n m : ℕ) (v : ℝ → ℂ) :=
  ∑ j ∈ range (4*n), v (j*h n) * wave m (j*h n)

private lemma norm_wave (m : ℕ) (x : ℝ) : ‖wave m x‖ = 1 := by rw [wave, norm_exp_mul_I]; simp
private lemma wave_add (m : ℕ) (x y : ℝ) : wave m (x+y) = wave m x * wave m y := by
  simp [wave, mul_add, add_mul, exp_add]
private lemma period (m : ℕ) : Periodic (wave m) (2*π) := by
  intro x
  rw [wave_add]
  have hw : wave m (2*π) = 1 := by
    unfold wave
    push_cast
    rw [mul_assoc, exp_nat_mul_two_pi_mul_I]
  rw [hw,mul_one]

private lemma shift (n m : ℕ) (hn : 0 < n) (v : ℝ → ℂ) (hv : Periodic v (2*π)) :
    coeff n m (fun x => v (x+h n)) * wave m (h n) = coeff n m v := by
  let f (j : ℕ) := v (j*h n) * wave m (j*h n)
  have he : f (4*n) = f 0 := by
    have hh : ((4*n : ℕ) : ℝ)*h n = 2*π := by unfold h; push_cast; field_simp
    simp only [f, hh, Nat.cast_zero, zero_mul]
    simpa using (hv.mul (period m)) 0
  have hh : ∑ j ∈ range (4*n), f (j+1) = ∑ j ∈ range (4*n), f j := by
    have hh := sum_range_succ' f (4*n)
    rw [sum_range_succ, he] at hh
    exact (add_right_cancel hh).symm
  unfold coeff
  rw [sum_mul]
  refine Eq.trans ?_ hh
  apply sum_congr rfl
  intro j _
  simp [f, add_mul, wave_add, mul_assoc]

private lemma empty (n m : ℕ) (hm : 0 < m) (hmn : m ≤ n) :
    coeff n m (fun _ => 1) = 0 := by
  have hn := hm.trans_le hmn
  have ht : 0 < (m:ℝ)*h n := by unfold h; positivity
  have hu : (m:ℝ)*h n < π := by
    unfold h
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    have hh : (m:ℝ) < 2*n := by exact_mod_cast (show m < 2*n by omega)
    nlinarith [Real.pi_pos]
  have hw : wave m (h n) ≠ 1 := by
    have hp : 0 < (wave m (h n)).im := by rw [wave, exp_ofReal_mul_I_im]; exact Real.sin_pos_of_pos_of_lt_pi ht hu
    intro e
    simp [e] at hp
  have hh := shift n m hn (fun _ => 1) (fun _ => rfl)
  exact (mul_eq_zero.mp (show coeff n m (fun _ => 1) * (wave m (h n) - 1) = 0 by
    rw [mul_sub, mul_one, hh, sub_self])).resolve_right (sub_ne_zero.mpr hw)

/-- Its sampled Fourier coefficients obey a geometric recurrence. -/
private def g (x : ℝ) : ℂ := (1 - 19/20 * wave 1 (-x))⁻¹

private lemma den (x : ℝ) : 0 < (1 - 19/20 * wave 1 (-x)).re := by
  have hh := re_le_norm (wave 1 (-x))
  rw [norm_wave] at hh
  rw [show (19/20 : ℂ) = ↑(19/20 : ℝ) by push_cast; rfl, sub_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  linarith

private lemma dn (x : ℝ) : (1 - 19/20 * wave 1 (-x)) ≠ 0 := by
  intro he
  have hh := den x
  simp [he] at hh

private lemma gp : Periodic g (2*π) := by
  intro x
  simp only [g, neg_add, ← sub_eq_add_neg, (period 1).sub_eq]

private lemma gc : ContDiff ℝ ∞ g := by
  apply ContDiff.inv
  · have hc : ContDiff ℝ ∞ (fun x : ℝ => ↑((1:ℕ) * (-x)) : ℝ → ℂ) := ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => (1:ℕ)*(-x)))
    unfold wave; fun_prop
  · exact dn

private lemma recCoeff (n m : ℕ) (hm : m ≤ n) :
    coeff n m g = (19/20 : ℂ)^m * coeff n 0 g := by
  induction m with
  | zero => simp
  | succ m ih =>
    have step (x : ℝ) : g x * wave (m+1) x = 1 * wave (m+1) x + 19/20 * (g x * wave m x) := by
      have hh : wave 1 (-x) * wave (m+1) x = wave m x := by
        unfold wave
        rw [← exp_add]
        congr 1
        push_cast
        ring
      rw [← hh]
      have he : g x * (1 - 19/20 * wave 1 (-x)) = 1 := inv_mul_cancel₀ (dn x)
      linear_combination wave (m+1) x * he
    calc
      _ = coeff n (m+1) (fun _ => 1) + 19/20 * coeff n m g := by
        simp only [coeff, step, sum_add_distrib, mul_sum]
      _ = _ := by rw [empty n (m+1) (by omega) hm, zero_add, ih (by omega), pow_succ]; ring

private def V (n k : ℕ) (x : ℝ) : ℂ :=
  ↑((rule (h n))^[k] (fun x => (g x).re) x) + ↑((rule (h n))^[k] (fun x => (g x).im) x) * I

private lemma v0 (n : ℕ) : V n 0 = g := by funext x; simp [V]
private lemma vs (n k : ℕ) (x : ℝ) :
    V n (k+1) x = V n k x + (V n k (x+h n) - V n k (x-h n))/4 := by
  simp only [V, iterate_succ_apply', rule]
  push_cast
  ring

private lemma vp (n k : ℕ) : Periodic (V n k) (2*π) := by
  induction k with
  | zero => rw [v0]; exact gp
  | succ k ih =>
    intro x
    rw [vs, vs, add_right_comm x (2*π) (h n), add_sub_right_comm x (2*π) (h n),
      ih, ih, ih]

private lemma coeffV (n : ℕ) (hn : 0 < n) (k : ℕ) :
    coeff n n (V n k) = (1-I/2)^k * coeff n n g := by
  induction k with
  | zero => simp [v0]
  | succ k ih =>
    have w : wave n (h n) = I := by
      have hh : (n:ℝ)*h n = π/2 := by unfold h; field_simp; norm_num
      rw [wave,hh,ofReal_div,ofReal_ofNat,exp_pi_div_two_mul_I]
    have plus := shift n n hn _ (vp n k)
    rw [w] at plus
    have minus := shift n n hn (fun x => V n k (x-h n)) (by
      intro x
      dsimp; rw [add_sub_right_comm, vp n k])
    simp only [add_sub_cancel_right, w] at minus
    have eq : coeff n n (V n (k+1)) = coeff n n (V n k) +
        (coeff n n (fun x => V n k (x+h n)) - coeff n n (fun x => V n k (x-h n)))/4 := by
      simp only [coeff, vs, add_mul, div_mul_eq_mul_div, sub_mul, sum_add_distrib,
        sum_sub_distrib, ← Finset.sum_div]
    rw [eq, ← minus, pow_succ', mul_assoc, ← ih]
    linear_combination (-I/4) * plus + (coeff n n (fun x => V n k (x+h n))/4) * I_sq

private lemma first : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, (4*n : ℝ)*c ≤ ‖coeff n 0 g‖ := by
  have hc := gp.compact_of_continuous (by positivity) gc.continuous
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := hc.exists_isMinOn (Set.range_nonempty g) continuous_re.continuousOn
  refine ⟨(g x).re, ?_, ?_⟩
  · rw [g, inv_re]
    exact div_pos (den x) (normSq_pos.mpr (dn x))
  intro n
  apply le_trans _ (re_le_norm _)
  have he : (coeff n 0 g).re = ∑ j ∈ range (4*n), (g (j*h n)).re := by
    simp [coeff, wave, re_sum]
  rw [he]
  simpa using sum_le_sum (s := range (4*n))
    (f := fun _ => (g x).re) (g := fun j : ℕ => (g (j*h n)).re)
    (fun j _ => hx (Set.mem_range_self _))

/-- The multiplier beats the decay of the initial coefficient at frequency n. -/
private lemma amp : 1 < ‖(1-I/2) * (19/20 : ℂ)‖ := by
  have hh : ‖(1-I/2) * (19/20 : ℂ)‖^2 = 1805/1600 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    norm_num [div_re, div_im, normSq_apply]
  nlinarith [norm_nonneg ((1-I/2) * (19/20 : ℂ))]

private lemma blow (B : ℝ) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ ∃ j : ℕ, j < 4*n ∧ B < ‖V n n (j*h n)‖ := by
  obtain ⟨c,hc,hc'⟩ := first
  obtain ⟨n,hN,hB⟩ := ((Filter.eventually_gt_atTop N).and
    ((tendsto_pow_atTop_atTop_of_one_lt amp).eventually (Filter.eventually_gt_atTop (B/c)))).exists
  have hn : 0 < n := by omega
  refine ⟨n,hN,?_⟩
  by_contra! hsmall
  have hb : ‖coeff n n (V n n)‖ ≤ (4*n : ℝ) * B := by
    refine (norm_sum_le _ _).trans ?_
    have e : (4*n : ℝ) * B = ∑ _j ∈ range (4*n), B := by simp
    rw [e]
    apply sum_le_sum
    intro j hj
    rw [norm_mul, norm_wave, mul_one]
    exact hsmall j (mem_range.mp hj)
  rw [coeffV _ hn, recCoeff n n le_rfl, ← mul_assoc, ← mul_pow, norm_mul, norm_pow] at hb
  have hl := lt_of_lt_of_le ((div_lt_iff₀ hc).mp hB) le_rfl
  have he := mul_le_mul_of_nonneg_left (hc' n) (pow_nonneg (norm_nonneg ((1-I/2) * (19/20 : ℂ))) n)
  exact (not_lt_of_ge (he.trans hb)) (by
    rw [mul_left_comm]
    exact mul_lt_mul_of_pos_left hl (by positivity))

private lemma bounded (f : ℝ → ℝ) (hp : Periodic f (2*π)) (hc : Continuous f) :
    ∃ C : ℝ, ∀ x, |f x| ≤ C := by
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp (hp.isBounded_of_continuous (by positivity) hc)
  exact ⟨C, fun x => by simpa using hC (f x) (Set.mem_range_self x)⟩

private lemma dp {f : ℝ → ℝ} (hf : Periodic f (2*π)) : Periodic (deriv f) (2*π) := by
  intro x
  rw [← deriv_comp_add_const, show (fun x => f (x+2*π)) = f from funext hf]

/-- After n steps of length h/2, the displacement is −π/4. The witness is
a sampled grid point within one period of a single smooth profile. -/
theorem sampled : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ Periodic f (2*π) ∧
    (∃ M, ∀ x, |deriv (deriv f) x| ≤ M) ∧ ∀ B : ℝ, ∀ N : ℕ, ∃ n : ℕ, N < n ∧
      ∃ j : ℕ, j < 4*n ∧ B < |(rule (h n))^[n] f (j*h n) - f (j*h n + π/4)| := by
  by_contra hno
  have est (f : ℝ → ℝ) (hc : ContDiff ℝ ∞ f) (hp : Periodic f (2*π)) :
      ∃ B : ℝ, ∃ N : ℕ, ∀ n : ℕ, N < n → ∀ j : ℕ, j < 4*n → |(rule (h n))^[n] f (j*h n)| ≤ B := by
    have d := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hc).2).2
    have he := bounded _ (dp (dp hp)) d.continuous
    have hh : ¬ ∀ B : ℝ, ∀ N : ℕ, ∃ n : ℕ, N < n ∧
        ∃ j : ℕ, j < 4*n ∧ B < |(rule (h n))^[n] f (j*h n) - f (j*h n + π/4)| :=
      fun h1 => hno ⟨f,hc,hp,he,h1⟩
    push Not at hh
    obtain ⟨B,N,hB⟩ := hh
    obtain ⟨C,hC⟩ := bounded _ hp hc.continuous
    refine ⟨B+C,N,fun n hn j hj => ?_⟩
    have hb := (abs_sub_abs_le_abs_sub _ _).trans (hB n hn j hj)
    linarith [hC (j*h n+π/4)]
  obtain ⟨B,N,b⟩ := est (fun x => (g x).re) (reCLM.contDiff.comp gc) (fun x => congrArg re (gp x))
  obtain ⟨C,M,c⟩ := est (fun x => (g x).im) (imCLM.contDiff.comp gc) (fun x => congrArg im (gp x))
  obtain ⟨n,hn,j,hj,hx⟩ := blow (B+C) (max N M)
  apply (not_le_of_gt hx)
  unfold V
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  exact add_le_add (b n (max_lt_iff.mp hn).1 j hj) (c n (max_lt_iff.mp hn).2 j hj)

theorem certificate : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ Periodic f (2*π) ∧
    (∃ M, ∀ x, |deriv (deriv f) x| ≤ M) ∧ ∀ B : ℝ, ∀ N : ℕ, ∃ n : ℕ, N < n ∧
      ∃ x : ℝ, B < |(rule (2*π / (4*n)))^[n] f x - f (x + π/4)| := by
  obtain ⟨f,hc,hp,hd,hs⟩ := sampled
  refine ⟨f,hc,hp,hd,fun B N => ?_⟩
  obtain ⟨n,hn,j,_,hj⟩ := hs B N
  exact ⟨n,hn,j*h n,hj⟩

end Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate2.Blast
