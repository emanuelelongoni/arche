import Mathlib
import Arche.Lessons.Tauberian.Karamata

open Filter Finset Topology
noncomputable section
namespace Arche.Lessons.Tauberian.Littlewood

open Polynomial Arche.Lessons.Tauberian.Karamata

def W (a : ℕ → ℝ) (p : ℝ[X]) (x : ℝ) := ∑' n, a n * x^n * valP p (x^n)

lemma poly (a : ℕ → ℝ)
    (conv : ∀ x : ℝ, 0 ≤ x → x < 1 → Summable (fun n => a n * x^n))
    (lim : Tendsto (fun x : ℝ => ∑' n, a n * x^n) (𝓝[<] 1) (𝓝 0))
    (p : ℝ[X]) :
    (∀ x : ℝ, 0 < x → x < 1 → Summable (fun n => a n * x^n * valP p (x^n))) ∧
    Tendsto (W a p) (𝓝[<] 1) (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have E : valP (p+q) = fun t => valP p t + valP q t := by ext; simp [valP]
    unfold W
    rw [E]
    constructor
    · intro x l r
      simpa only [mul_add] using (hp.1 x l r).add (hq.1 x l r)
    · apply (show Tendsto (fun x => W a p x + W a q x) _ (𝓝 0) by
        simpa using hp.2.add hq.2).congr'
      filter_upwards [near] with x h
      simp only [W, mul_add, (hp.1 x h.1 h.2).tsum_add (hq.1 x h.1 h.2)]
  | monomial k c =>
    have E : valP (monomial k c) = fun t => c*t^k := by ext; simp [valP, eval_monomial]
    unfold W
    rw [E]
    have eq (x : ℝ) (n : ℕ) : a n*x^n*(c*(x^n)^k) = c*(a n*(x^(k+1))^n) := by
      rw [← pow_mul, ← pow_mul, Nat.add_mul, one_mul, Nat.mul_comm k, pow_add]
      ring
    simp only [eq, tsum_mul_left]
    constructor
    · intro x l r
      exact (conv _ (by positivity) (pow_lt_one₀ l.le r (by omega))).mul_left _
    · simpa only [mul_zero, Function.comp_def] using (lim.comp (powers k)).const_mul c

def leftH (t : ℝ) := -1 / max (1/2) (1-t)
def rightH (t : ℝ) := 1 / max (1/2) t
def step (t : ℝ) : ℝ := if t < 1/2 then 0 else 1

lemma approx {ε : ℝ} (he : 0 < ε) :
    ∃ p q : ℝ[X], J (valP q) < ε ∧
    ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ valP q t ∧
      0 ≤ step t - t * valP p t ∧ step t - t * valP p t ≤ t*(1-t)*valP q t := by
  have pos (t : ℝ) : 0 < max (1/2:ℝ) t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have l : Continuous leftH := by unfold leftH; fun_prop (disch := intro t; exact (pos _).ne')
  have r : Continuous rightH := by unfold rightH; fun_prop (disch := intro t; exact (pos _).ne')
  have ord (t : ℝ) : leftH t ≤ rightH t :=
    le_trans (div_nonpos_of_nonpos_of_nonneg (by norm_num) (pos _).le)
      (div_nonneg zero_le_one (pos _).le)
  obtain ⟨p,q,B,P,Q⟩ := sandwich l r ord (1/2) (ε := ε/2) (by positivity)
  refine ⟨1 + (1-X)*p, q-p, ?_, ?_⟩
  · have E : valP (q-p) = fun t => valP q t - valP p t := by ext; simp [valP]
    rw [E]
    unfold J at *
    rw [intervalIntegral.integral_sub ((cP q).intervalIntegrable _ _)
      ((cP p).intervalIntegrable _ _)]
    linarith
  intro t ht
  have id : step t = t + t*(1-t)*jump leftH rightH (1/2) t := by
    unfold step jump leftH rightH
    split_ifs with h
    · rw [max_eq_right (by linarith : 1/2 ≤ 1-t)]
      have : 0 < 1-t := by linarith
      field_simp
      ring
    · rw [max_eq_right (by linarith : 1/2 ≤ t)]
      have : 0 < t := by linarith
      field_simp
      ring
  obtain ⟨a,b⟩ := B t ht
  have h := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  rw [id]
  simp only [valP, eval_sub, eval_add, eval_mul, eval_one, eval_X] at *
  refine ⟨sub_nonneg.mpr (a.trans b), ?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left a h]
  · linarith only [mul_le_mul_of_nonneg_left b h]


def D (a : ℕ → ℝ) (x : ℝ) := ∑' n, a n * step (x^n)

lemma stepSum (a : ℕ → ℝ) {x : ℝ} (h : 0 < x ∧ x < 1) :
    HasSum (fun n => a n * step (x^n)) (D a x) := by
  apply Summable.hasSum
  obtain ⟨m,hm⟩ := eventually_atTop.1
    ((tendsto_pow_atTop_nhds_zero_of_lt_one h.1.le h.2).eventually
      (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))
  apply summable_of_ne_finset_zero (s := range m)
  intro n hn
  rw [step, ite_eq_left (hm n (le_of_not_gt (mt mem_range.mpr hn))), mul_zero]

lemma unitMoment (q : ℝ[X]) :
    (∀ x : ℝ, 0 < x → x < 1 → Summable (fun n : ℕ => x^n * valP q (x^n))) ∧
    Tendsto (fun x : ℝ => (1-x) * ∑' n : ℕ, x^n * valP q (x^n)) (𝓝[<] 1)
      (𝓝 (J (valP q))) := by
  have H := moment (fun _ => 1) 1 (by
    intro x p r
    simpa using (hasSum_geometric_of_lt_one p r).summable) (by
    apply tendsto_const_nhds.congr'
    filter_upwards [near] with x h
    simp only [one_mul, (hasSum_geometric_of_lt_one h.1.le h.2).tsum_eq,
      mul_inv_cancel₀ (sub_pos.mpr h.2).ne']) q
  unfold M at H
  simpa only [one_mul] using H

lemma zeroCase (a : ℕ → ℝ) (C : ℝ)
    (bound : ∀ n : ℕ, (n:ℝ)*|a n| ≤ C)
    (conv : ∀ x : ℝ, 0 ≤ x → x < 1 → Summable (fun n => a n * x^n))
    (lim : Tendsto (fun x : ℝ => ∑' n, a n * x^n) (𝓝[<] 1) (𝓝 0)) :
    Tendsto (D a) (𝓝[<] 1) (𝓝 0) := by
  have c : 0 ≤ C := by simpa using bound 0
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let d := ε/(2*(C+1))
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨p,q,Q,B⟩ := approx hd
  have small : C * J (valP q) < ε/2 := by
    have H : d*(2*(C+1)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [H,hd,mul_le_mul_of_nonneg_left Q.le c]
  obtain ⟨P,T⟩ := poly a conv lim p
  obtain ⟨S,U⟩ := unitMoment q
  filter_upwards [near, Metric.tendsto_nhds.1 T (ε/2) (by positivity),
    (U.const_mul C).eventually (gt_mem_nhds small)] with x h t u
  have err := (stepSum a h).sub (P x h.1 h.2).hasSum
  have G := ((S x h.1 h.2).hasSum.mul_left (1-x)).mul_left C
  have E : ‖D a x - W a p x‖ ≤ C * ((1-x) * ∑' n : ℕ, x^n * valP q (x^n)) := by
    apply err.norm_le_of_bounded G
    intro n
    have y := pow_nonneg h.1.le n
    obtain ⟨b,l,r⟩ := B (x^n) ⟨y,pow_le_one₀ h.1.le h.2.le⟩
    rw [mul_assoc (a n), ← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg l]
    have z := one_add_mul_le_pow (a := x-1) (by linarith [h.1]) n
    rw [show 1+(x-1) = x by ring] at z
    calc
      _ ≤ |a n| * (x^n * (1-x^n) * valP q (x^n)) :=
        mul_le_mul_of_nonneg_left r (abs_nonneg _)
      _ ≤ |a n| * (x^n * (n*(1-x)) * valP q (x^n)) := by
        have : 0 ≤ 1-x := sub_nonneg.mpr h.2.le
        gcongr
        linarith
      _ = ((n:ℝ)*|a n|) * ((1-x) * (x^n * valP q (x^n))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (bound n)
        (mul_nonneg (sub_nonneg.mpr h.2.le) (mul_nonneg y b))
  rw [dist_zero_right] at t ⊢
  exact lt_of_le_of_lt (norm_le_norm_sub_add (D a x) (W a p x))
    (by linarith only [E.trans_lt u,t])

lemma realCase (a : ℕ → ℝ) (s C : ℝ)
    (bound : ∀ n : ℕ, (n:ℝ)*|a n| ≤ C)
    (conv : ∀ x : ℝ, 0 ≤ x → x < 1 → Summable (fun n => a n * x^n))
    (lim : Tendsto (fun x : ℝ => ∑' n, a n * x^n) (𝓝[<] 1) (𝓝 s)) :
    Tendsto (fun N => ∑ n ∈ range (N+1), a n) atTop (𝓝 s) := by
  let b (n : ℕ) := a n - if n = 0 then s else 0
  have B (n : ℕ) : (n:ℝ)*|b n| ≤ C := by
    by_cases h : n = 0
    · subst n
      simpa using bound 0
    · simpa [b,h] using bound n
  have H (x : ℝ) (p : 0 ≤ x) (q : x < 1) :
      HasSum (fun n => b n*x^n) ((∑' n, a n*x^n)-s) := by
    convert (conv x p q).hasSum.sub (hasSum_ite_eq (0:ℕ) s) using 1
    funext n
    by_cases h : n = 0 <;> simp [b,h]
  have L : Tendsto (fun x : ℝ => ∑' n, b n*x^n) (𝓝[<] 1) (𝓝 0) := by
    have t := lim.sub_const s
    rw [sub_self] at t
    apply t.congr'
    filter_upwards [near] with x h using (H x h.1.le h.2).tsum_eq.symm
  have hd := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have T := (zeroCase b C B (fun x p q => (H x p q).summable) L).comp (sampleLim hd)
  have A := T.add_const s
  rw [zero_add] at A
  apply A.congr'
  filter_upwards [eventually_gt_atTop 0] with N hn
  let x := sample (Real.log 2) N
  have I (n : ℕ) : 1/2 ≤ x^n ↔ n ≤ N := by
    simpa [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2)] using index hd hn n
  change (∑' n, b n * step (x^n)) + s = _
  rw [tsum_eq_sum (s := range (N+1)) (by
    intro n h
    simp only [mem_range] at h
    rw [step, ite_eq_left (lt_of_not_ge (mt (I n).mp (by omega))), mul_zero])]
  have E : ∑ n ∈ range (N+1), b n * step (x^n) = ∑ n ∈ range (N+1), b n := by
    apply sum_congr rfl
    intro n h
    rw [step, ite_eq_right ((I n).mpr (Nat.le_of_lt_succ (mem_range.mp h))).not_gt, mul_one]
  rw [E]
  simp [b, sum_sub_distrib]

/-- ana.tauberian.littlewood.proof — real and imaginary parts, then the cutoff argument. -/
theorem littlewood (a : ℕ → ℂ) (s : ℂ) (C : ℝ)
    (bound : ∀ n : ℕ, (n:ℝ)*‖a n‖ ≤ C)
    (conv : ∀ x : ℝ, 0 ≤ x → x < 1 → Summable (fun n => a n * (x:ℂ)^n))
    (lim : Tendsto (fun x : ℝ => ∑' n, a n * (x:ℂ)^n) (𝓝[<] 1) (𝓝 s)) :
    Tendsto (fun N => ∑ n ∈ range (N+1), a n) atTop (𝓝 s) := by
  have component (φ : ℂ →L[ℝ] ℝ) (hφ : ∀ z, |φ z| ≤ ‖z‖) :
      Tendsto (fun N => ∑ n ∈ range (N+1), φ (a n)) atTop (𝓝 (φ s)) := by
    have H (x : ℝ) (p : 0 ≤ x) (q : x < 1) :
        HasSum (fun n => φ (a n)*x^n) (φ (∑' n, a n*(x:ℂ)^n)) := by
      convert φ.hasSum (conv x p q).hasSum using 1
      funext n
      rw [mul_comm (a n), ← Complex.ofReal_pow, ← Complex.real_smul, map_smul,
        smul_eq_mul, mul_comm]
    refine realCase _ _ C (fun n => (mul_le_mul_of_nonneg_left (hφ _) (Nat.cast_nonneg n)).trans
      (bound n)) (fun x p q => (H x p q).summable) ?_
    apply (φ.continuous.continuousAt.tendsto.comp lim).congr'
    filter_upwards [near] with x h using (H x h.1.le h.2).tsum_eq.symm
  have R := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (component Complex.reCLM Complex.abs_re_le_norm)
  have I := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (component Complex.imCLM Complex.abs_im_le_norm)
  have T := R.add (I.mul_const Complex.I)
  change Tendsto _ _ (𝓝 ((s.re:ℂ) + s.im * Complex.I)) at T
  rw [Complex.re_add_im] at T
  apply T.congr
  intro N
  simp only [Function.comp_apply, Complex.ofReal_sum, sum_mul, ← sum_add_distrib,
    Complex.reCLM_apply, Complex.imCLM_apply, Complex.re_add_im]

end Arche.Lessons.Tauberian.Littlewood
