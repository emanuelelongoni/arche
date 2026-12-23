import Mathlib

namespace Arche.Lessons.Approximation.Trapezoid

noncomputable section
open Complex Filter
def freq (n : ℤ) : ℂ := n * (2 * (Real.pi : ℂ) * I)
def wave (n : ℤ) (x : ℝ) := exp (freq n * x)
def mean (N : ℕ) (f : ℝ → ℂ) := (N:ℂ)⁻¹ * ∑ k ∈ Finset.range N, f (k/N)

lemma unitWave (n : ℤ) (x : ℝ) : ‖wave n x‖ = 1 := by
  unfold wave freq
  rw [show (n:ℂ)*(2*Real.pi*I)*x = ((↑((n:ℝ)*(2*Real.pi)*x) : ℂ)*I) by
    push_cast; ring]
  exact norm_exp_ofReal_mul_I _

lemma sample (N : ℕ) (h : 0 < N) (n : ℤ) :
    mean N (wave n) = if (N:ℤ) ∣ n then 1 else 0 := by
  let r := exp (freq n / N)
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  have per : r^N = 1 := by
    rw [← exp_natCast_mul, mul_div_cancel₀ _ hn]
    exact exp_eq_one_iff.mpr ⟨n,rfl⟩
  have crit : r = 1 ↔ (N:ℤ) ∣ n := by
    unfold r freq
    rw [exp_eq_one_iff]
    constructor
    · rintro ⟨j,hj⟩
      refine ⟨j, ?_⟩
      have t : (2:ℂ)*Real.pi*I ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
      have e : (n:ℂ) = N*j := mul_right_cancel₀ t (by rw [(div_eq_iff hn).mp hj]; ring)
      exact_mod_cast e
    · rintro ⟨j,rfl⟩
      refine ⟨j, (div_eq_iff hn).mpr ?_⟩
      push_cast; ring
  have point (k : ℕ) : wave n (k/N) = r^k := by
    unfold wave r
    rw [← exp_natCast_mul]; push_cast; congr 1; ring
  unfold mean
  simp_rw [point]
  split_ifs with d
  · simp [crit.mpr d, hn]
  · have z := geom_sum_mul r N
    rw [per, sub_self] at z
    rw [(mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr (mt crit.mp d)), mul_zero]

lemma integrate (n : ℤ) : (∫ x in (0:ℝ)..1, wave n x) = if n = 0 then 1 else 0 := by
  split_ifs with h
  · simp [wave,freq,h]
  · have hn : freq n ≠ 0 := mul_ne_zero (by exact_mod_cast h)
      (mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)
    have e : exp (freq n) = 1 := exp_eq_one_iff.mpr ⟨n,rfl⟩
    unfold wave
    rw [integral_exp_mul_complex hn]
    simp [e]

/-- x.ana.approx.trapezoid.solution. Only nonzero aliases contribute to the error. -/
theorem aliases (N : ℕ) (h : 0 < N) (c : ℤ → ℂ) (hc : Summable fun n => ‖c n‖)
    (f : ℝ → ℂ) (hf : ∀ x, f x = ∑' n, c n * wave n x) :
    mean N f - (∫ x in (0:ℝ)..1, f x) =
      ∑' j : ℤ, if j = 0 then 0 else c (N*j) := by
  have hs (x : ℝ) : Summable fun n => c n * wave n x :=
    Summable.of_norm (by simpa only [norm_mul, unitWave,mul_one] using hc)
  have avg : mean N f = ∑' n, c n * mean N (wave n) := by
    unfold mean
    simp_rw [hf]
    rw [← Summable.tsum_finsetSum (f := fun (k : ℕ) (n : ℤ) => c n * wave n (k/N))
      (fun k _ => hs _), ← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [← Finset.mul_sum]; ring
  have integ := intervalIntegral.hasSum_integral_of_dominated_convergence
    (a := 0) (b := 1) (μ := MeasureTheory.volume) (F := fun n x => c n * wave n x)
    (f := f) (fun n _ => ‖c n‖)
    (fun n => (by unfold wave; fun_prop : Continuous (fun x => c n * wave n x)).aestronglyMeasurable)
    (fun n => Eventually.of_forall fun x _ => by simp [unitWave])
    (Eventually.of_forall fun _ _ => hc) intervalIntegrable_const
    (Eventually.of_forall fun x _ => by rw [hf]; exact (hs x).hasSum)
  simp_rw [intervalIntegral.integral_const_mul, integrate] at integ
  rw [avg, ← integ.tsum_eq, ← Summable.tsum_sub _ integ.summable]
  · simp_rw [sample N h]
    symm
    refine Eq.trans ?_ (Function.Injective.tsum_eq
      (show Function.Injective (fun j : ℤ => (N:ℤ)*j) from
        mul_right_injective₀ (by positivity)) ?_)
    · apply tsum_congr
      intro j
      by_cases hj : j = 0 <;> simp [hj,h.ne']
    · intro n hn
      by_contra he
      have d : ¬ (N:ℤ) ∣ n := fun ⟨j,hj⟩ => he ⟨j,hj.symm⟩
      exact hn (by simp [d, show n ≠ 0 from fun e => d (e ▸ dvd_zero _)])
  · apply Summable.of_norm
    apply hc.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro n
    rw [sample N h]
    split <;> simp
/-- x.ana.approx.trapezoid.solution. Frequencies of absolute value below N give exactness. -/
theorem exactLow (N : ℕ) (h : 0 < N) (c : ℤ → ℂ) (hc : Summable fun n => ‖c n‖)
    (f : ℝ → ℂ) (hf : ∀ x, f x = ∑' n, c n * wave n x)
    (low : ∀ n : ℤ, N ≤ n.natAbs → c n = 0) :
    mean N f = ∫ x in (0:ℝ)..1, f x := by
  apply sub_eq_zero.mp
  rw [aliases N h c hc f hf]
  refine Eq.trans (tsum_congr (g := fun _ : ℤ => (0:ℂ)) ?_) (by simp)
  intro j
  split_ifs with hj
  · rfl
  · apply low
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hj)
end

end Arche.Lessons.Approximation.Trapezoid
