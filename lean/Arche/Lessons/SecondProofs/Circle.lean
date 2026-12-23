import Arche.Lessons.FourierSeries.Fejer
import Arche.Lessons.Approximation.Chebyshev
import Arche.Lessons.SecondProofs.Shared

noncomputable section
namespace Arche.Lessons.SecondProofs.Circle
open Set Polynomial Filter Topology Shared FourierSeries.Bessel FourierSeries.Fejer

lemma wave_re (n : ℤ) (t : ℝ) : (e n (t : T)).re = Real.cos (n * (2*Real.pi*t)) := by
  rw [e, AddCircle.fourier_coe_apply, show 2*(Real.pi:ℂ)*Complex.I*n*t/(1:ℝ) =
    ((n*(2*Real.pi*t) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]

/-- The waves n and -n have the same cosine. -/
lemma cos_abs (n : ℤ) (u : ℝ) : Real.cos (n*u) = Real.cos (n.natAbs*u) := by
  rw [Nat.cast_natAbs, Int.cast_abs]
  rcases abs_choice (n:ℝ) with h|h <;> rw [h]
  rw [neg_mul, Real.cos_neg]

/-- Step 1. The function f((1+cos 2πt)/2) of period 1, on the circle ℝ/ℤ. -/
def wrap (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1)) : F where
  toFun t := (f ((1 + (e 1 t).re)/2) : ℂ)
  continuous_toFun := by
    refine Complex.continuous_ofReal.comp (hf.comp_continuous (by fun_prop) fun t => ?_)
    have h := (Complex.abs_re_le_norm (e 1 t)).trans (waveNorm 1 t).le
    have := abs_le.mp h
    constructor <;> linarith [this.1,this.2]

lemma wrap_apply (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1)) (t : ℝ) :
    wrap f hf (t : T) = (f ((1 + Real.cos (2*Real.pi*t))/2) : ℂ) := by
  change ((f ((1 + (e 1 (t:T)).re)/2) : ℝ) : ℂ) = _
  rw [wave_re]
  simp

/-- Step 1. The function is even. -/
lemma wrap_even (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1)) (t : ℝ) :
    wrap f hf ((-t : ℝ) : T) = wrap f hf (t : T) := by
  rw [wrap_apply, wrap_apply, mul_neg, Real.cos_neg]

/-- Step 2. The real part of a mean of two approximations of a real number. -/
lemma halves {ε r : ℝ} {z v : ℂ} (h : ‖(r:ℂ)-z‖ ≤ ε) (k : ‖(r:ℂ)-v‖ ≤ ε) :
    |r - ((z+v)/2).re| ≤ ε := by
  have eq : r - ((z+v)/2).re = (((r:ℂ)-z + ((r:ℂ)-v))/2).re := by
    simp only [Complex.div_ofNat_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re]
    ring
  rw [eq]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_div, Complex.norm_ofNat]
  linarith [norm_add_le ((r:ℂ)-z) ((r:ℂ)-v)]

/-- Step 2. Fejér's sums, made real and even, are sums of cosines. -/
lemma cosines (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1)) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∃ c : ℕ → ℝ, ∀ t : ℝ,
      |f ((1 + Real.cos (2*Real.pi*t))/2) -
        ∑ n ∈ Finset.range (N+1), c n * Real.cos (n * (2*Real.pi*t))| ≤ ε := by
  obtain ⟨N,hN⟩ := ((Metric.tendsto_nhds.mp (fejer (wrap f hf))) ε he).exists
  let b : ℤ → ℂ := fun n => w N n * a (wrap f hf) n
  let s : F := sigma (wrap f hf) N
  have near (t : T) : ‖wrap f hf t - s t‖ ≤ ε := by
    rw [← dist_eq_norm, dist_comm]
    exact (ContinuousMap.dist_apply_le_dist t).trans hN.le
  have sval (t : T) : s t = ∑ n ∈ band N, b n * e n t := by
    simp [s, sigma, poly, b]
  clear_value s b
  let c : ℕ → ℝ := fun m => ∑ n ∈ band N with n.natAbs = m, (b n).re
  refine ⟨N, c, fun t => ?_⟩
  have pair (n : ℤ) : (e n (t:T) + e n ((-t:ℝ):T))/2 = (Real.cos (n*(2*Real.pi*t)) : ℂ) := by
    apply Complex.ext
    · rw [Complex.div_ofNat_re, Complex.add_re, wave_re, wave_re, Complex.ofReal_re,
        show (n:ℝ)*(2*Real.pi*(-t)) = -(n*(2*Real.pi*t)) by ring, Real.cos_neg]
      ring
    · have : e n ((-t:ℝ):T) = (starRingEnd ℂ) (e n (t:T)) := by
        rw [AddCircle.coe_neg]
        simp [e, AddCircle.fourier_apply]
      rw [this, Complex.div_ofNat_im, Complex.add_im, Complex.conj_im, Complex.ofReal_im]
      simp
  have tau : ((s (t:T) + s ((-t:ℝ):T))/2).re =
      ∑ n ∈ band N, (b n).re * Real.cos (n*(2*Real.pi*t)) := by
    rw [sval, sval, ← Finset.sum_add_distrib, Finset.sum_div, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← mul_add, mul_div_assoc, pair, Complex.re_mul_ofReal]
  have collect : ∑ n ∈ band N, (b n).re * Real.cos (n*(2*Real.pi*t)) =
      ∑ m ∈ Finset.range (N+1), c m * Real.cos (m*(2*Real.pi*t)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := band N) (t := Finset.range (N+1))
      (g := Int.natAbs) (by
        intro n hn
        simp only [band, Finset.mem_Icc] at hn
        exact Finset.mem_range.mpr (by omega))]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain rfl := (Finset.mem_filter.mp hn).2
    rw [cos_abs n]
  rw [← collect, ← tau]
  have g1 := near (t:T)
  have g2 := near ((-t:ℝ):T)
  rw [wrap_even] at g2
  rw [wrap_apply] at g1 g2
  exact halves g1 g2

/-- Step 3. Chebyshev's polynomials turn the cosines into powers. -/
lemma unit : Approximable 0 1 := by
  intro f hf ε he
  obtain ⟨N,c,H⟩ := cosines f hf he
  refine ⟨∑ n ∈ Finset.range (N+1), C (c n) * (Chebyshev.T ℝ n).comp (2*X-1), fun x hx => ?_⟩
  obtain ⟨t,ht⟩ : ∃ t : ℝ, Real.cos (2*Real.pi*t) = 2*x-1 := by
    refine ⟨Real.arccos (2*x-1) / (2*Real.pi), ?_⟩
    rw [mul_div_cancel₀ _ (by positivity)]
    exact Real.cos_arccos (by linarith [hx.1]) (by linarith [hx.2])
  have h := H t
  rw [ht, show (1+(2*x-1))/2 = x by ring] at h
  convert h using 3
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [eval_mul, eval_C, eval_comp, eval_sub, eval_X, eval_one, eval_ofNat]
  rw [← ht, Approximation.Chebyshev.trig]

/-- ana.integral.weierstrass.proof-by-fejer. Fejér's theorem on a circle over [0,1], then on [a,b]. -/
theorem weierstrass : Approximable 0 1 ∧ ∀ a b : ℝ, a < b → Approximable a b :=
  ⟨unit, fun _ _ h => transport unit h⟩

end Arche.Lessons.SecondProofs.Circle
