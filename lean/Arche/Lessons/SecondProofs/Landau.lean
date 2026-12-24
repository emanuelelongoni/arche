import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Polynomial.Bivariate
import Arche.Lessons.SecondProofs.Shared

noncomputable section
namespace Arche.Lessons.SecondProofs.Landau
open Set Polynomial Filter Topology Shared intervalIntegral

/-- The mass of the weight (1-t²)ⁿ. -/
def mass (n : ℕ) : ℝ := ∫ t in (-1:ℝ)..1, (1-t^2)^n
/-- Landau's weight, with the integral 1. -/
def Q (n : ℕ) (t : ℝ) : ℝ := (mass n)⁻¹ * (1-t^2)^n

/-- Step 2. The estimate 1/c_n > 1/√n through 1-nt². -/
lemma mass_lower {n : ℕ} (hn : 1 ≤ n) : 1/√(n:ℝ) < mass n := by
  have N : (1:ℝ) ≤ n := by exact_mod_cast hn
  have S : 1 ≤ √(n:ℝ) := Real.one_le_sqrt.mpr N
  have S0 : 0 < √(n:ℝ) := by linarith
  have sq : √(n:ℝ)^2 = n := Real.sq_sqrt (by linarith)
  let r := 1/√(n:ℝ)
  have r0 : 0 < r := by positivity
  have r1 : r ≤ 1 := (div_le_one S0).mpr S
  have ii (u v : ℝ) : IntervalIntegrable (fun t : ℝ => (1-t^2)^n) MeasureTheory.volume u v :=
    (by fun_prop : Continuous fun t : ℝ => (1-t^2)^n).intervalIntegrable u v
  have even : mass n = 2 * ∫ t in (0:ℝ)..1, (1-t^2)^n := by
    have h := integral_comp_neg (a := 0) (b := 1) (fun t : ℝ => (1-t^2)^n)
    simp only [neg_sq, neg_zero] at h
    rw [mass, ← integral_add_adjacent_intervals (ii (-1) 0) (ii 0 1), ← h]
    ring
  have small : ∫ t in (0:ℝ)..r, (1-t^2)^n ≤ ∫ t in (0:ℝ)..1, (1-t^2)^n := by
    rw [← integral_add_adjacent_intervals (ii 0 r) (ii r 1)]
    have : 0 ≤ ∫ t in r..1, (1-t^2)^n := integral_nonneg r1 (fun t ht => by
      have : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
      exact pow_nonneg (by linarith) _)
    linarith
  have bern : ∫ t in (0:ℝ)..r, (1-(n:ℝ)*t^2) ≤ ∫ t in (0:ℝ)..r, (1-t^2)^n := by
    apply integral_mono_on r0.le ((by fun_prop : Continuous fun t : ℝ => 1-(n:ℝ)*t^2).intervalIntegrable _ _) (ii 0 r)
    intro t ht
    have := one_add_mul_le_pow (a := -t^2) (by nlinarith [ht.1,ht.2]) n
    calc _ = 1 + (n:ℝ)*(-t^2) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have val : ∫ t in (0:ℝ)..r, (1-(n:ℝ)*t^2) = 2/3 * r := by
    rw [integral_sub (by simp) ((by fun_prop : Continuous fun t : ℝ => (n:ℝ)*t^2).intervalIntegrable _ _),
      integral_const_mul, integral_pow, integral_const]
    have : (n:ℝ)*r^3 = r := by
      unfold r
      field_simp
      exact sq.symm
    simp only [smul_eq_mul]
    norm_num
    linarith
  change r < _
  linarith

lemma mass_pos {n : ℕ} (hn : 1 ≤ n) : 0 < mass n := lt_trans (by positivity) (mass_lower hn)

/-- Step 2. The constant c_n is less than √n. -/
lemma const_lt {n : ℕ} (hn : 1 ≤ n) : (mass n)⁻¹ < √(n:ℝ) := by
  have h := mass_lower hn
  have : 0 < √(n:ℝ) := by positivity
  rw [one_div] at h
  exact inv_lt_of_inv_lt₀ this h

lemma Q_cont (n : ℕ) : Continuous (Q n) := by unfold Q; fun_prop

lemma Q_nonneg {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) : 0 ≤ Q n t :=
  mul_nonneg (inv_nonneg.mpr (mass_pos hn).le)
    (pow_nonneg (by nlinarith [ht.1,ht.2]) _)

lemma Q_mass {n : ℕ} (hn : 1 ≤ n) : ∫ t in (-1:ℝ)..1, Q n t = 1 := by
  simp only [Q, integral_const_mul]
  exact inv_mul_cancel₀ (mass_pos hn).ne'

/-- Step 2. Away from 0 the weight is small. -/
lemma Q_tail {n : ℕ} (hn : 1 ≤ n) {t δ : ℝ} (hd : 0 < δ) (h : δ ≤ |t|) (h1 : |t| ≤ 1) :
    Q n t ≤ √(n:ℝ) * (1-δ^2)^n := by
  have a : δ^2 ≤ t^2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ hd.le h 2
  have b : t^2 ≤ 1 := by rw [← sq_abs t]; exact pow_le_one₀ (abs_nonneg _) h1
  exact mul_le_mul (const_lt hn).le (pow_le_pow_left₀ (by linarith) (by linarith) _)
    (pow_nonneg (by linarith) _) (by positivity)

/-- The kernel Q_n(s-x) as a polynomial in x with coefficients in ℝ[s]. -/
def kernel (n : ℕ) : ℝ[X][X] := C (C (mass n)⁻¹) * (1 - (C X - X)^2)^n

lemma kernel_eval (n : ℕ) (s x : ℝ) : ((kernel n).eval (C x)).eval s = Q n (s-x) := by
  simp [kernel, Q]

lemma kernel_degree (n : ℕ) : (kernel n).natDegree ≤ 2*n := by
  have h : (1 - (C X - X)^2 : ℝ[X][X]).natDegree ≤ 2 := by compute_degree
  refine (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans ?_)
  rw [mul_comm]
  exact Nat.mul_le_mul_right _ h

/-- Step 3. The averages of a function that is 0 outside [0,1] are polynomials. -/
lemma average (h : ℝ → ℝ) (hc : Continuous h) (h0 : ∀ x ∉ Icc (0:ℝ) 1, h x = 0) (n : ℕ) :
    ∃ p : ℝ[X], p.natDegree ≤ 2*n ∧
      ∀ x ∈ Icc (0:ℝ) 1, p.eval x = ∫ t in (-1:ℝ)..1, h (x+t) * Q n t := by
  let co (j : ℕ) : ℝ := ∫ s in (0:ℝ)..1, h s * ((kernel n).coeff j).eval s
  refine ⟨∑ j ∈ Finset.range (2*n+1), C (co j) * X^j, ?_, fun x hx => ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_C_mul_X_pow_le _ _).trans (by have := Finset.mem_range.mp hj; omega)
  have shift : ∫ t in (-1:ℝ)..1, h (x+t) * Q n t = ∫ s in (0:ℝ)..1, h s * Q n (s-x) := by
    have ii (u v : ℝ) : IntervalIntegrable (fun s => h s * Q n (s-x)) MeasureTheory.volume u v :=
      (hc.mul ((Q_cont n).comp (by fun_prop))).intervalIntegrable u v
    have e := integral_comp_add_left (a := -1) (b := 1) (fun s => h s * Q n (s-x)) x
    simp only [add_sub_cancel_left] at e
    have l : ∫ s in (x + -1)..0, h s * Q n (s-x) = 0 := by
      rw [integral_congr_Ioo_of_le (g := fun _ => 0) (by linarith [hx.2])]
      · simp
      · intro s hs
        simp [h0 s (fun k => absurd k.1 (not_le.mpr hs.2))]
    have r : ∫ s in (1:ℝ)..(x+1), h s * Q n (s-x) = 0 := by
      rw [integral_congr_Ioo_of_le (g := fun _ => 0) (by linarith [hx.1])]
      · simp
      · intro s hs
        simp [h0 s (fun k => absurd k.2 (not_le.mpr hs.1))]
    rw [e, ← integral_add_adjacent_intervals (ii (x + -1) 0) (ii 0 (x+1)),
      ← integral_add_adjacent_intervals (ii 0 1) (ii 1 (x+1)), l, r]
    ring
  rw [shift, eval_finsetSum]
  have expand (s : ℝ) : h s * Q n (s-x) =
      ∑ j ∈ Finset.range (2*n+1), h s * ((kernel n).coeff j).eval s * x^j := by
    rw [← kernel_eval, eval_eq_sum_range' (Nat.lt_succ_of_le (kernel_degree n)), eval_finsetSum,
      Finset.mul_sum]
    simp [mul_assoc]
  simp only [expand]
  rw [integral_finsetSum]
  · simp [co, integral_mul_const]
  · intro j _
    exact ((hc.mul (Polynomial.continuous _)).mul continuous_const).intervalIntegrable _ _

/-- Step 4. The averages converge uniformly. -/
lemma converge (h : ℝ → ℝ) (hc : Continuous h) (h0 : ∀ x ∉ Icc (0:ℝ) 1, h x = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, |(∫ t in (-1:ℝ)..1, h (x+t) * Q n t) - h x| ≤ ε := by
  have supp : HasCompactSupport h := HasCompactSupport.intro isCompact_Icc h0
  obtain ⟨M,HM⟩ := supp.exists_bound_of_continuous hc
  have M0 : 0 ≤ M := (norm_nonneg _).trans (HM 0)
  obtain ⟨d,hd,Hd⟩ := Metric.uniformContinuous_iff.mp
    (supp.uniformContinuous_of_continuous hc) (ε/2) (half_pos he)
  let δ := min (d/2) (1/2)
  have δ0 : 0 < δ := lt_min (half_pos hd) (by norm_num)
  have δ1 : δ ≤ 1/2 := min_le_right _ _
  have near (x t : ℝ) (ht : |t| ≤ δ) : |h (x+t) - h x| ≤ ε/2 := by
    have := @Hd (x+t) x (by
      rw [Real.dist_eq, add_sub_cancel_left]
      linarith [min_le_left (d/2) (1/2 : ℝ)])
    exact this.le
  have q0 : 0 ≤ 1-δ^2 := by nlinarith
  have q1 : 1-δ^2 < 1 := by nlinarith
  have lim : Tendsto (fun n : ℕ => 4*M*(√(n:ℝ) * (1-δ^2)^n)) atTop (𝓝 0) := by
    have a : Tendsto (fun n : ℕ => √(n:ℝ) * (1-δ^2)^n) atTop (𝓝 0) := by
      refine squeeze_zero' (.of_forall fun n => by positivity) ?_
        (tendsto_self_mul_const_pow_of_lt_one q0 q1)
      filter_upwards [eventually_ge_atTop 1] with n hn
      have N : (1:ℝ) ≤ n := by exact_mod_cast hn
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    simpa using a.const_mul (4*M)
  filter_upwards [eventually_ge_atTop 1, lim.eventually_le_const (half_pos he)] with n hn small x
  have c1 : Continuous fun t => h (x+t) * Q n t := (hc.comp (by fun_prop)).mul (Q_cont n)
  have c2 : Continuous fun t => h x * Q n t := continuous_const.mul (Q_cont n)
  have rewr : (∫ t in (-1:ℝ)..1, h (x+t) * Q n t) - h x =
      ∫ t in (-1:ℝ)..1, (h (x+t) - h x) * Q n t := by
    simp only [sub_mul]
    rw [integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
      integral_const_mul, Q_mass hn, mul_one]
  rw [rewr]
  let B := √(n:ℝ) * (1-δ^2)^n
  have B0 : 0 ≤ B := by positivity
  calc |∫ t in (-1:ℝ)..1, (h (x+t) - h x) * Q n t|
      ≤ ∫ t in (-1:ℝ)..1, |(h (x+t) - h x) * Q n t| :=
        abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ t in (-1:ℝ)..1, (ε/2 * Q n t + 2*M*B) := by
      apply integral_mono_on (by norm_num)
      · exact (((hc.comp (by fun_prop)).sub continuous_const).mul (Q_cont n)).abs.intervalIntegrable _ _
      · exact ((continuous_const.mul (Q_cont n)).add continuous_const).intervalIntegrable _ _
      intro t ht
      have q := Q_nonneg hn ht
      rw [abs_mul, abs_of_nonneg q]
      rcases le_total |t| δ with k|k
      · have := mul_le_mul_of_nonneg_right (near x t k) q
        have : 0 ≤ 2*M*B := by positivity
        linarith
      · have a : |h (x+t) - h x| ≤ 2*M := by
          have := abs_sub (h (x+t)) (h x)
          have u := HM (x+t)
          have v := HM x
          rw [Real.norm_eq_abs] at u v
          linarith
        have := mul_le_mul a (Q_tail hn δ0 k (abs_le.mpr ht)) q (by positivity)
        have : 0 ≤ ε/2 * Q n t := by positivity
        linarith
    _ = ε/2 + 4*M*B := by
      have c3 : Continuous fun t => ε/2 * Q n t := continuous_const.mul (Q_cont n)
      rw [integral_add (c3.intervalIntegrable _ _) (by simp),
        integral_const_mul, Q_mass hn, integral_const]
      simp only [smul_eq_mul]
      ring
    _ ≤ ε := by linarith

/-- Steps 1 to 4 on the interval [0,1]. -/
lemma unit : Approximable 0 1 := by
  intro f hf ε he
  let g := fun x => f x - (f 0 + (f 1 - f 0)*x)
  have gc : ContinuousOn g (Icc 0 1) := hf.sub (by fun_prop)
  let h := (Icc (0:ℝ) 1).indicator g
  have h0 : ∀ x ∉ Icc (0:ℝ) 1, h x = 0 := fun x hx => indicator_of_notMem hx _
  have hc : Continuous h := by
    have : h = fun x => g (max 0 (min 1 x)) := by
      funext x
      by_cases hx : x ∈ Icc (0:ℝ) 1
      · rw [show h x = g x from indicator_of_mem hx _, min_eq_right hx.2, max_eq_right hx.1]
      · rw [h0 x hx]
        rcases lt_or_ge x 0 with l|l
        · rw [min_eq_right (by linarith), max_eq_left l.le]; simp [g]
        · have : 1 < x := by by_contra k; exact hx ⟨l,not_lt.mp k⟩
          rw [min_eq_left this.le, max_eq_right zero_le_one]; simp [g]
    rw [this]
    exact gc.comp_continuous (by fun_prop) (fun x =>
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)
  obtain ⟨n,hn⟩ := (converge h hc h0 he).exists
  obtain ⟨p,_,hp⟩ := average h hc h0 n
  refine ⟨p + (C (f 0) + C (f 1 - f 0) * X), fun x hx => ?_⟩
  have a := hn x
  rw [← hp x hx, show h x = g x from indicator_of_mem hx _, abs_sub_comm] at a
  simp only [eval_add, eval_mul, eval_C, eval_X]
  convert a using 2
  simp only [g]
  ring

/-- ana.integral.weierstrass.proof-by-convolution. Landau's kernel, on [0,1] and then on [a,b]. -/
theorem weierstrass : Approximable 0 1 ∧ ∀ a b : ℝ, a < b → Approximable a b :=
  ⟨unit, fun _ _ h => transport unit h⟩

end Arche.Lessons.SecondProofs.Landau
