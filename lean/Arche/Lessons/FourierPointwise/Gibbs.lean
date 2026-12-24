import Arche.Lessons.FourierPointwise.Dini

open MeasureTheory Filter Topology Set
open scoped Real
noncomputable section
namespace Arche.Lessons.FourierPointwise.Gibbs
open Shared Kernel

/-- The sawtooth function: periodic, `w(0) = 0` and `w(x) = 1/2 - x` for `0 < x < 1`. -/
def w (x : ℝ) : ℝ := if Int.fract x = 0 then 0 else 1/2 - Int.fract x

/-- The number `G = (1/π) ∫₀^π (sin u)/u du`. -/
def G : ℝ := 1 / π * ∫ u in (0:ℝ)..π, Real.sin u / u

lemma w_per : Function.Periodic w 1 := fun x => by simp [w]
lemma w_zero : w 0 = 0 := by simp [w]
lemma w_in {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : w x = 1/2 - x := by
  have e : Int.fract x = x := Int.fract_eq_self.mpr ⟨h0.le, h1⟩
  simp [w, e, h0.ne']

lemma w_lt (x : ℝ) : w x < 1/2 := by
  unfold w
  split_ifs with h
  · norm_num
  · have := (Int.fract_nonneg x).lt_of_ne' h
    linarith

lemma w_good : Per (fun x => (w x : ℂ)) := by
  refine ⟨fun x => by simp only [w_per x], ?_⟩
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have c : IntegrableOn (fun x : ℝ => ((1/2 - x : ℝ) : ℂ)) (Ioo 0 1) :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  exact c.congr_fun (fun x hx => by simp only [w_in hx.1 hx.2]) measurableSet_Ioo

/-! Step 1: the coefficients by integration by parts, and the convergence by Dini's condition. -/

lemma w_integral (n : ℤ) : coeff (fun x => (w x : ℂ)) n =
    ∫ x in (0:ℝ)..1, (1/2 - x : ℂ) * wave (-n) x := by
  unfold coeff
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  simp only [w_in hx.1 hx.2]; push_cast; rfl

lemma w_coeff_zero : coeff (fun x => (w x : ℂ)) 0 = 0 := by
  rw [w_integral]
  simp only [neg_zero, wave_zero, mul_one]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (Complex.continuous_ofReal.intervalIntegrable _ _), intervalIntegral.integral_ofReal, integral_id]
  simp

lemma w_coeff {n : ℤ} (hn : n ≠ 0) :
    coeff (fun x => (w x : ℂ)) n = 1 / (2 * π * Complex.I * n) := by
  rw [w_integral]
  set c : ℂ := 2 * π * Complex.I * ((-n : ℤ) : ℂ) with hc
  have c0 : c ≠ 0 := by simp [hc, Real.pi_ne_zero, hn]
  have du (x : ℝ) : HasDerivAt (fun x : ℝ => (1/2 - x : ℂ)) (-1) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_sub (1/2 : ℂ)
  have dv (x : ℝ) : HasDerivAt (fun x : ℝ => wave (-n) x / c) (wave (-n) x) x := by
    have h := (((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c).cexp).div_const c
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] at h
    rw [mul_div_cancel_right₀ _ c0] at h
    exact h
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
    (fun x _ => du x) (fun x _ => dv x) intervalIntegrable_const
    ((wave_cont _).intervalIntegrable _ _)
  have m : (∫ x in (0:ℝ)..1, (-1 : ℂ) * (wave (-n) x / c)) = 0 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div, wave_mean]
    simp [hn]
  have one : wave (-n) 1 = 1 := by simpa using wave_per (-n) 0
  rw [h, m, one, wave_at, hc]
  have : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  have : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  ring

/-- The partial sum in its real form. -/
def s (N : ℕ) (x : ℝ) : ℝ := sines N x / π

lemma s_eq (N : ℕ) (x : ℝ) : s N x = P N x - x := by
  rw [s, sines_eq, mul_div_cancel_left₀ _ Real.pi_ne_zero]

lemma partialSum (N : ℕ) (x : ℝ) : S (fun x => (w x : ℂ)) N x = s N x := by
  unfold S
  rw [pair, w_coeff_zero, zero_mul, zero_add, s, sines, Finset.sum_div]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : ((k:ℤ) + 1) ≠ 0 := by omega
  rw [w_coeff hk, w_coeff (neg_ne_zero.mpr hk), wave_trig, wave_trig]
  have : (k:ℂ) + 1 ≠ 0 := by exact_mod_cast hk
  have : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  rw [show (2 * π * -((k:ℂ) + 1) * x : ℂ) = -(2*π*(k+1)*x) by ring, Complex.cos_neg,
    Complex.sin_neg]
  field_simp
  ring

lemma converge (x : ℝ) : Tendsto (fun N => s N x) atTop (𝓝 (w x)) := by
  by_cases h : Int.fract x = 0
  · have z (N : ℕ) : s N x = 0 := by
      have hx : x = ⌊x⌋ := by rw [← Int.self_sub_floor] at h; linarith
      unfold s sines
      rw [Finset.sum_eq_zero, zero_div]
      intro k _
      have := Real.sin_int_mul_pi (2 * ((k:ℤ)+1) * ⌊x⌋)
      push_cast at this
      rw [hx, show 2 * π * ((k:ℝ)+1) * ⌊x⌋ = 2 * ((k:ℝ)+1) * ⌊x⌋ * π by ring, this, zero_div]
    simp [z, w, h]
  · have p := (Int.fract_nonneg x).lt_of_ne' h
    have q := Int.fract_lt_one x
    let δ := min (Int.fract x) (1 - Int.fract x) / 2
    have hd : 0 < δ := half_pos (lt_min p (by linarith))
    have d1 : δ < Int.fract x := by
      have := min_le_left (Int.fract x) (1 - Int.fract x); unfold δ; linarith
    have d2 : δ < 1 - Int.fract x := by
      have := min_le_right (Int.fract x) (1 - Int.fract x)
      have := lt_min p (show 0 < 1 - Int.fract x by linarith); unfold δ; linarith
    have near (t : ℝ) (ht : |t| ≤ δ) : w (x + t) = 1/2 - (Int.fract x + t) := by
      have b := abs_le.mp ht
      have : w (x + t) = w (Int.fract x + t) := by
        have := (w_per.int_mul ⌊x⌋) (Int.fract x + t)
        rw [← this]; congr 1
        rw [← Int.self_sub_floor]; ring
      rw [this, w_in (by linarith) (by linarith)]
    have lim := (Dini.dini w_good x).2.1 1 1 δ one_pos hd (fun t ht => by
      have h0 := near 0 (by simpa using hd.le)
      rw [add_zero] at h0
      rw [← Complex.ofReal_sub, Complex.norm_real, near t ht, h0, Real.norm_eq_abs, Real.rpow_one,
        one_mul, ← abs_neg t]
      apply le_of_eq; congr 1; ring)
    simp only [partialSum] at lim
    simpa [Function.comp_def] using (Complex.continuous_re.tendsto _).comp lim

/-! Step 2: the first arch and the maximum. -/

/-- The integral over the first arch. -/
def J (N : ℕ) : ℝ := P N (1/(2*N+1))

lemma J_subst (N : ℕ) : J N = 1/π * ∫ u in (0:ℝ)..π, D N (u / ((2*N+1)*π)) / (2*N+1) := by
  have c0 : ((2*N+1)*π : ℝ) ≠ 0 := by positivity
  rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_div _ c0, zero_div, smul_eq_mul, J, P]
  rw [show π / ((2*N+1)*π) = 1/(2*N+1 : ℝ) by field_simp]
  field_simp

lemma quot_int : IntervalIntegrable (fun u => Real.sin u / u) volume 0 π := by
  refine (Real.continuous_sinc.intervalIntegrable 0 π).congr_ae ?_
  refine (ae_restrict_mem measurableSet_uIoc).mono fun u hu => ?_
  rw [uIoc_of_le Real.pi_pos.le] at hu
  exact Real.sinc_of_ne_zero hu.1.ne'

lemma J_lim : Tendsto J atTop (𝓝 G) := by
  have lim : Tendsto (fun v : ℝ => (Real.sinc v)⁻¹) (𝓝 0) (𝓝 1) := by
    have := (Real.continuous_sinc.tendsto 0).inv₀ (by simp)
    simpa using this
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨η, h0, near⟩ := Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp lim (ε/2) (half_pos he))
  have small : Tendsto (fun N : ℕ => π / (2*N+1 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)))
  filter_upwards [small.eventually (gt_mem_nhds h0), eventually_ge_atTop 1] with N hN hN1
  have n0 : (0:ℝ) < 2*N+1 := by positivity
  have one : (1:ℝ) ≤ 2*N+1 := by have : (0:ℝ) ≤ N := by positivity
                                 linarith
  have bound : ‖∫ u in (0:ℝ)..π, (D N (u / ((2*N+1)*π)) / (2*N+1) - Real.sin u / u)‖ ≤ ε/2 * |π - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
    rw [uIoc_of_le Real.pi_pos.le] at hu
    set v := u / (2*N+1) with hv
    have v0 : 0 < v := div_pos hu.1 n0
    have v1 : v < η := lt_of_le_of_lt (div_le_div_of_nonneg_right hu.2 n0.le) hN
    have sm := near (y := v) (by simpa [abs_of_pos v0] using v1)
    rw [Real.sinc_of_ne_zero v0.ne', inv_div, Real.dist_eq] at sm
    have t0 : 0 < u / ((2*N+1)*π) := by have := hu.1; positivity
    have t1 : u / ((2*N+1)*π) ≤ 1/2 := by
      have : (1:ℝ) ≤ N := by exact_mod_cast hN1
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hu.2, Real.pi_pos]
    have ev : π * (u / ((2*N+1)*π)) = v := by rw [hv]; field_simp
    have sp : 0 < Real.sin v := by rw [← ev]; exact sin_pos t0 t1
    have e : D N (u / ((2*N+1)*π)) / (2*N+1) - Real.sin u / u = Real.sin u / u * (v / Real.sin v - 1) := by
      rw [D_quot N t0 t1, ev, show (2*N+1) * π * (u / ((2*N+1)*π)) = u by field_simp]
      have : u ≠ 0 := hu.1.ne'
      have : Real.sin v ≠ 0 := sp.ne'
      rw [mul_sub, mul_one, hv] at *
      field_simp
    rw [e, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have : |Real.sin u / u| ≤ 1 := by
      rw [abs_div, div_le_one (abs_pos.mpr hu.1.ne')]; exact Real.abs_sin_le_abs
    exact (mul_le_of_le_one_left (abs_nonneg _) this).trans sm.le
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) quot_int, sub_zero,
    abs_of_pos Real.pi_pos, Real.norm_eq_abs] at bound
  rw [Real.dist_eq, J_subst, G, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 1/π)]
  calc _ ≤ 1/π * (ε/2 * π) := by gcongr
    _ = ε/2 := by field_simp
    _ < ε := half_lt_self he

lemma at_first (N : ℕ) : s N (1/(2*N+1)) = J N - 1/(2*N+1) := s_eq _ _

lemma left_half (N : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1/2) : -(1/2) ≤ s N x ∧ s N x ≤ J N - x := by
  have h := between N h0 h1
  rw [s_eq]; unfold J
  exact ⟨by linarith, by linarith⟩

lemma s_odd (N : ℕ) (x : ℝ) : s N (1 - x) = - s N x := by
  unfold s sines
  rw [← neg_div, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have := Real.sin_int_mul_two_pi_sub (2 * π * (k+1) * x) ((k:ℤ)+1)
  push_cast at this
  rw [← neg_div, ← this]; ring_nf

lemma right_half (N : ℕ) {x : ℝ} (h0 : 1/2 ≤ x) (h1 : x ≤ 1) : s N x ≤ 1/2 := by
  have := s_odd N x
  linarith [(left_half N (x := 1 - x) (by linarith) (by linarith)).1]

lemma s_cont (N : ℕ) : Continuous (s N) := by unfold s sines; fun_prop

lemma s_per (N : ℕ) : Function.Periodic (s N) 1 := by
  intro x
  have h : S (fun x => (w x : ℂ)) N (x+1) = S (fun x => (w x : ℂ)) N x := by
    simp only [S, wave_per _ x]
  rw [partialSum, partialSum] at h
  exact_mod_cast h

/-- The largest value, attained since the sum is continuous and periodic. -/
lemma greatest (N : ℕ) : ∃ m, IsGreatest (range (s N)) m := by
  obtain ⟨x, -, hx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (zero_le_one (α := ℝ)))
    (s_cont N).continuousOn
  refine ⟨s N x, ⟨x, rfl⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  have : s N y = s N (Int.fract y) := by
    have := ((s_per N).int_mul ⌊y⌋) (Int.fract y)
    rw [← this]; congr 1; rw [← Int.self_sub_floor]; ring
  rw [this]
  exact hx ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩

lemma upper (N : ℕ) (x : ℝ) : s N x ≤ max (1/2) (J N) := by
  have : s N x = s N (Int.fract x) := by
    have := ((s_per N).int_mul ⌊x⌋) (Int.fract x)
    rw [← this]; congr 1; rw [← Int.self_sub_floor]; ring
  rw [this]
  rcases le_total (Int.fract x) (1/2) with h | h
  · exact le_max_of_le_right (by linarith [(left_half N (Int.fract_nonneg x) h).2, Int.fract_nonneg x])
  · exact le_max_of_le_left (right_half N h (Int.fract_lt_one x).le)

/-! Step 3: the size of `G`. -/

lemma climb {f f' : ℝ → ℝ} (d : ∀ x, HasDerivAt f (f' x) x) (h0 : f 0 = 0)
    (h : ∀ x, 0 ≤ x → 0 ≤ f' x) : ∀ x, 0 ≤ x → 0 ≤ f x := by
  intro x hx
  have m : MonotoneOn f (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun y _ => (d y).continuousAt.continuousWithinAt)
    (fun y _ => (d y).differentiableAt.differentiableWithinAt)
    (fun y hy => by rw [(d y).deriv]; exact h y (by simpa using (interior_subset hy)))
  simpa [h0] using m self_mem_Ici hx hx

lemma sine_lower {u : ℝ} (hu : 0 ≤ u) : u - u^3/6 + u^5/120 - u^7/5040 ≤ Real.sin u := by
  have p (n : ℕ) (x : ℝ) := hasDerivAt_pow n x
  have s1 := climb (f := fun x => x - Real.sin x) (f' := fun x => 1 - Real.cos x)
    (fun x => (hasDerivAt_id x).sub (Real.hasDerivAt_sin x)) (by simp)
    (fun x _ => by linarith [Real.cos_le_one x])
  have c2 := climb (f := fun x => Real.cos x - 1 + x^2/2) (f' := fun x => x - Real.sin x)
    (fun x => HasDerivAt.congr_deriv (((Real.hasDerivAt_cos x).sub_const 1).add ((p 2 x).div_const 2)) (by norm_num; ring))
    (by simp) s1
  have s3 := climb (f := fun x => Real.sin x - x + x^3/6) (f' := fun x => Real.cos x - 1 + x^2/2)
    (fun x => HasDerivAt.congr_deriv (((Real.hasDerivAt_sin x).sub (hasDerivAt_id x)).add ((p 3 x).div_const 6)) (by norm_num; ring))
    (by simp) c2
  have c4 := climb (f := fun x => 1 - x^2/2 + x^4/24 - Real.cos x) (f' := fun x => Real.sin x - x + x^3/6)
    (fun x => HasDerivAt.congr_deriv (((((p 2 x).div_const 2).const_sub 1).add ((p 4 x).div_const 24)).sub (Real.hasDerivAt_cos x)) (by norm_num; ring))
    (by simp) s3
  have s5 := climb (f := fun x => x - x^3/6 + x^5/120 - Real.sin x) (f' := fun x => 1 - x^2/2 + x^4/24 - Real.cos x)
    (fun x => HasDerivAt.congr_deriv ((((hasDerivAt_id x).sub ((p 3 x).div_const 6)).add ((p 5 x).div_const 120)).sub (Real.hasDerivAt_sin x)) (by norm_num; ring))
    (by simp) c4
  have c6 := climb (f := fun x => Real.cos x - 1 + x^2/2 - x^4/24 + x^6/720) (f' := fun x => x - x^3/6 + x^5/120 - Real.sin x)
    (fun x => HasDerivAt.congr_deriv (((((Real.hasDerivAt_cos x).sub_const 1).add ((p 2 x).div_const 2)).sub ((p 4 x).div_const 24)).add ((p 6 x).div_const 720)) (by norm_num; ring))
    (by simp) s5
  have s7 := climb (f := fun x => Real.sin x - x + x^3/6 - x^5/120 + x^7/5040) (f' := fun x => Real.cos x - 1 + x^2/2 - x^4/24 + x^6/720)
    (fun x => HasDerivAt.congr_deriv (((((Real.hasDerivAt_sin x).sub (hasDerivAt_id x)).add ((p 3 x).div_const 6)).sub ((p 5 x).div_const 120)).add ((p 7 x).div_const 5040)) (by norm_num; ring))
    (by simp) c6
  linarith [s7 u hu]

lemma G_lower : 1 - π^2/18 + π^4/600 - π^6/35280 ≤ G := by
  have d (u : ℝ) : HasDerivAt (fun u : ℝ => u - u^3/18 + u^5/600 - u^7/35280)
      (1 - u^2/6 + u^4/120 - u^6/5040) u := by
    refine HasDerivAt.congr_deriv ((((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 18)).add
      ((hasDerivAt_pow 5 u).div_const 600)).sub ((hasDerivAt_pow 7 u).div_const 35280)) ?_
    norm_num; ring
  have i1 : IntervalIntegrable (fun u : ℝ => 1 - u^2/6 + u^4/120 - u^6/5040) volume 0 π :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h := intervalIntegral.integral_mono_on_of_le_Ioo Real.pi_pos.le i1 quot_int (fun u hu => by
    rw [le_div_iff₀ hu.1]
    linarith [sine_lower hu.1.le])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => d u) i1] at h
  calc _ = 1/π * (π - π^3/18 + π^5/600 - π^7/35280 - (0 - 0^3/18 + 0^5/600 - 0^7/35280)) := by
        field_simp; ring
    _ ≤ _ := by unfold G; gcongr

lemma G_big : 0.58 < G := by
  refine lt_of_lt_of_le ?_ G_lower
  have l := Real.pi_gt_d4
  have u := Real.pi_lt_d4
  have p1 : π^2 ≤ 9.87 := by nlinarith
  have p2 : 9.869 ≤ π^2 := by nlinarith
  have p4 : 9.869^2 ≤ π^4 := by nlinarith
  have p6 : π^6 ≤ 9.87^3 := by
    calc π^6 = (π^2)^3 := by ring
      _ ≤ _ := by gcongr
  norm_num at *
  linarith

/-- ana.fourier-pointwise.gibbs.proof. The maximum is over all real `x`. The closing remark of the
statement is proved for all large `N`: the height, and the place of every maximum in `[0,1)`. -/
theorem gibbs :
    (∀ (N : ℕ) (x : ℝ), S (fun x => (w x : ℂ)) N x =
      ((∑ k ∈ Finset.Icc 1 N, Real.sin (2 * π * k * x) / (π * k) : ℝ) : ℂ)) ∧
    (∀ x, Tendsto (fun N => S (fun x => (w x : ℂ)) N x) atTop (𝓝 (w x : ℂ))) ∧
    Tendsto (fun N : ℕ => S (fun x => (w x : ℂ)) N (1/(2*N+1))) atTop (𝓝 (G : ℂ)) ∧
    (∃ M : ℕ → ℝ, (∀ N, IsGreatest (range fun x => (S (fun x => (w x : ℂ)) N x).re) (M N)) ∧
      Tendsto M atTop (𝓝 G)) ∧
    0.58 < G ∧ (∀ x, w x < 1/2) ∧
    (∀ᶠ N : ℕ in atTop, (∃ x, 0.58 < (S (fun x => (w x : ℂ)) N x).re) ∧
      ∀ x, 0 ≤ x → x < 1 → (∀ y, (S (fun x => (w x : ℂ)) N y).re ≤ (S (fun x => (w x : ℂ)) N x).re) →
        0 < x ∧ x ≤ 1/(2*N+1)) := by
  have dz : Tendsto (fun N : ℕ => 1 / (2*N+1 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)))
  have low : Tendsto (fun N : ℕ => J N - 1/(2*N+1)) atTop (𝓝 G) := by simpa using J_lim.sub dz
  have high : Tendsto (fun N : ℕ => max (1/2) (J N)) atTop (𝓝 G) := by
    have := (tendsto_const_nhds (x := (1/2:ℝ))).max J_lim
    rwa [max_eq_right (by have := G_big; norm_num at *; linarith)] at this
  choose M hM using greatest
  have first (N : ℕ) : J N - 1/(2*N+1) ≤ M N := by rw [← at_first]; exact (hM N).2 ⟨_, rfl⟩
  have last (N : ℕ) : M N ≤ max (1/2) (J N) := by
    obtain ⟨x, hx⟩ := (hM N).1; rw [← hx]; exact upper N x
  simp only [partialSum, Complex.ofReal_re]
  refine ⟨fun N x => ?_, fun x => ?_, ?_, ⟨M, hM, tendsto_of_tendsto_of_tendsto_of_le_of_le low high first last⟩,
    G_big, w_lt, ?_⟩
  · congr 1
    rw [sum_shift, s, sines, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast; rw [div_div, mul_comm π]
  · exact (Complex.continuous_ofReal.tendsto _).comp (converge x)
  · have : Tendsto (fun N : ℕ => s N (1/(2*N+1))) atTop (𝓝 G) := by simpa only [at_first] using low
    exact (Complex.continuous_ofReal.tendsto _).comp this
  · filter_upwards [low.eventually (lt_mem_nhds G_big)] with N hN
    refine ⟨⟨1/(2*N+1), by rwa [at_first]⟩, fun x h0 h1 hx => ?_⟩
    have top := hx (1/(2*N+1))
    rw [at_first] at top
    have half : x ≤ 1/2 := by
      by_contra h
      have := right_half N (not_le.mp h).le h1.le
      norm_num at *; linarith
    have := (left_half N h0 half).2
    refine ⟨h0.lt_of_ne' ?_, by linarith⟩
    rintro rfl
    have : s N 0 = 0 := by simp [s, sines]
    norm_num at *; linarith

/-- The word "always" in the closing remark fails for small `N`: the first sum stays below 0.32. -/
theorem first_sum_small (x : ℝ) : (S (fun x => (w x : ℂ)) 1 x).re < 0.32 := by
  rw [partialSum, Complex.ofReal_re]
  have : s 1 x = Real.sin (2 * π * x) / π := by simp [s, sines]
  rw [this, div_lt_iff₀ Real.pi_pos]
  have := Real.sin_le_one (2*π*x)
  have := Real.pi_gt_d4
  norm_num at *; linarith

end Arche.Lessons.FourierPointwise.Gibbs
