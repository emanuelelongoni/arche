import Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved2.Shared

open MeasureTheory Arche.Lessons.FourierPointwise.Shared
open scoped Real
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved2.Fall

open Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved2.Shared

lemma first {n : ℤ} (hn : n ≠ 0) :
    (∫ x in (0:ℝ)..1, (x : ℂ) * wave (-n) x) = 1 / rate (-n) := by
  have d (x : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) x := by
    simpa using! Complex.ofRealCLM.hasDerivAt (x := x)
  rw [parts (neg_ne_zero.mpr hn) 0 1 (v := fun _ => 1) d continuous_const]
  simp [endpoint, wave_mean, hn]

def quartic (x : ℝ) : ℂ := (x : ℂ)^2 * (1-x)^2
def q1 (x : ℝ) : ℂ := 2*x - 6*(x:ℂ)^2 + 4*(x:ℂ)^3
def q2 (x : ℝ) : ℂ := 2 - 12*(x:ℂ) + 12*(x:ℂ)^2
def q3 (x : ℝ) : ℂ := 24*(x:ℂ) - 12

lemma derivatives (x : ℝ) :
    HasDerivAt quartic (q1 x) x ∧ HasDerivAt q1 (q2 x) x ∧
    HasDerivAt q2 (q3 x) x ∧ HasDerivAt q3 24 x := by
  have d : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by
    simpa using! Complex.ofRealCLM.hasDerivAt (x := x)
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert! (d.pow 2).mul ((d.const_sub 1).pow 2) using 1
    unfold q1
    simp only [Pi.pow_apply]
    ring
  · convert! ((d.const_mul 2).sub ((d.pow 2).const_mul 6)).add ((d.pow 3).const_mul 4) using 1
    unfold q2
    ring
  · convert! ((d.const_mul 12).const_sub 2).add ((d.pow 2).const_mul 12) using 1
    unfold q3
    ring
  · convert! (d.const_mul 24).sub_const 12 using 1
    ring

lemma fourth {n : ℤ} (hn : n ≠ 0) : coeff quartic n = -24 / rate (-n)^4 := by
  have h := neg_ne_zero.mpr hn
  unfold coeff
  rw [parts h 0 1 (u := quartic) (v := q1) (fun x => (derivatives x).1) (by unfold q1; fun_prop),
    parts h 0 1 (u := q1) (v := q2) (fun x => (derivatives x).2.1) (by unfold q2; fun_prop),
    parts h 0 1 (u := q2) (v := q3) (fun x => (derivatives x).2.2.1) (by unfold q3; fun_prop),
    parts h 0 1 (u := q3) (v := fun _ => 24) (fun x => (derivatives x).2.2.2) continuous_const,
    intervalIntegral.integral_const_mul, wave_mean]
  simp [quartic,q1,q2,q3,hn,endpoint]
  ring

def rect (x : ℝ) : ℂ := ↑|Real.sin (2*π*x)|
def sn (x : ℝ) : ℂ := Complex.sin (2*π*x)
def cs (x : ℝ) : ℂ := Complex.cos (2*π*x)

lemma sn_d (x : ℝ) : HasDerivAt sn (2*π*cs x) x := by
  have d := (((hasDerivAt_id' (x:ℂ)).const_mul (2*π : ℂ)).csin)
  have t : HasDerivAt (fun z : ℂ => Complex.sin (2*π*z)) (cs x * (2*π)) (x:ℂ) := by
    simpa only [cs,mul_one] using d
  rw [mul_comm]
  exact t.comp_ofReal

lemma cs_d (x : ℝ) : HasDerivAt cs (-(2*π)*sn x) x := by
  have d := (((hasDerivAt_id' (x:ℂ)).const_mul (2*π : ℂ)).ccos)
  have t : HasDerivAt (fun z : ℂ => Complex.cos (2*π*z)) (-(sn x) * (2*π)) (x:ℂ) := by
    simpa only [sn,mul_one,neg_mul] using d
  rw [neg_mul,mul_comm,← neg_mul]
  exact t.comp_ofReal

def piece (n : ℤ) := ∫ x in (0:ℝ)..1/2, sn x * wave (-n) x

lemma doubled (n : ℤ) : coeff rect n = (1 + wave (-n) (1/2)) * piece n := by
  have cont : Continuous (fun x => rect x * wave (-n) x) := by unfold rect; fun_prop
  have pos : (∫ x in (0:ℝ)..1/2, rect x * wave (-n) x) = piece n := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hx
    have h := Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg (by positivity : 0 ≤ 2*π) hx.1)
      (by nlinarith [mul_le_mul_of_nonneg_left hx.2 Real.pi_pos.le])
    dsimp only [rect,sn]
    rw [abs_of_nonneg h]
    push_cast
    rfl
  have turn (x : ℝ) : rect (x+1/2) = rect x := by
    simp only [rect,abs_neg,show 2*π*(x+1/2) = 2*π*x+π by ring, Real.sin_add_pi]
  have change := intervalIntegral.integral_comp_add_right (a := 0) (b := 1/2)
    (fun x => rect x * wave (-n) x) (1/2)
  rw [zero_add, show (1/2:ℝ) + 1/2 = 1 by norm_num] at change
  have step (x : ℝ) : rect (x+1/2) * wave (-n) (x+1/2) =
      wave (-n) (1/2) * (rect x * wave (-n) x) := by
    rw [turn]
    simp only [wave, Complex.ofReal_add, mul_add, Complex.exp_add]
    ring
  unfold coeff
  rw [← intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable 0 (1/2))
    (cont.intervalIntegrable (1/2) 1), ← change]
  simp_rw [step,intervalIntegral.integral_const_mul,pos]
  ring

lemma relation {n : ℤ} (hn : n ≠ 0) :
    ((n:ℂ)^2-1) * coeff rect n = if Even n then -2 / (π:ℂ) else 0 := by
  rw [doubled, half]
  split_ifs with he
  · have h := neg_ne_zero.mpr hn
    have r := rate_ne h
    have l := parts h 0 (1/2) (u := sn) (v := fun x => 2 * π * cs x) sn_d
      (by unfold cs; fun_prop)
    have k := parts h 0 (1/2) (u := cs) (v := fun x => -(2 * π) * sn x) cs_d
      (by unfold sn; fun_prop)
    have e : sn 0 = 0 ∧ sn (1/2) = 0 ∧ cs 0 = 1 ∧ cs (1/2) = -1 := by
      have z : (2 * (π:ℂ) * ((1/2:ℝ):ℂ)) = π := by push_cast; ring
      unfold sn cs
      rw [z]
      simp
    rw [e.1,e.2.1] at l
    rw [e.2.2.1,e.2.2.2,half,ite_eq_left he,wave_at] at k
    simp only [mul_assoc, intervalIntegral.integral_const_mul] at l k
    rw [k] at l
    have pn : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp at l
    have sqr : rate (-n)^2 = -4 * (π:ℂ)^2 * n^2 := by
      unfold rate
      push_cast
      rw [mul_pow,mul_pow,Complex.I_sq]
      ring
    rw [sqr] at l
    unfold piece
    field_simp
    apply mul_left_cancel₀ pn
    linear_combination -l / 2
  · ring

def bounded (f : ℝ → ℂ) (p : ℕ) :=
  ∃ M : ℝ, ∀ n : ℤ, |(n:ℝ)|^p * ‖coeff f n‖ ≤ M

lemma sharp {f : ℝ → ℂ} {p : ℕ} {a b : ℝ} (ha : 0 < a)
    (up : ∀ n : ℤ, 2 ≤ |(n:ℝ)| → |(n:ℝ)|^p * ‖coeff f n‖ ≤ b)
    (lo : ∀ n : ℤ, 2 ≤ |(n:ℝ)| → Even n → a ≤ |(n:ℝ)|^p * ‖coeff f n‖) :
    IsGreatest {k : ℕ | bounded f k} p := by
  constructor
  · obtain ⟨M,hM⟩ := ((Set.finite_Icc (-2:ℤ) 2).image
      (fun n : ℤ => |(n:ℝ)|^p * ‖coeff f n‖)).bddAbove
    refine ⟨max M b, fun n => ?_⟩
    by_cases h : 2 ≤ |(n:ℝ)|
    · exact le_max_of_le_right (up n h)
    have h' : |n| < 2 := by exact_mod_cast not_le.mp h
    exact le_max_of_le_left (hM (Set.mem_image_of_mem _ (abs_le.mp h'.le)))
  · rintro k ⟨M,hM⟩
    by_contra! h
    obtain ⟨m,hm⟩ := exists_int_gt (max (M / a) 1)
    have n : 2 ≤ |((m+m:ℤ):ℝ)| := by
      push_cast
      exact le_trans (by linarith [(max_lt_iff.mp hm).2]) (le_abs_self _)
    have gt : M < |((m+m:ℤ):ℝ)| * a := by
      rw [← div_lt_iff₀ ha]
      push_cast
      exact lt_of_lt_of_le (by linarith [max_lt_iff.mp hm]) (le_abs_self _)
    have i := lo (m+m) n ⟨m,rfl⟩
    refine (not_lt.mpr (hM (m+m))) (gt.trans_le ?_)
    calc
      _ ≤ |((m+m:ℤ):ℝ)| * (|((m+m:ℤ):ℝ)|^p * ‖coeff f (m+m)‖) :=
        mul_le_mul_of_nonneg_left i (abs_nonneg _)
      _ = |((m+m:ℤ):ℝ)|^(p+1) * ‖coeff f (m+m)‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith) h) (norm_nonneg _)

lemma sharp_exact {f : ℝ → ℂ} {p : ℕ} {a : ℝ} (ha : 0 < a)
    (e : ∀ n : ℤ, n ≠ 0 → |(n:ℝ)|^p * ‖coeff f n‖ = a) :
    IsGreatest {k : ℕ | bounded f k} p := by
  have hn (n : ℤ) (h : 2 ≤ |(n:ℝ)|) : n ≠ 0 := by intro z; norm_num [z] at h
  exact sharp ha (b := a) (fun n h => (e n (hn n h)).le) (fun n h _ => (e n (hn n h)).ge)

lemma norm_rate (n : ℤ) : ‖rate (-n)‖ = 2*π*|(n:ℝ)| := by
  simp [rate]

lemma ramp_sharp : IsGreatest {k : ℕ | bounded (fun x => (x:ℂ)) k} 1 := by
  apply sharp_exact (a := 1/(2*π)) (by positivity)
  intro n hn
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  rw [coeff, first hn, norm_div, norm_one, norm_rate, pow_one]
  field_simp

lemma quartic_sharp : IsGreatest {k : ℕ | bounded quartic k} 4 := by
  apply sharp_exact (a := 24/(2*π)^4) (by positivity)
  intro n hn
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  rw [fourth hn, norm_div, norm_neg, norm_pow, norm_rate]
  norm_num
  field_simp

lemma rect_norm (n : ℤ) (hn : 2 ≤ |(n:ℝ)|) :
    (|(n:ℝ)|^2 - 1) * ‖coeff rect n‖ = if Even n then 2 / π else 0 := by
  have nz : n ≠ 0 := by intro z; norm_num [z] at hn
  have h := congrArg norm (relation nz)
  have e : ‖(n:ℂ)^2 - 1‖ = |(n:ℝ)|^2 - 1 := by
    rw [show (n:ℂ)^2 - 1 = (((n:ℝ)^2-1:ℝ):ℂ) by push_cast; rfl,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by nlinarith [sq_abs (n:ℝ)]),sq_abs]
  rw [norm_mul,e] at h
  split_ifs at h ⊢ <;> simpa [norm_div,Real.pi_pos.le] using h

lemma rect_sharp : IsGreatest {k : ℕ | bounded rect k} 2 := by
  refine sharp (a := 2/π) (b := 4/π) (by positivity) ?_ ?_
  · intro n hn
    have e := rect_norm n hn
    have k : (|(n:ℝ)|^2-1)*‖coeff rect n‖ ≤ 2/π := by
      rw [e]
      split_ifs <;> first | exact le_rfl | positivity
    have u : |(n:ℝ)|^2 ≤ 2 * (|(n:ℝ)|^2-1) := by nlinarith
    have v := mul_le_mul_of_nonneg_right u (norm_nonneg (coeff rect n))
    rw [show (4:ℝ)/π = 2*(2/π) by ring]
    linarith
  · intro n hn he
    have e := rect_norm n hn
    rw [ite_eq_left he] at e
    linarith [norm_nonneg (coeff rect n)]

/-- The periodic extension uses the fractional part. Values at the endpoint
of the integration interval do not affect any Fourier coefficient. -/
def repeatOnCircle (f : ℝ → ℂ) (x : ℝ) := f (Int.fract x)

lemma extend (f : ℝ → ℂ) :
    Function.Periodic (repeatOnCircle f) 1 ∧
    Set.EqOn (repeatOnCircle f) f (Set.Ico 0 1) ∧
    coeff (repeatOnCircle f) = coeff f := by
  refine ⟨fun x => by simp [repeatOnCircle], fun x hx => by
    simp only [repeatOnCircle, Int.fract_eq_self.mpr hx], ?_⟩
  funext n
  unfold coeff
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  simp only [repeatOnCircle,Int.fract_eq_self.mpr ⟨hx.1.le,hx.2⟩]

theorem power_of_fall :
    IsGreatest {k : ℕ | bounded (repeatOnCircle (fun x => (x:ℂ))) k} 1 ∧
    IsGreatest {k : ℕ | bounded (repeatOnCircle rect) k} 2 ∧
    IsGreatest {k : ℕ | bounded (repeatOnCircle quartic) k} 4 := by
  have e (f : ℝ → ℂ) : bounded (repeatOnCircle f) = bounded f := by
    funext k
    unfold bounded
    rw [(extend f).2.2]
  simp only [e]
  exact ⟨ramp_sharp,rect_sharp,quartic_sharp⟩

end Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved2.Fall

