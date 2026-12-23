import Mathlib
import Arche.Lessons.Approximation.Jackson
import Arche.Lessons.Equidistribution.Koksma
open Filter Topology MeasureTheory Set
open scoped Real ComplexConjugate
noncomputable section
namespace Arche.Lessons.Equidistribution.ErdosTuran
open Arche.Lessons.Equidistribution.Koksma
open Arche.Lessons.Approximation.Jackson (Band K mass moment bandK evenK estimates fold)

/-- `S_h`, the average of the waves of frequency `h` over the points. -/
def S (x : ℕ → ℝ) (N h : ℕ) : ℂ :=
  (∑ n ∈ Finset.range N, Complex.exp (2*π*Complex.I*h*x n)) / N

/-- The counting error continued with the period `1`. -/
def Per (x : ℕ → ℝ) (N : ℕ) (t : ℝ) : ℝ := (∑ n ∈ Finset.range N, (⌈t - x n⌉ : ℝ))/N - t

variable {x : ℕ → ℝ} {N : ℕ}

lemma per_eq (hx : ∀ n < N, x n ∈ Ico (0:ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Per x N t = Delta x N t := by
  unfold Per Delta
  rw [← Finset.sum_boole]
  congr 2
  apply Finset.sum_congr rfl
  intro n hn
  have := hx n (Finset.mem_range.mp hn)
  split_ifs with h
  · exact_mod_cast Int.ceil_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith [ht.2,this.1]⟩
  · exact_mod_cast Int.ceil_eq_iff.mpr ⟨by push_cast; linarith [ht.1,this.2], by push_cast; linarith⟩

lemma per_int (hN : 0 < N) (t : ℝ) (k : ℤ) : Per x N (t+k) = Per x N t := by
  have hN' : (N:ℝ) ≠ 0 := by positivity
  unfold Per
  have (n : ℕ) : (⌈t + k - x n⌉:ℝ) = ⌈t - x n⌉ + k := by
    rw [show t + k - x n = t - x n + k by ring, Int.ceil_add_intCast]
    push_cast; rfl
  simp_rw [this]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp
  ring

lemma per_periodic (hN : 0 < N) : Function.Periodic (Per x N) 1 := fun t => by
  simpa using per_int (x := x) hN t 1

lemma per_fract (hN : 0 < N) (hx : ∀ n < N, x n ∈ Ico (0:ℝ) 1) (t : ℝ) :
    Per x N t = Delta x N (Int.fract t) := by
  rw [← per_eq hx ⟨Int.fract_nonneg t,(Int.fract_lt_one t).le⟩]
  conv_lhs => rw [← Int.fract_add_floor t]
  exact per_int hN _ _

/-- Otherwise than by jumps upwards, `Δ` falls with the slope `-1`. -/
lemma slope {s t : ℝ} (h : s ≤ t) : Per x N s - (t-s) ≤ Per x N t := by
  have : (∑ n ∈ Finset.range N, (⌈s - x n⌉ : ℝ))/N ≤ (∑ n ∈ Finset.range N, (⌈t - x n⌉ : ℝ))/N := by
    gcongr
  unfold Per
  linarith

lemma delta_diff {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    |Delta x N t - Delta x N s| ≤ 1 := by
  rcases le_total s t with h | h
  · rw [← err_eq x N h]
    exact err_le_one hs.1 h ht.2
  · rw [abs_sub_comm, ← err_eq x N h]
    exact err_le_one ht.1 h hs.2

lemma per_diff (hN : 0 < N) (hx : ∀ n < N, x n ∈ Ico (0:ℝ) 1) (s t : ℝ) :
    |Per x N t - Per x N s| ≤ 1 := by
  rw [per_fract hN hx, per_fract hN hx]
  exact delta_diff ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩ ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩

lemma per_meas : Measurable (Per x N) := by unfold Per; fun_prop

/-- Bounded measurable functions are integrable on intervals. -/
lemma ii {g : ℝ → ℝ} (hg : Measurable g) (C : ℝ) (hb : ∀ t, |g t| ≤ C) (a b : ℝ) :
    IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff]
  exact Measure.integrableOn_of_bounded (M := C) (by simp) hg.aestronglyMeasurable
    (.of_forall hb)

lemma iiC {g : ℝ → ℝ} (hg : Measurable g) (C : ℝ) (hb : ∀ t, |g t| ≤ C) (a b : ℝ) :
    IntervalIntegrable (fun t => (g t : ℂ)) volume a b := by
  have := ii hg C hb a b
  rw [intervalIntegrable_iff] at this ⊢
  exact Integrable.ofReal this

lemma per_abs (hN : 0 < N) (hx : ∀ n < N, x n ∈ Ico (0:ℝ) 1) (t : ℝ) : |Per x N t| ≤ 1 := by
  rw [per_fract hN hx]
  exact delta_abs_le_one ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩

/-- The mean of `Δ`. -/
def c (x : ℕ → ℝ) (N : ℕ) : ℝ := ∫ t in (0:ℝ)..1, Per x N t

/-- `Δ - c`. -/
def P (x : ℕ → ℝ) (N : ℕ) (t : ℝ) : ℝ := Per x N t - c x N

/-- `M = sup |Δ-c|`. -/
def M (x : ℕ → ℝ) (N : ℕ) : ℝ := sSup (range fun t => |P x N t|)

lemma P_le_one (hN : 0 < N) (hx : ∀ n < N, x n ∈ Ico (0:ℝ) 1) (t : ℝ) : |P x N t| ≤ 1 := by
  have i := ii (per_meas (x := x) (N := N)) 1 (per_abs hN hx) 0 1
  have e : P x N t = ∫ s in (0:ℝ)..1, (Per x N t - Per x N s) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const i]
    simp [P, c]
  rw [e, ← Real.norm_eq_abs]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1) (C := 1)
    (f := fun s => Per x N t - Per x N s) (fun s _ => per_diff hN hx s t)

lemma P_le_M (hN : 0 < N) (hx : ∀ n < N, x n ∈ Ico (0:ℝ) 1) (t : ℝ) : |P x N t| ≤ M x N :=
  le_csSup ⟨1, by rintro _ ⟨s,rfl⟩; exact P_le_one hN hx s⟩ ⟨t,rfl⟩

lemma M_le_one (hN : 0 < N) (hx : ∀ n < N, x n ∈ Ico (0:ℝ) 1) : M x N ≤ 1 :=
  csSup_le (range_nonempty _) (by rintro _ ⟨s,rfl⟩; exact P_le_one hN hx s)

lemma disc_le_M (hN : 0 < N) (hx : ∀ n < N, x n ∈ Ico (0:ℝ) 1) : disc x N ≤ 2*M x N := by
  apply disc_le
  intro a b ha hab hb
  have e : Delta x N b - Delta x N a = P x N b - P x N a := by
    rw [P, P, per_eq hx ⟨ha.trans hab.le,hb⟩, per_eq hx ⟨ha,hab.le.trans hb⟩]
    ring
  rw [e, two_mul]
  exact (abs_sub _ _).trans (add_le_add (P_le_M hN hx _) (P_le_M hN hx _))

lemma P_meas : Measurable (P x N) := per_meas.sub_const _

/-! ### Step 1: the kernel of Jackson's theorem -/

/-- The kernel `J`, normalised to the integral `1`. -/
def J (m : ℕ) (t : ℝ) : ℝ := K m t/(2*mass m)

variable {m : ℕ}

/-- nt.equidistribution.erdos-turan.proof, step 1. -/
theorem kernel (hm : 1 ≤ m) : Continuous (J m) ∧ (∀ t, 0 ≤ J m t) ∧ (∀ t, J m (-t) = J m t) ∧
    (∫ t in -(1/2:ℝ)..1/2, J m t) = 1 ∧ (∫ t in -(1/2:ℝ)..1/2, |t| * J m t) ≤ 7/m := by
  obtain ⟨p,q⟩ := estimates hm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have cK := (bandK m).cont
  have cJ : Continuous (J m) := cK.div_const _
  have eJ (t) : J m (-t) = J m t := by rw [J, evenK, J]
  refine ⟨cJ,fun t => div_nonneg (sq_nonneg _) (by positivity),eJ,?_,?_⟩
  · rw [fold _ cJ]
    simp_rw [eJ, J, ← add_div, ← two_mul]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul]
    exact div_self (by have := p.ne'; simp [mass] at this ⊢; exact this)
  · rw [fold (fun t => |t| * J m t) (continuous_abs.mul cJ)]
    have e : (∫ s in (0:ℝ)..1/2, |s| * J m s + |-s| * J m (-s)) =
        ∫ s in (0:ℝ)..1/2, (s * K m s)/mass m := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le (by norm_num)] at hs
      simp only [abs_neg, eJ, abs_of_nonneg hs.1]
      unfold J
      field_simp
      ring
    rw [e, intervalIntegral.integral_div]
    change moment m/mass m ≤ _
    rw [div_le_div_iff₀ p hm']
    linarith

/-- The cosine of frequency `h`. -/
def cs (h : ℕ) (t : ℝ) : ℝ := Real.cos (2*π*h*t)

lemma cs_cont (h : ℕ) : Continuous (cs h) := by unfold cs; fun_prop

lemma bandSum {n : ℕ} {u : ℝ → ℝ} (hu : Band n u) :
    ∃ b : ℕ → ℝ, ∀ t, u t = ∑ h ∈ Finset.range (n+1), b h * cs h t := by
  induction hu with
  | wave k hk =>
    refine ⟨fun h => if h = k.natAbs then 1 else 0,fun t => ?_⟩
    rw [Finset.sum_eq_single_of_mem k.natAbs (Finset.mem_range.mpr (by omega))
      (fun j _ hj => by simp only; rw [ite_eq_right hj, zero_mul])]
    simp only [ite_true, one_mul]
    unfold Arche.Lessons.Approximation.Jackson.c cs
    have e : ((k.natAbs:ℕ):ℝ) = |(k:ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [e]
    rcases abs_choice (k:ℝ) with a | a <;> rw [a]
    · ring_nf
    · rw [show 2*π*(-(k:ℝ))*t = -(k*(2*π*t)) by ring, Real.cos_neg]
  | add _ _ ih jh =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨d,hd⟩ := jh
    exact ⟨fun h => b h + d h,fun t => by
      simp only
      rw [hb, hd, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring⟩
  | scale a _ ih =>
    obtain ⟨b,hb⟩ := ih
    exact ⟨fun h => a * b h,fun t => by
      simp only
      rw [hb, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring⟩

lemma cosZero {k : ℤ} (hk : k ≠ 0) : ∫ t in -(1/2:ℝ)..1/2, Real.cos (2*π*k*t) = 0 := by
  have h0 : 2*π*(k:ℝ) ≠ 0 := by have := Real.pi_ne_zero; simp [hk, this]
  rw [intervalIntegral.integral_comp_mul_left (fun t => Real.cos t) h0, integral_cos,
    show 2*π*(k:ℝ)*(1/2) = k*π by ring, show 2*π*(k:ℝ)*(-(1/2)) = -(k*π) by ring, Real.sin_neg,
    Real.sin_int_mul_pi]
  simp

lemma csProd (j h : ℕ) : ∫ t in -(1/2:ℝ)..1/2, cs j t * cs h t =
    1/2 * ((∫ t in -(1/2:ℝ)..1/2, Real.cos (2*π*((j:ℤ)+h:ℤ)*t)) +
      ∫ t in -(1/2:ℝ)..1/2, Real.cos (2*π*((j:ℤ)-h:ℤ)*t)) := by
  rw [← intervalIntegral.integral_add
    ((by fun_prop : Continuous fun t : ℝ => Real.cos (2*π*((j:ℤ)+h:ℤ)*t)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t : ℝ => Real.cos (2*π*((j:ℤ)-h:ℤ)*t)).intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [cs]
  push_cast
  rw [show 2*π*((j:ℝ)+h)*t = 2*π*j*t+2*π*h*t by ring, show 2*π*((j:ℝ)-h)*t = 2*π*j*t-2*π*h*t by ring,
    Real.cos_add, Real.cos_sub]
  ring

/-- The Fourier coefficients of `J` are at most `1`, so those of its cosines are at most `2`. -/
lemma coeffBound (hm : 1 ≤ m) {n : ℕ} {b : ℕ → ℝ}
    (hb : ∀ t, J m t = ∑ h ∈ Finset.range (n+1), b h * cs h t) {h : ℕ} (h0 : 0 < h) (hn : h ≤ n) :
    |b h| ≤ 2 := by
  obtain ⟨cJ,pJ,_,oJ,_⟩ := kernel hm
  have e : ∫ t in -(1/2:ℝ)..1/2, J m t * cs h t = b h/2 := by
    have e1 : (fun t => J m t * cs h t) =
        fun t => ∑ j ∈ Finset.range (n+1), b j * (cs j t * cs h t) := by
      funext t; rw [hb, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    have i1 (j : ℕ) : IntervalIntegrable (fun t => b j * (cs j t * cs h t)) volume
        (-(1/2:ℝ)) (1/2) :=
      (continuous_const.mul ((cs_cont j).mul (cs_cont h))).intervalIntegrable _ _
    rw [e1, intervalIntegral.integral_finsetSum (fun j _ => i1 j),
      Finset.sum_eq_single_of_mem h (Finset.mem_range.mpr (by omega))]
    · rw [intervalIntegral.integral_const_mul, csProd, cosZero (by omega)]
      norm_num
      ring
    · intro j _ hj
      rw [intervalIntegral.integral_const_mul, csProd, cosZero (by omega), cosZero (by omega)]
      simp
  have l : |∫ t in -(1/2:ℝ)..1/2, J m t * cs h t| ≤ 1 := by
    refine le_trans ?_ oJ.le
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num) (.of_forall fun t _ => ?_)
      (cJ.intervalIntegrable _ _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pJ t)]
    exact mul_le_of_le_one_right (pJ t) (Real.abs_cos_le_one _)
  rw [e, abs_div, abs_two] at l
  linarith

/-! ### Step 2: the smoothed function is small -/

/-- The smoothed function `E`. -/
def E (x : ℕ → ℝ) (N m : ℕ) (y : ℝ) : ℝ := ∫ t in -(1/2:ℝ)..1/2, P x N (y+t) * J m t

/-- The wave `e^{-2πihs}`. -/
def G (h : ℕ) (s : ℝ) : ℂ := Complex.exp (-(2*π*Complex.I*h)*s)

lemma G_cont (h : ℕ) : Continuous (G h) := by unfold G; fun_prop
lemma G_norm (h : ℕ) (s : ℝ) : ‖G h s‖ = 1 := by
  rw [G, show -(2*π*Complex.I*h)*s = ((-(2*π*h*s):ℝ):ℂ)*Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]
lemma G_add (h : ℕ) (s t : ℝ) : G h (s+t) = G h s * G h t := by
  rw [G, G, G, ← Complex.exp_add]; congr 1; push_cast; ring
lemma G_one (h : ℕ) : G h 1 = 1 := by
  rw [G, Complex.exp_eq_one_iff]
  exact ⟨-h, by push_cast; ring⟩
lemma G_re (h : ℕ) (s : ℝ) : (G h s).re = cs h s := by
  rw [G, show -(2*π*Complex.I*h)*s = ((-(2*π*h*s):ℝ):ℂ)*Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg, cs]

lemma q_ne {h : ℕ} (h0 : 0 < h) : (-(2*π*Complex.I*h) : ℂ) ≠ 0 := by
  have := h0.ne'; simp [Real.pi_ne_zero, this]

lemma G_deriv {h : ℕ} (h0 : 0 < h) (s : ℝ) :
    HasDerivAt (fun s => G h s/(-(2*π*Complex.I*h))) (G h s) s := by
  have a : HasDerivAt (fun s : ℝ => (-(2*π*Complex.I*h) : ℂ)*(s:ℂ)) (-(2*π*Complex.I*h)) s := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (-(2*π*Complex.I*h) : ℂ)
  have b := a.cexp.div_const (-(2*π*Complex.I*h))
  rw [mul_div_cancel_right₀ _ (q_ne h0)] at b
  exact b

lemma G_int {h : ℕ} (h0 : 0 < h) (a b : ℝ) :
    ∫ s in a..b, G h s = (G h b - G h a)/(-(2*π*Complex.I*h)) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => G_deriv h0 s)
    ((G_cont h).intervalIntegrable _ _), sub_div]

/-- The function that is `1` for `s > a` and `0` otherwise. -/
lemma jump {h : ℕ} (h0 : 0 < h) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (fun s => (if a < s then (1:ℂ) else 0) * G h s) volume 0 1 ∧
    ∫ s in (0:ℝ)..1, (if a < s then (1:ℂ) else 0) * G h s =
      (1 - G h a)/(-(2*π*Complex.I*h)) := by
  have e : (fun s => (if a < s then (1:ℂ) else 0) * G h s) = (Ioi a).indicator (G h) := by
    ext s; simp [indicator]
  rw [e]
  constructor
  · rw [intervalIntegrable_iff]
    exact (intervalIntegrable_iff.mp ((G_cont h).intervalIntegrable _ _)).indicator measurableSet_Ioi
  · rw [← G_one h, ← G_int h0, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le ha.2, setIntegral_indicator measurableSet_Ioi]
    congr 2
    ext t
    simp only [mem_Ioc, mem_inter_iff, mem_Ioi]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨ha.1.trans_lt h.1,h.2⟩,h.1⟩⟩

/-- The function `s`. -/
lemma ramp {h : ℕ} (h0 : 0 < h) : ∫ s in (0:ℝ)..1, (s:ℂ) * G h s = 1/(-(2*π*Complex.I*h)) := by
  have d (s : ℝ) : HasDerivAt (fun s : ℝ => (s:ℂ) * (G h s/(-(2*π*Complex.I*h))))
      (G h s/(-(2*π*Complex.I*h)) + (s:ℂ) * G h s) s := by
    have := (Complex.ofRealCLM.hasDerivAt (x := s)).mul (G_deriv h0 s)
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] at this
    exact this
  have c1 : Continuous fun s => G h s/(-(2*π*Complex.I*h)) := (G_cont h).div_const _
  have c2 : Continuous fun s : ℝ => (s:ℂ) * G h s := Complex.continuous_ofReal.mul (G_cont h)
  have t := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun s _ => d s)
    ((c1.add c2).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
    intervalIntegral.integral_div, G_int h0, G_one, show G h 0 = 1 by simp [G]] at t
  simpa using t

/-- The Fourier coefficient of `Δ` is `conj S_h / (2πih)`. -/
lemma coefficient (hN : 0 < N) (hx : ∀ n < N, x n ∈ Ico (0:ℝ) 1) {h : ℕ} (h0 : 0 < h) :
    ∫ s in (0:ℝ)..1, (Per x N s : ℂ) * G h s = conj (S x N h)/(2*π*Complex.I*h) := by
  have hN' : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have e : ∫ s in (0:ℝ)..1, (Per x N s : ℂ) * G h s =
      ∫ s in (0:ℝ)..1, ((∑ n ∈ Finset.range N, (if x n < s then (1:ℂ) else 0) * G h s)/N
        - (s:ℂ) * G h s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    simp only
    rw [per_eq hx hs, Delta, ← Finset.sum_boole, ← Finset.sum_mul]
    have (n : ℕ) : ((if x n < s then (1:ℝ) else 0 : ℝ) : ℂ) = if x n < s then 1 else 0 := by
      split_ifs <;> simp
    rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
    simp_rw [this]
    ring
  have mem {n : ℕ} (hn : n ∈ Finset.range N) := Ico_subset_Icc_self (hx n (Finset.mem_range.mp hn))
  have i : IntervalIntegrable (fun s => ∑ n ∈ Finset.range N,
      (if x n < s then (1:ℂ) else 0) * G h s) volume 0 1 := by
    have := IntervalIntegrable.sum (Finset.range N)
      (f := fun n s => (if x n < s then (1:ℂ) else 0) * G h s) (fun n hn => (jump h0 (mem hn)).1)
    convert this using 1
    ext s; simp
  have i2 : IntervalIntegrable (fun s : ℝ => (s:ℂ) * G h s) volume 0 1 :=
    (Complex.continuous_ofReal.mul (G_cont h)).intervalIntegrable _ _
  rw [e, intervalIntegral.integral_sub (i.div_const _) i2, ramp h0,
    intervalIntegral.integral_div,
    intervalIntegral.integral_finsetSum (fun n hn => (jump h0 (mem hn)).1),
    Finset.sum_congr rfl (fun n hn => (jump h0 (mem hn)).2)]
  have cj : conj (S x N h) = (∑ n ∈ Finset.range N, G h (x n))/N := by
    rw [S, map_div₀, map_sum, Complex.conj_natCast]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Complex.exp_conj, G]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_natCast, map_ofNat]
    ring
  have q := q_ne h0
  have q' : (2*π*Complex.I*h : ℂ) ≠ 0 := neg_ne_zero.mp q
  rw [cj, ← Finset.sum_div, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  field_simp
  ring

lemma mean_zero (hN : 0 < N) (hx : ∀ n < N, x n ∈ Ico (0:ℝ) 1) (y : ℝ) :
    ∫ t in -(1/2:ℝ)..1/2, P x N (y+t) = 0 := by
  have p : Function.Periodic (P x N) 1 := fun t => by rw [P, per_periodic hN, P]
  rw [intervalIntegral.integral_comp_add_left (P x N) y,
    show y+1/2 = y+-(1/2)+1 by ring, p.intervalIntegral_add_eq _ 0, zero_add]
  unfold P
  rw [intervalIntegral.integral_sub (ii per_meas 1 (per_abs hN hx) _ _) intervalIntegrable_const]
  simp [c]

/-- One frequency of the smoothed function. -/
lemma frequency (hN : 0 < N) (hx : ∀ n < N, x n ∈ Ico (0:ℝ) 1) {h : ℕ} (h0 : 0 < h) (y : ℝ) :
    |∫ t in -(1/2:ℝ)..1/2, P x N (y+t) * cs h t| ≤ ‖S x N h‖/(2*π*h) := by
  let Q (s : ℝ) : ℂ := (P x N s : ℂ) * G h s
  have pQ : Function.Periodic Q 1 := fun t => by
    simp only [Q, P]
    rw [per_periodic hN, G_add, G_one, mul_one]
  have iP (a b : ℝ) : IntervalIntegrable (fun s => (Per x N s : ℂ) * G h s) volume a b :=
    (iiC per_meas 1 (per_abs hN hx) a b).mul_continuousOn (G_cont h).continuousOn
  have total : ∫ s in (0:ℝ)..1, Q s = conj (S x N h)/(2*π*Complex.I*h) := by
    have e : Q = fun s => (Per x N s : ℂ) * G h s - (c x N : ℂ) * G h s := by
      funext s; simp only [Q, P]; push_cast; ring
    have i2 : IntervalIntegrable (fun s : ℝ => (c x N : ℂ) * G h s) volume 0 1 :=
      (continuous_const.mul (G_cont h)).intervalIntegrable _ _
    simp only [e]
    rw [intervalIntegral.integral_sub (iP _ _) i2, coefficient hN hx h0,
      intervalIntegral.integral_const_mul, G_int h0, G_one, show G h 0 = 1 by simp [G]]
    simp
  have shift : ∫ t in -(1/2:ℝ)..1/2, (P x N (y+t) : ℂ) * G h t =
      G h (-y) * ∫ s in (0:ℝ)..1, Q s := by
    have : (fun t => (P x N (y+t) : ℂ) * G h t) = fun t => G h (-y) * Q (y+t) := by
      funext t
      simp only [Q]
      rw [mul_left_comm, ← G_add, neg_add_cancel_left]
    rw [this, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_left Q y,
      show y+1/2 = y+-(1/2)+1 by ring, pQ.intervalIntegral_add_eq _ 0, zero_add]
  have re : ∫ t in -(1/2:ℝ)..1/2, P x N (y+t) * cs h t =
      (∫ t in -(1/2:ℝ)..1/2, (P x N (y+t) : ℂ) * G h t).re := by
    have i : IntervalIntegrable (fun t => (P x N (y+t) : ℂ) * G h t) volume (-(1/2:ℝ)) (1/2) :=
      (iiC (P_meas.comp (measurable_const_add y)) 1 (fun t => P_le_one hN hx _) _ _).mul_continuousOn
        (G_cont h).continuousOn
    have := Complex.reCLM.intervalIntegral_comp_comm i
    simp only [Complex.reCLM_apply, Complex.re_ofReal_mul, G_re] at this
    exact this
  rw [re]
  refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
  rw [shift, total, norm_mul, G_norm, one_mul, norm_div, RCLike.norm_conj]
  congr 1
  simp [abs_of_pos Real.pi_pos]

/-- nt.equidistribution.erdos-turan.proof, step 2. -/
theorem small (hN : 0 < N) (hx : ∀ n < N, x n ∈ Ico (0:ℝ) 1) (hm : 1 ≤ m) {H : ℕ}
    (hH : 2*m-2 ≤ H) (y : ℝ) :
    |E x N m y| ≤ 1/π * ∑ h ∈ Finset.Icc 1 H, ‖S x N h‖/h := by
  obtain ⟨b,hb⟩ := bandSum (Band.scale (1/(2*mass m)) ((bandK m).mono hH))
  have hb' (t : ℝ) : J m t = ∑ h ∈ Finset.range (H+1), b h * cs h t := by
    rw [← hb, J]; ring
  have iP : IntervalIntegrable (fun t => P x N (y+t)) volume (-(1/2:ℝ)) (1/2) :=
    ii (P_meas.comp (measurable_const_add y)) 1 (fun t => P_le_one hN hx _) _ _
  have i (h : ℕ) : IntervalIntegrable (fun t => b h * (P x N (y+t) * cs h t)) volume
      (-(1/2:ℝ)) (1/2) := (iP.mul_continuousOn (cs_cont h).continuousOn).const_mul _
  have e : E x N m y = ∑ h ∈ Finset.Icc 1 H, b h * ∫ t in -(1/2:ℝ)..1/2, P x N (y+t) * cs h t := by
    have e1 : (fun t => P x N (y+t) * J m t) =
        fun t => ∑ h ∈ Finset.range (H+1), b h * (P x N (y+t) * cs h t) := by
      funext t; rw [hb', Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [E, e1, intervalIntegral.integral_finsetSum (fun h _ => i h), Finset.sum_range_succ',
      show Finset.Icc 1 H = (Finset.range H).image (·+1) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        exact ⟨fun h => ⟨k-1,by omega,by omega⟩,by rintro ⟨j,h,rfl⟩; omega⟩,
      Finset.sum_image (fun a _ b _ h => by simpa using h)]
    simp only [intervalIntegral.integral_const_mul]
    rw [show (fun t => P x N (y+t) * cs 0 t) = fun t => P x N (y+t) by funext t; simp [cs],
      mean_zero hN hx y, mul_zero, add_zero]
  rw [e, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h hh => ?_)
  rw [Finset.mem_Icc] at hh
  rw [abs_mul]
  refine (mul_le_mul (coeffBound hm hb' (by omega) hh.2) (frequency hN hx (by omega) y)
    (abs_nonneg _) zero_le_two).trans (le_of_eq ?_)
  have := Real.pi_ne_zero
  have : (h:ℝ) ≠ 0 := by have : h ≠ 0 := by omega
                         exact_mod_cast this
  field_simp

/-! ### Step 3: the smoothed function is large -/

/-- A function that is at least `δ + σt` near `0` and at least `-M` elsewhere has a large average. -/
lemma average (hm : 1 ≤ m) {φ : ℝ → ℝ} (mφ : Measurable φ) (bφ : ∀ t, |φ t| ≤ 1) {δ B : ℝ} (σ : ℝ)
    (h0 : 0 < δ) (hB : 0 ≤ B) (near : ∀ t, |t| ≤ δ → δ + σ*t ≤ φ t) (far : ∀ t, -B ≤ φ t) :
    δ - (δ+B)/δ*(7/m) ≤ ∫ t in -(1/2:ℝ)..1/2, φ t * J m t := by
  obtain ⟨cJ,pJ,eJ,oJ,aJ⟩ := kernel hm
  let o (t : ℝ) : ℝ := if |t| ≤ δ then σ*t else 0
  have mo : Measurable o := Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop))
    (by fun_prop) (by fun_prop)
  have io : IntervalIntegrable (fun t => o t * J m t) volume (-(1/2:ℝ)) (1/2) :=
    (ii mo (|σ| * δ) (fun t => by
      simp only [o]
      split_ifs with h
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
      · rw [abs_zero]; positivity) _ _).mul_continuousOn cJ.continuousOn
  -- J is even, so the odd part does not count
  have zero : ∫ t in -(1/2:ℝ)..1/2, o t * J m t = 0 := by
    have := intervalIntegral.integral_comp_neg (a := -(1/2:ℝ)) (b := 1/2) (fun t => o t * J m t)
    rw [neg_neg] at this
    have e : (fun t => o (-t) * J m (-t)) = fun t => -(o t * J m t) := by
      funext t
      simp only [o, abs_neg, eJ]
      split_ifs <;> ring
    rw [e, intervalIntegral.integral_neg] at this
    linarith
  have ia : IntervalIntegrable (fun t => |t| * J m t) volume (-(1/2:ℝ)) (1/2) :=
    (continuous_abs.mul cJ).intervalIntegrable _ _
  have iJ : IntervalIntegrable (J m) volume (-(1/2:ℝ)) (1/2) := cJ.intervalIntegrable _ _
  have low : ∫ t in -(1/2:ℝ)..1/2, (o t * J m t + (δ * J m t - (δ+B)/δ * (|t| * J m t))) ≤
      ∫ t in -(1/2:ℝ)..1/2, φ t * J m t := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      (io.add ((iJ.const_mul _).sub (ia.const_mul _)))
      ((ii mφ 1 bφ _ _).mul_continuousOn cJ.continuousOn)
    intro t _
    have g : o t + (δ - (δ+B)/δ*|t|) ≤ φ t := by
      have q : 0 ≤ (δ+B)/δ := by positivity
      simp only [o]
      split_ifs with h
      · linarith [near t h, mul_nonneg q (abs_nonneg t)]
      · have := mul_le_mul_of_nonneg_left (not_le.mp h).le q
        rw [div_mul_cancel₀ _ h0.ne'] at this
        linarith [far t]
    calc _ = (o t + (δ - (δ+B)/δ*|t|)) * J m t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right g (pJ t)
  rw [intervalIntegral.integral_add io ((iJ.const_mul _).sub (ia.const_mul _)), zero,
    intervalIntegral.integral_sub (iJ.const_mul _) (ia.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, oJ] at low
  have := mul_le_mul_of_nonneg_left aJ (show 0 ≤ (δ+B)/δ by positivity)
  linarith

/-- For each `M' < M` some value of `E` is large. -/
lemma largeAt (hN : 0 < N) (hx : ∀ n < N, x n ∈ Ico (0:ℝ) 1) (hm : 1 ≤ m) {M' : ℝ} (h0 : 0 < M')
    (h1 : M' < M x N) : ∃ y, M'/2 - (M'/2+M x N)/(M'/2)*(7/m) ≤ |E x N m y| := by
  obtain ⟨_,⟨x₀,rfl⟩,hx0⟩ := exists_lt_of_lt_csSup (range_nonempty _) h1
  simp only at hx0
  have Mn : 0 ≤ M x N := h0.le.trans h1.le
  have lo (t) := (abs_le.mp (P_le_M hN hx t)).1
  have hi (t) := (abs_le.mp (P_le_M hN hx t)).2
  rcases le_total 0 (P x N x₀) with s | s
  · rw [abs_of_nonneg s] at hx0
    refine ⟨x₀+M'/2,le_trans ?_ (le_abs_self _)⟩
    refine average hm (P_meas.comp (measurable_const_add _)) (fun t => P_le_one hN hx _) (-1)
      (by positivity) Mn (fun t ht => ?_) (fun t => lo _)
    have := slope (x := x) (N := N) (show x₀ ≤ x₀+M'/2+t by linarith [(abs_le.mp ht).1])
    change _ ≤ P x N (x₀+M'/2+t)
    unfold P at *
    linarith
  · rw [abs_of_nonpos s] at hx0
    refine ⟨x₀-M'/2,le_trans ?_ (neg_le_abs _)⟩
    rw [E, ← intervalIntegral.integral_neg]
    simp_rw [← neg_mul]
    refine average hm (P_meas.comp (measurable_const_add _)).neg
      (fun t => by rw [Pi.neg_apply, abs_neg]; exact P_le_one hN hx _) 1
      (by positivity) Mn (fun t ht => ?_) (fun t => neg_le_neg (hi _))
    have := slope (x := x) (N := N) (show x₀-M'/2+t ≤ x₀ by linarith [(abs_le.mp ht).2])
    change _ ≤ -P x N (x₀-M'/2+t)
    unfold P at *
    linarith

/-- nt.equidistribution.erdos-turan.proof, step 3: let `M'` tend to `M`. -/
theorem large (hN : 0 < N) (hx : ∀ n < N, x n ∈ Ico (0:ℝ) 1) (hm : 1 ≤ m) {B : ℝ}
    (hB : ∀ y, |E x N m y| ≤ B) : M x N/2 - 21/m ≤ B := by
  have Mn : 0 ≤ M x N := (abs_nonneg _).trans (P_le_M hN hx 0)
  rcases Mn.eq_or_lt with z | p
  · rw [← z]
    have : 0 ≤ B := (abs_nonneg _).trans (hB 0)
    have : (0:ℝ) ≤ 21/m := by positivity
    linarith
  have cont : ContinuousAt (fun s : ℝ => s/2 - (s/2+M x N)/(s/2)*(7/m)) (M x N) := by
    have : M x N/2 ≠ 0 := by positivity
    fun_prop (disch := assumption)
  have lim := cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (M x N)))
  have r := le_of_tendsto lim (b := B) (by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds p)] with s h1 h0
    obtain ⟨y,hy⟩ := largeAt hN hx hm h0 h1
    exact hy.trans (hB y))
  have e : (M x N/2+M x N)/(M x N/2)*(7/m) = 21/m := by field_simp; norm_num
  rwa [e] at r

/-- nt.equidistribution.erdos-turan.proof. The inequality of Erdős and Turán. -/
theorem erdosTuran (x : ℕ → ℝ) (N : ℕ) (hN : 0 < N) (hx : ∀ n < N, x n ∈ Ico (0:ℝ) 1)
    (H : ℕ) (_hH : 1 ≤ H) :
    disc x N ≤ 168/(H+1) + 4/π * ∑ h ∈ Finset.Icc 1 H, ‖S x N h‖/h := by
  let m := H/2+1
  have hm : 1 ≤ m := by omega
  have l := large hN hx hm (small hN hx hm (show 2*m-2 ≤ H by omega))
  have d := disc_le_M hN hx
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have q : (84:ℝ)/m ≤ 168/(H+1) := by
    rw [div_le_div_iff₀ hm' (by positivity)]
    have : (H:ℝ)+1 ≤ 2*m := by exact_mod_cast (show H+1 ≤ 2*m by omega)
    linarith
  have e : 4/π * ∑ h ∈ Finset.Icc 1 H, ‖S x N h‖/h =
      4*(1/π * ∑ h ∈ Finset.Icc 1 H, ‖S x N h‖/h) := by ring
  have e2 : (84:ℝ)/m = 4*(21/m) := by ring
  rw [e]
  linarith

end Arche.Lessons.Equidistribution.ErdosTuran
