import Mathlib
import Arche.Lessons.Contractions.Gronwall
import Arche.Lessons.Univalent.SharedB

open Set Filter Metric Topology Complex MeasureTheory Asymptotics
open scoped ComplexConjugate
noncomputable section
namespace Arche.Lessons.Univalent.Equation
open Defs SharedB Arche.Lessons.Contractions

variable {K : ℝ → ℂ} {T r t : ℝ} {z w v : ℂ} {g : ℝ → ℂ → ℂ}

/-- The factor in the equation. -/
def P (w : ℂ) : ℂ := (1 + w) / (1 - w)

lemma ne_of (hw : ‖w‖ < 1) : 1 - w ≠ 0 := fun e => by
  rw [← sub_eq_zero.mp e,norm_one] at hw; exact lt_irrefl _ hw

lemma P_re (hw : ‖w‖ < 1) : 0 ≤ (P w).re := (cayley_re (mem_D.mpr hw)).le

lemma low (hw : ‖w‖ ≤ r) : 1 - r ≤ ‖1 - w‖ := by
  have := norm_sub_norm_le (1:ℂ) w
  rw [norm_one] at this; linarith

lemma P_bound (hr : r < 1) (hw : ‖w‖ ≤ r) : ‖P w‖ ≤ 2 / (1-r) := by
  rw [P,norm_div]
  have : ‖1 + w‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  exact div_le_div₀ (by norm_num) this (by linarith) (low hw)

lemma P_lip (hr : r < 1) (hw : ‖w‖ ≤ r) (hv : ‖v‖ ≤ r) :
    ‖P w - P v‖ ≤ 2 / (1-r)^2 * ‖w - v‖ := by
  have a := ne_of (hw.trans_lt hr)
  have b := ne_of (hv.trans_lt hr)
  have e : P w - P v = 2*(w-v) / ((1-w)*(1-v)) := by unfold P; field_simp; ring
  rw [e,norm_div,norm_mul,norm_mul,Complex.norm_ofNat,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_left (by positivity) (pow_pos (by linarith) 2)
  rw [sq]
  exact mul_le_mul (low hw) (low hv) (by linarith) (norm_nonneg _)

lemma exp_lip {u v : ℂ} (hu : 0 ≤ u.re) (hv : 0 ≤ v.re) : ‖exp (-u) - exp (-v)‖ ≤ ‖u - v‖ := by
  have d : ∀ x ∈ {x : ℂ | 0 ≤ x.re}, HasDerivWithinAt (fun x : ℂ => exp (-x)) (-exp (-x))
      {x : ℂ | 0 ≤ x.re} x := fun x _ => by
    simpa using ((hasDerivAt_id x).neg.cexp).hasDerivWithinAt
  have := (convex_halfSpace_re_ge 0).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := 1) d (fun x hx => by
      rw [norm_neg,norm_exp,neg_re]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)) hv hu
  simpa using this

/-- An integral of holomorphic functions is holomorphic. -/
lemma hol {F : ℂ → ℝ → ℂ} {a b : ℝ} (ab : a ≤ b) (cs : ∀ z ∈ D, ContinuousOn (F z) (Icc a b))
    (dz : ∀ s ∈ Icc a b, DifferentiableOn ℂ (fun z => F z s) D)
    (bd : ∀ r < 1, ∃ M, ∀ s ∈ Icc a b, ∀ z, ‖z‖ ≤ r → ‖F z s‖ ≤ M) :
    DifferentiableOn ℂ (fun z => ∫ s in a..b, F z s) D := by
  intro z hz
  obtain ⟨r,zr,r1⟩ := exists_between (mem_D.mp hz)
  obtain ⟨M,hM⟩ := bd r r1
  let δ := (r-‖z‖)/2
  have δ0 : 0 < δ := by simp only [δ]; linarith
  have inb (x) (hx : x ∈ ball z δ) (y) (hy : y ∈ closedBall x δ) : ‖y‖ ≤ r := by
    have h1 := mem_ball_iff_norm.mp hx
    have h2 := mem_closedBall_iff_norm.mp hy
    have : ‖y‖ ≤ ‖y-x‖ + ‖x-z‖ + ‖z‖ := by
      calc ‖y‖ = ‖(y-x)+(x-z)+z‖ := by congr 1; ring
        _ ≤ _ := norm_add₃_le
    simp only [δ] at h1 h2; linarith
  have sub (x) (hx : x ∈ ball z δ) : x ∈ D :=
    mem_D.mpr ((inb x hx x (mem_closedBall_self δ0.le)).trans_lt r1)
  have cz := cs z hz
  have int (x) (hx : x ∈ D) : IntervalIntegrable (F x) volume a b :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ab]; exact cs x hx)
  have meas (x) (hx : x ∈ D) := (intervalIntegrable_iff.mp (int x hx)).aestronglyMeasurable
  have dv (s) (hs : s ∈ Icc a b) (x) (hx : x ∈ ball z δ) :
      HasDerivAt (fun z => F z s) (deriv (fun z => F z s) x) x :=
    ((dz s hs).differentiableAt (nhds_D (sub x hx))).hasDerivAt
  have I := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := F) (F' := fun x s => deriv (fun z => F z s) x) (x₀ := z) (a := a) (b := b)
    (bound := fun _ => M/δ) (ball_mem_nhds z δ0)
    (by filter_upwards [ball_mem_nhds z δ0] with x hx using meas x (sub x hx))
    (int z hz) ?_ ?_ intervalIntegrable_const ?_
  · exact I.2.differentiableAt.differentiableWithinAt
  · -- the derivative is a limit of difference quotients
    let h := fun n : ℕ => ((δ/2/(n+1) : ℝ) : ℂ)
    have hn (n : ℕ) : z + h n ∈ ball z δ ∧ h n ≠ 0 := by
      have p : 0 < δ/2/(n+1) := by positivity
      refine ⟨?_,ofReal_ne_zero.mpr p.ne'⟩
      rw [mem_ball_iff_norm,add_sub_cancel_left,Complex.norm_real,Real.norm_of_nonneg p.le]
      calc δ/2/(n+1) ≤ δ/2 := div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        _ < δ := by linarith
    have lim : Tendsto h atTop (𝓝[≠] 0) := by
      apply tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => (hn n).2⟩
      have : Tendsto (fun n : ℕ => δ/2/((n:ℝ)+1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact (continuous_ofReal.tendsto 0).comp this
    apply aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (f := fun n s => (h n)⁻¹ • (F (z + h n) s - F z s))
    · intro n
      exact ((meas _ (sub _ (hn n).1)).sub
        (meas z hz)).const_smul (h n)⁻¹
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
      rw [uIoc_of_le ab] at hs
      exact (dv s (Ioc_subset_Icc_self hs) z (mem_ball_self δ0)).tendsto_slope_zero.comp lim
  · refine Eventually.of_forall fun s hs x hx => ?_
    rw [uIoc_of_le ab] at hs
    apply norm_deriv_le_of_forall_mem_sphere_norm_le δ0
    · apply ((dz s (Ioc_subset_Icc_self hs)).mono fun y hy => ?_).diffContOnCl_ball
        (U := {y | ‖y‖ ≤ r}) (fun y hy => inb x hx y hy)
      exact mem_D.mpr (lt_of_le_of_lt hy r1)
    · intro y hy
      exact hM s (Ioc_subset_Icc_self hs) y (inb x hx y (sphere_subset_closedBall hy))
  · refine Eventually.of_forall fun s hs x hx => ?_
    rw [uIoc_of_le ab] at hs
    exact dv s (Ioc_subset_Icc_self hs) x hx

/-! ### Step 1: approximations -/

/-- What all approximations have in common. -/
structure Good (T : ℝ) (g : ℝ → ℂ → ℂ) : Prop where
  time : ∀ z ∈ D, ContinuousOn (fun t => g t z) (Icc 0 T)
  space : ∀ t ∈ Icc 0 T, DifferentiableOn ℂ (g t) D
  bound : ∀ t ∈ Icc 0 T, ∀ z ∈ D, ‖g t z‖ ≤ ‖z‖

/-- One step of the approximation. -/
def next (K : ℝ → ℂ) (g : ℝ → ℂ → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  z * exp (-∫ s in (0:ℝ)..t, P (K s * g s z))

lemma Good.arg (h : Good T g) (nK : ∀ t, ‖K t‖ = 1) (ht : t ∈ Icc 0 T) (hz : z ∈ D) :
    ‖K t * g t z‖ ≤ ‖z‖ := by
  rw [norm_mul,nK,one_mul]; exact h.bound t ht z hz

lemma Good.cont (h : Good T g) (cK : Continuous K) (nK : ∀ t, ‖K t‖ = 1) (hz : z ∈ D) :
    ContinuousOn (fun s => P (K s * g s z)) (Icc 0 T) := by
  have c := cK.continuousOn.mul (h.time z hz)
  exact (continuousOn_const.add c).div (continuousOn_const.sub c)
    fun s hs => ne_of ((h.arg nK hs hz).trans_lt (mem_D.mp hz))

lemma Good.int (h : Good T g) (cK : Continuous K) (nK : ∀ t, ‖K t‖ = 1) (hz : z ∈ D)
    (ht : t ∈ Icc 0 T) : IntervalIntegrable (fun s => P (K s * g s z)) volume 0 t :=
  Gronwall.integ (h.cont cK nK hz) ht

lemma Good.re (h : Good T g) (cK : Continuous K) (nK : ∀ t, ‖K t‖ = 1) (hz : z ∈ D)
    (ht : t ∈ Icc 0 T) : 0 ≤ (∫ s in (0:ℝ)..t, P (K s * g s z)).re := by
  have e : (∫ s in (0:ℝ)..t, P (K s * g s z)).re = ∫ s in (0:ℝ)..t, (P (K s * g s z)).re :=
    (reCLM.intervalIntegral_comp_comm (h.int cK nK hz ht)).symm
  rw [e]
  exact intervalIntegral.integral_nonneg ht.1 fun s hs => P_re
    ((h.arg nK ⟨hs.1,hs.2.trans ht.2⟩ hz).trans_lt (mem_D.mp hz))

lemma Good.next (h : Good T g) (cK : Continuous K) (nK : ∀ t, ‖K t‖ = 1) :
    Good T (next K g) := by
  refine ⟨fun z hz => ?_,fun t ht => ?_,fun t ht z hz => ?_⟩
  · exact continuousOn_const.mul (ContinuousOn.cexp (ContinuousOn.neg fun t ht =>
      (Gronwall.primitive (h.cont cK nK hz) ht).continuousWithinAt))
  · have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
    apply differentiableOn_id.mul (DifferentiableOn.cexp (DifferentiableOn.neg ?_))
    refine hol (F := fun z s => P (K s * g s z)) ht.1 (fun z hz => (h.cont cK nK hz).mono sub)
      (fun s hs => ?_) fun r hr => ⟨2/(1-r),fun s hs z hz => ?_⟩
    · have d := (h.space s (sub hs)).const_mul (K s)
      exact (d.const_add 1).div (d.const_sub 1)
        fun z hz => ne_of ((h.arg nK (sub hs) hz).trans_lt (mem_D.mp hz))
    · exact P_bound hr ((h.arg nK (sub hs) (mem_D.mpr (hz.trans_lt hr))).trans hz)
  · rw [Equation.next,norm_mul,norm_exp,neg_re]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (h.re cK nK hz ht)))

/-- The successive approximations. -/
def G (K : ℝ → ℂ) : ℕ → ℝ → ℂ → ℂ
  | 0 => fun _ z => z
  | n+1 => next K (G K n)

lemma G_good (T : ℝ) (cK : Continuous K) (nK : ∀ t, ‖K t‖ = 1) (n : ℕ) : Good T (G K n) := by
  induction n with
  | zero => exact ⟨fun _ _ => continuousOn_const,fun _ _ => differentiableOn_id,fun _ _ _ _ => le_rfl⟩
  | succ n ih => exact ih.next cK nK

/-- Two applications of `next` differ by the integral of the difference. -/
lemma next_diff {g₁ : ℝ → ℂ → ℂ} (h : Good T g) (h₁ : Good T g₁) (cK : Continuous K)
    (nK : ∀ t, ‖K t‖ = 1) (hr : r < 1) (hz : ‖z‖ ≤ r) (ht : t ∈ Icc 0 T) {b : ℝ → ℝ}
    (cb : Continuous b) (hb : ∀ s ∈ Icc 0 T, ‖g s z - g₁ s z‖ ≤ b s) :
    ‖next K g t z - next K g₁ t z‖ ≤ 2/(1-r)^2 * ∫ s in (0:ℝ)..t, b s := by
  have zD : z ∈ D := mem_D.mpr (hz.trans_lt hr)
  rw [next,next,← mul_sub,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (mem_D.mp zD).le).trans ?_
  refine (exp_lip (h.re cK nK zD ht) (h₁.re cK nK zD ht)).trans ?_
  rw [← intervalIntegral.integral_sub (h.int cK nK zD ht) (h₁.int cK nK zD ht),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (Eventually.of_forall fun s hs => ?_)
    ((cb.const_mul _).intervalIntegrable _ _)
  have hs' : s ∈ Icc 0 T := ⟨hs.1.le,hs.2.trans ht.2⟩
  refine (P_lip hr ((h.arg nK hs' zD).trans hz) ((h₁.arg nK hs' zD).trans hz)).trans ?_
  rw [← mul_sub,norm_mul,nK,one_mul]
  exact mul_le_mul_of_nonneg_left (hb s hs') (by positivity)

lemma G_diff (cK : Continuous K) (nK : ∀ t, ‖K t‖ = 1) (hr : r < 1) (hz : ‖z‖ ≤ r) (n : ℕ) :
    ∀ t ∈ Icc 0 T, ‖G K (n+1) t z - G K n t z‖ ≤ 2 * (2/(1-r)^2*t)^n / n.factorial := by
  have zD : z ∈ D := mem_D.mpr (hz.trans_lt hr)
  induction n with
  | zero =>
    intro t ht
    have a := (G_good T cK nK 1).bound t ht z zD
    have b := (G_good T cK nK 0).bound t ht z zD
    have := norm_sub_le (G K 1 t z) (G K 0 t z)
    simp only [pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one]
    linarith [mem_D.mp zD]
  | succ n ih =>
    intro t ht
    refine (next_diff (G_good T cK nK (n+1)) (G_good T cK nK n) cK nK hr hz ht (by fun_prop) ih).trans_eq ?_
    set C := 2/(1-r)^2
    have e : (fun s : ℝ => 2*(C*s)^n/n.factorial) = fun s => (2*C^n/n.factorial) * s^n := by
      funext s; rw [mul_pow]; ring
    rw [e,intervalIntegral.integral_const_mul,integral_pow,Nat.factorial_succ]
    push_cast
    have : (n.factorial : ℝ) ≠ 0 := by positivity
    have : (n:ℝ)+1 ≠ 0 := by positivity
    field_simp
    ring

/-- The limit of the approximations. -/
def lim (K : ℝ → ℂ) (t : ℝ) (z : ℂ) : ℂ := z + ∑' n, (G K (n+1) t z - G K n t z)

lemma converge (T : ℝ) (cK : Continuous K) (nK : ∀ t, ‖K t‖ = 1) (hr : r < 1) :
    TendstoUniformlyOn (fun n (p : ℝ × ℂ) => G K n p.1 p.2) (fun p => lim K p.1 p.2) atTop
      (Icc 0 T ×ˢ closedBall 0 r) := by
  set C := 2/(1-r)^2
  have su : Summable fun n : ℕ => 2 * (C*T)^n / n.factorial := by
    simpa [mul_div_assoc] using (Real.summable_pow_div_factorial (C*T)).mul_left 2
  have u := tendstoUniformlyOn_tsum_nat (s := Icc 0 T ×ˢ closedBall (0:ℂ) r)
    (f := fun n (p : ℝ × ℂ) => G K (n+1) p.1 p.2 - G K n p.1 p.2) su (fun n p hp => by
      refine (G_diff cK nK hr (by simpa using hp.2) n p.1 hp.1).trans ?_
      have : 0 ≤ C*p.1 := mul_nonneg (by positivity) hp.1.1
      gcongr
      exact hp.1.2)
  rw [Metric.tendstoUniformlyOn_iff] at u ⊢
  intro ε he
  filter_upwards [u ε he] with n hn p hp
  have := hn p hp
  rw [Finset.sum_range_sub (fun n => G K n p.1 p.2)] at this
  rw [dist_eq_norm] at this ⊢
  convert this using 2
  simp only [lim,G]
  ring

/-! ### Step 2: existence and uniqueness -/

lemma lim_good (T : ℝ) (cK : Continuous K) (nK : ∀ t, ‖K t‖ = 1) : Good T (lim K) := by
  have gd := G_good T cK nK
  refine ⟨fun z hz => ?_,fun t ht => ?_,fun t ht z hz => ?_⟩
  · have u := (converge T cK nK (mem_D.mp hz)).comp (fun t : ℝ => (t,z))
    have u' : TendstoUniformlyOn (fun n t => G K n t z) (fun t => lim K t z) atTop (Icc 0 T) :=
      u.mono fun t ht => ⟨ht,by simp⟩
    exact u'.continuousOn (Frequently.of_forall fun n => (gd n).time z hz)
  · have l : TendstoLocallyUniformlyOn (fun n => G K n t) (lim K t) atTop D := by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact open_D]
      intro C sub cC
      obtain ⟨r,r1,hr⟩ : ∃ r < 1, C ⊆ closedBall 0 r := by
        rcases C.eq_empty_or_nonempty with rfl | ne
        · exact ⟨0,zero_lt_one,empty_subset _⟩
        · obtain ⟨x,hx,mx⟩ := cC.exists_isMaxOn ne continuous_norm.continuousOn
          exact ⟨‖x‖,mem_D.mp (sub hx),fun y hy => by simpa using mx hy⟩
      exact ((converge T cK nK r1).comp (fun z : ℂ => (t,z))).mono fun z hz => ⟨ht,hr hz⟩
    exact l.differentiableOn (Eventually.of_forall fun n => (gd n).space t ht) open_D
  · have u := (converge T cK nK (mem_D.mp hz)).tendsto_at (x := (t,z)) ⟨ht,by simp⟩
    exact le_of_tendsto u.norm (Eventually.of_forall fun n => (gd n).bound t ht z hz)

/-- The integral equation `(*)`. -/
lemma lim_eq (cK : Continuous K) (nK : ∀ t, ‖K t‖ = 1) (ht : t ∈ Icc 0 T) (hz : z ∈ D) :
    lim K t z = next K (lim K) t z := by
  have gd := G_good T cK nK
  have gl := lim_good T cK nK
  have u := converge T cK nK (mem_D.mp hz)
  have a := (u.tendsto_at (x := (t,z)) ⟨ht,by simp⟩).comp (tendsto_add_atTop_nat 1)
  refine tendsto_nhds_unique a (Metric.tendsto_atTop.mpr fun ε he => ?_)
  set C := 2/(1-‖z‖)^2
  have pos : 0 < C*t + 1 := by
    have : 0 ≤ C*t := mul_nonneg (by positivity) ht.1
    linarith
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp u (ε/(C*t+1)) (by positivity))
  refine ⟨N,fun n hn => ?_⟩
  rw [dist_eq_norm]
  refine (next_diff (gd n) gl cK nK (mem_D.mp hz) le_rfl ht (b := fun _ => ε/(C*t+1))
    continuous_const (fun s hs => ?_)).trans_lt ?_
  · have := (hN n hn (s,z) ⟨hs,by simp⟩).le
    rwa [dist_comm,dist_eq_norm] at this
  · rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    change C * _ < ε
    rw [← mul_assoc,mul_div_assoc',div_lt_iff₀ pos]
    nlinarith

/-- A solution of Loewner's equation on `[0,T]` with values in the disc and starting value `z`. -/
structure Solution (κ : ℝ → ℂ) (T : ℝ) (z : ℂ) (y : ℝ → ℂ) : Prop where
  maps : MapsTo y (Icc 0 T) D
  start : y 0 = z
  eq : ∀ t ∈ Icc 0 T, HasDerivWithinAt y
    (-(y t) * ((1 + κ t * y t) / (1 - κ t * y t))) (Icc 0 T) t

lemma lim_zero (z : ℂ) : lim K 0 z = z := by
  have h (n : ℕ) : G K n 0 z = z := by cases n <;> simp [G,next]
  simp [lim,h]

lemma lim_solves (cK : Continuous K) (nK : ∀ t, ‖K t‖ = 1) (hz : z ∈ D) :
    Solution K T z (fun t => lim K t z) := by
  have gl := lim_good T cK nK
  refine ⟨fun t ht => mem_D.mpr ((gl.bound t ht z hz).trans_lt (mem_D.mp hz)),lim_zero z,
    fun t ht => ?_⟩
  have d := ((Gronwall.primitive (gl.cont cK nK hz) ht).neg.cexp).const_mul z
  refine (d.congr (fun s hs => lim_eq cK nK hs hz) (lim_eq cK nK ht hz)).congr_deriv ?_
  have e := lim_eq cK nK ht hz
  rw [next] at e
  change _ = -(lim K t z) * P (K t * lim K t z)
  simp only [Pi.neg_apply]
  linear_combination P (K t * lim K t z) * e

/-- The right side satisfies a Lipschitz condition on smaller discs. -/
lemma rhs_lip (hr : r < 1) {k : ℂ} (hk : ‖k‖ = 1) (hw : ‖w‖ ≤ r) (hv : ‖v‖ ≤ r) :
    ‖w * P (k*w) - v * P (k*v)‖ ≤ (2/(1-r) + 2/(1-r)^2) * ‖w - v‖ := by
  have kw : ‖k*w‖ ≤ r := by rwa [norm_mul,hk,one_mul]
  have kv : ‖k*v‖ ≤ r := by rwa [norm_mul,hk,one_mul]
  have e : w * P (k*w) - v * P (k*v) = (w-v)*P (k*w) + v*(P (k*w) - P (k*v)) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have a := mul_le_mul_of_nonneg_left (P_bound hr kw) (norm_nonneg (w-v))
  have b := P_lip hr kw kv
  rw [← mul_sub,norm_mul,hk,one_mul] at b
  have c := mul_le_mul (hv.trans hr.le) b (norm_nonneg _) zero_le_one
  linarith

lemma inside {y : ℝ → ℂ} (c : ContinuousOn y (Icc 0 T)) (m : MapsTo y (Icc 0 T) D) :
    ∃ r < 1, ∀ t ∈ Icc 0 T, ‖y t‖ ≤ r := by
  rcases (Icc 0 T).eq_empty_or_nonempty with e | ne
  · exact ⟨0,zero_lt_one,by simp [e]⟩
  · obtain ⟨x,hx,mx⟩ := isCompact_Icc.exists_isMaxOn ne c.norm
    exact ⟨‖y x‖,mem_D.mp (m hx),fun t ht => mx ht⟩

lemma Solution.cont {κ y : ℝ → ℂ} (h : Solution κ T z y) : ContinuousOn y (Icc 0 T) :=
  fun t ht => (h.eq t ht).continuousWithinAt

/-- Two solutions with one starting value agree. -/
lemma unique {κ x y : ℝ → ℂ} (cκ : ContinuousOn κ (Icc 0 T)) (nκ : ∀ t ∈ Icc 0 T, ‖κ t‖ = 1)
    (hx : Solution κ T z x) (hy : Solution κ T z y) : EqOn x y (Icc 0 T) := by
  obtain ⟨r,r1,hr⟩ := inside hx.cont hx.maps
  obtain ⟨q,q1,hq⟩ := inside hy.cont hy.maps
  have m1 : max r q < 1 := max_lt r1 q1
  intro t ht
  have d := Gronwall.dependence (E := ℂ) (D := closedBall 0 (max r q)) (a := 0) (b := T)
    (F := fun p => -(p.2) * P (κ p.1 * p.2)) (L := 2/(1-max r q) + 2/(1-max r q)^2)
    (x := x) (y := y) ?_ ?_ (fun s hs => by simpa using Or.inl (hr s hs))
    (fun s hs => by simpa using Or.inr (hq s hs)) hx.eq hy.eq ht
  · rw [hx.start,hy.start,sub_self,norm_zero,zero_mul] at d
    exact sub_eq_zero.mp (norm_le_zero_iff.mp d)
  · have c : ContinuousOn (fun p : ℝ × ℂ => κ p.1 * p.2) (Icc 0 T ×ˢ closedBall 0 (max r q)) :=
      (cκ.comp (s := Icc 0 T ×ˢ closedBall (0:ℂ) (max r q)) continuousOn_fst
        fun p hp => hp.1).mul continuousOn_snd
    refine continuousOn_snd.neg.mul ((continuousOn_const.add c).div (continuousOn_const.sub c)
      fun p hp => ne_of ?_)
    rw [norm_mul,nκ _ hp.1,one_mul]
    exact (mem_closedBall_zero_iff.mp hp.2).trans_lt m1
  · intro s hs p hp q' hq'
    have := rhs_lip m1 (nκ s hs) (mem_closedBall_zero_iff.mp hp) (mem_closedBall_zero_iff.mp hq')
    rwa [← norm_neg,show -(p * P (κ s*p) - q' * P (κ s*q')) =
      -p * P (κ s*p) - -q' * P (κ s*q') by ring] at this

/-- Solutions that agree at the time `t` agree at `0`: replace the time `s` by `t-s`. -/
lemma backward {κ x y : ℝ → ℂ} (cκ : ContinuousOn κ (Icc 0 T)) (nκ : ∀ t ∈ Icc 0 T, ‖κ t‖ = 1)
    (hx : Solution κ T z x) (hy : Solution κ T w y) (ht : t ∈ Icc 0 T) (e : x t = y t) :
    z = w := by
  obtain ⟨r,r1,hr⟩ := inside hx.cont hx.maps
  obtain ⟨q,q1,hq⟩ := inside hy.cont hy.maps
  have m1 : max r q < 1 := max_lt r1 q1
  have back : MapsTo (fun s : ℝ => t - s) (Icc 0 t) (Icc 0 T) := fun s hs =>
    ⟨by linarith [hs.2],by linarith [hs.1,ht.2]⟩
  have rev {κ y : ℝ → ℂ} {z : ℂ} (h : Solution κ T z y) (s) (hs : s ∈ Icc 0 t) :
      HasDerivWithinAt (fun s => y (t-s)) (y (t-s) * P (κ (t-s) * y (t-s))) (Icc 0 t) s := by
    have d := (h.eq (t-s) (back hs)).scomp s
      (((hasDerivAt_id s).const_sub t).hasDerivWithinAt (s := Icc 0 t)) back
    refine d.congr_deriv ?_
    simp only [P,neg_smul,one_smul]
    ring
  have d := Gronwall.dependence (E := ℂ) (D := closedBall 0 (max r q)) (a := 0) (b := t)
    (F := fun p => p.2 * P (κ (t-p.1) * p.2)) (L := 2/(1-max r q) + 2/(1-max r q)^2)
    (x := fun s => x (t-s)) (y := fun s => y (t-s)) ?_ ?_
    (fun s hs => by simpa using Or.inl (hr _ (back hs)))
    (fun s hs => by simpa using Or.inr (hq _ (back hs))) (rev hx) (rev hy) (t := t) ⟨ht.1,le_rfl⟩
  · simp only [sub_zero,e,sub_self,norm_zero,zero_mul,hx.start,hy.start] at d
    exact sub_eq_zero.mp (norm_le_zero_iff.mp d)
  · have c : ContinuousOn (fun p : ℝ × ℂ => κ (t-p.1) * p.2)
        (Icc 0 t ×ˢ closedBall 0 (max r q)) :=
      (cκ.comp (s := Icc 0 t ×ˢ closedBall (0:ℂ) (max r q))
        (continuousOn_const.sub continuousOn_fst) fun p hp => back hp.1).mul continuousOn_snd
    refine continuousOn_snd.mul ((continuousOn_const.add c).div (continuousOn_const.sub c)
      fun p hp => ne_of ?_)
    rw [norm_mul,nκ _ (back hp.1),one_mul]
    exact (mem_closedBall_zero_iff.mp hp.2).trans_lt m1
  · intro s hs p hp q' hq'
    exact rhs_lip m1 (nκ _ (back hs)) (mem_closedBall_zero_iff.mp hp) (mem_closedBall_zero_iff.mp hq')

/-! ### Step 3: injectivity -/

/-- `e^t g(t,z) = z exp(-∫ (P(κ g) - 1))`. -/
lemma scaled (cK : Continuous K) (nK : ∀ t, ‖K t‖ = 1) (ht : t ∈ Icc 0 T) (hz : z ∈ D) :
    exp t * lim K t z = z * exp (-∫ s in (0:ℝ)..t, (P (K s * lim K s z) - 1)) := by
  rw [intervalIntegral.integral_sub ((lim_good T cK nK).int cK nK hz ht) intervalIntegrable_const,
    intervalIntegral.integral_const,lim_eq cK nK ht hz,next,neg_sub,sub_zero,Complex.real_smul,
    mul_one,sub_eq_add_neg,exp_add]
  ring

lemma step3 (cK : Continuous K) (nK : ∀ t, ‖K t‖ = 1) (ht : t ∈ Icc 0 T) :
    S (fun z => exp t * lim K t z) := by
  have gl := lim_good T cK nK
  have d := gl.space t ht
  have e0 : lim K t 0 = 0 := by rw [lim_eq cK nK ht zero_mem,next,zero_mul]
  refine ⟨d.const_mul _,fun z hz w hw e => ?_,by simp [e0],?_⟩
  · exact backward cK.continuousOn (fun t _ => nK t) (lim_solves cK nK hz) (lim_solves cK nK hw) ht
      (mul_left_cancel₀ (exp_ne_zero _) e)
  · -- the derivative of `z E(z)` at `0` is `E 0`
    let E := fun z => exp (-∫ s in (0:ℝ)..t, (P (K s * lim K s z) - 1))
    have E0 : E 0 = 1 := by
      have : EqOn (fun s => P (K s * lim K s 0) - 1) (fun _ => 0) (uIcc 0 t) := fun s hs => by
        rw [uIcc_of_le ht.1] at hs
        simp only
        rw [lim_eq (T := T) cK nK ⟨hs.1,hs.2.trans ht.2⟩ zero_mem,next]; simp [P]
      simp only [E]
      rw [intervalIntegral.integral_congr this]; simp
    obtain ⟨q,dq,eq,q0,-⟩ := quotient (d.const_mul (exp t))
    rw [← q0]
    have cq := (dq.differentiableAt (nhds_D zero_mem)).continuousAt
    have cE : ContinuousAt E 0 := by
      have hE : DifferentiableOn ℂ E D := by
        have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
        apply DifferentiableOn.cexp (DifferentiableOn.neg ?_)
        refine hol (F := fun z s => P (K s * lim K s z) - 1) ht.1
          (fun z hz => ((gl.cont cK nK hz).mono sub).sub continuousOn_const)
          (fun s hs => ?_) fun r hr => ⟨2/(1-r)+1,fun s hs z hz => ?_⟩
        · have d := (gl.space s (sub hs)).const_mul (K s)
          exact ((d.const_add 1).div (d.const_sub 1)
            fun z hz => ne_of ((gl.arg nK (sub hs) hz).trans_lt (mem_D.mp hz))).sub_const 1
        · refine (norm_sub_le _ _).trans ?_
          rw [norm_one]
          have := P_bound hr ((gl.arg nK (sub hs) (mem_D.mpr (hz.trans_lt hr))).trans hz)
          linarith
      exact (hE.differentiableAt (nhds_D zero_mem)).continuousAt
    rw [← E0]
    refine tendsto_nhds_unique (l := 𝓝[≠] (0:ℂ)) (cq.tendsto.mono_left nhdsWithin_le_nhds)
      ((cE.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (nhds_D zero_mem),self_mem_nhdsWithin] with z hz nz
    apply mul_left_cancel₀ (show z ≠ 0 from nz)
    have := eq z
    rw [e0,mul_zero,zero_add,scaled cK nK ht hz] at this
    exact this

/-! ### Step 4: the coefficients. All error terms are uniform in the time. -/

/-- `z → 0`, uniformly for the times in `[0,T]`. -/
def L (T : ℝ) : Filter (ℂ × ℝ) := 𝓝 0 ×ˢ 𝓟 (Icc 0 T)

lemma ev_L {p : ℂ × ℝ → Prop} : (∀ᶠ x in L T, p x) ↔ ∀ᶠ z in 𝓝 (0:ℂ), ∀ t ∈ Icc 0 T, p (z,t) :=
  eventually_prod_principal_iff

lemma ofBound {φ : ℂ × ℝ → ℂ} {n : ℕ} (M : ℝ)
    (h : ∀ z : ℂ, ‖z‖ ≤ 1/2 → ∀ t ∈ Icc 0 T, ‖φ (z,t)‖ ≤ M * ‖z‖^n) :
    φ =O[L T] fun p => p.1^n := by
  refine IsBigO.of_bound M (ev_L.mpr ?_)
  filter_upwards [closedBall_mem_nhds (0:ℂ) (show (0:ℝ) < 1/2 by norm_num)] with z hz t ht
  rw [norm_pow]
  exact h z (by simpa using hz) t ht

/-- Integration over the time keeps the order. -/
lemma intO {φ : ℂ × ℝ → ℂ} {n : ℕ} (h : φ =O[L T] fun p => p.1^n) :
    (fun p : ℂ × ℝ => ∫ s in (0:ℝ)..p.2, φ (p.1,s)) =O[L T] fun p => p.1^n := by
  obtain ⟨M,M0,h⟩ := h.exists_nonneg
  refine IsBigO.of_bound (M*T) (ev_L.mpr ?_)
  filter_upwards [ev_L.mp h.bound] with z hz t ht
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
    (f := fun s => φ (z,s)) (C := M*‖z^n‖) (fun s hs => by
      rw [uIoc_of_le ht.1] at hs
      exact hz s ⟨hs.1.le,hs.2.trans ht.2⟩)
  rw [sub_zero,abs_of_nonneg ht.1] at this
  refine this.trans ?_
  have : M*‖z^n‖*t ≤ M*‖z^n‖*T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
  linarith

lemma expO {E : ℂ × ℝ → ℂ} (h : E =O[L T] fun p => p.1^1) (n : ℕ) :
    (fun p => exp (E p) - ∑ m ∈ Finset.range n, E p^m/m.factorial) =O[L T] fun p => p.1^n := by
  have z0 : Tendsto (fun p : ℂ × ℝ => p.1^1) (L T) (𝓝 0) := by
    simp only [pow_one]
    exact tendsto_fst
  have small := (h.trans_tendsto z0).norm.eventually_le_const (u := 1) (by simp)
  have a : (fun p => exp (E p) - ∑ m ∈ Finset.range n, E p^m/m.factorial) =O[L T]
      fun p => E p^n := by
    refine IsBigO.of_bound (Real.exp 1) ?_
    filter_upwards [small] with p hp
    refine (Complex.norm_exp_sub_sum_le_norm_mul_exp _ _).trans ?_
    rw [norm_pow,mul_comm]
    gcongr
  simpa using a.trans (h.pow n)

lemma P_parts (hw : ‖w‖ ≤ 1/2) : ‖P w - 1‖ ≤ 4*‖w‖^1 ∧ ‖P w - 1 - 2*w‖ ≤ 4*‖w‖^2 ∧
    ‖P w - 1 - 2*w - 2*w^2‖ ≤ 4*‖w‖^3 := by
  have n := ne_of (hw.trans_lt (by norm_num))
  have l := low hw
  have e1 : P w - 1 = 2*w^1/(1-w) := by unfold P; field_simp; ring
  have e2 : P w - 1 - 2*w = 2*w^2/(1-w) := by unfold P; field_simp; ring
  have e3 : P w - 1 - 2*w - 2*w^2 = 2*w^3/(1-w) := by unfold P; field_simp; ring
  have b (n : ℕ) : ‖2*w^n/(1-w)‖ ≤ 4*‖w‖^n := by
    rw [norm_div,norm_mul,norm_pow,Complex.norm_ofNat,div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg (norm_nonneg w) n]
  rw [e3,e2,e1]
  exact ⟨b 1,b 2,b 3⟩

/-- The integrals in the formulas for the coefficients. -/
def I₁ (K : ℝ → ℂ) (t : ℝ) : ℂ := ∫ s in (0:ℝ)..t, K s * exp (-s)
def J₁ (K : ℝ → ℂ) (t : ℝ) : ℂ := ∫ s in (0:ℝ)..t, K s^2 * exp (-(2*s))

lemma I_deriv (cK : Continuous K) (t : ℝ) : HasDerivAt (I₁ K) (K t * exp (-t)) t := by
  have c : Continuous fun s : ℝ => K s * exp (-s) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt

lemma I_cont (cK : Continuous K) : Continuous (I₁ K) :=
  continuous_iff_continuousAt.mpr fun t => (I_deriv cK t).continuousAt

/-- `∫ I' I = I²/2`. -/
lemma I_sq (cK : Continuous K) (t : ℝ) :
    ∫ s in (0:ℝ)..t, K s * exp (-s) * I₁ K s = I₁ K t^2/2 := by
  have cI := I_cont cK
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => I₁ K s^2/2)
    (fun s _ => (((I_deriv cK s).pow 2).div_const 2).congr_deriv (by push_cast; ring))
    ((by fun_prop : Continuous fun s : ℝ => K s * exp (-s) * I₁ K s).intervalIntegrable _ _)]
  simp [I₁]

lemma bddO {φ : ℝ → ℂ} (c : ContinuousOn φ (Icc 0 T)) :
    (fun p : ℂ × ℝ => φ p.2) =O[L T] fun p => p.1^0 := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn c
  exact ofBound M fun z _ t ht => by simpa using hM t ht

lemma mulO {φ ψ : ℂ × ℝ → ℂ} {m n : ℕ} (k : ℕ) (hk : m + n = k) (h : φ =O[L T] fun p => p.1^m)
    (h' : ψ =O[L T] fun p => p.1^n) : (fun p => φ p * ψ p) =O[L T] fun p => p.1^k := by
  subst hk
  simpa only [pow_add] using h.mul h'

lemma combine_cont {a b c : ℝ → ℂ} (ca : Continuous a) (cb : Continuous b) (cc : Continuous c)
    (z : ℂ) : Continuous fun s => 2*a s*z + (-4*b s + 2*c s)*z^2 :=
  ((continuous_const.mul ca).mul continuous_const).add
    (((continuous_const.mul cb).add (continuous_const.mul cc)).mul continuous_const)

lemma combine {a b c : ℝ → ℂ} (ca : Continuous a) (cb : Continuous b) (cc : Continuous c)
    (z : ℂ) (t : ℝ) : ∫ s in (0:ℝ)..t, (2*a s*z + (-4*b s + 2*c s)*z^2) =
      2*(∫ s in (0:ℝ)..t, a s)*z +
        (-4*(∫ s in (0:ℝ)..t, b s) + 2*∫ s in (0:ℝ)..t, c s)*z^2 := by
  have i1 : Continuous fun s => 2*a s*z := (continuous_const.mul ca).mul continuous_const
  have i3 : Continuous fun s => -4*b s := continuous_const.mul cb
  have i4 : Continuous fun s => 2*c s := continuous_const.mul cc
  have i2 : Continuous fun s => (-4*b s + 2*c s)*z^2 := (i3.add i4).mul continuous_const
  rw [intervalIntegral.integral_add (i1.intervalIntegrable _ _) (i2.intervalIntegrable _ _),
    intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_add (i3.intervalIntegrable _ _) (i4.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

set_option maxHeartbeats 800000 in
lemma step4 (cK : Continuous K) (nK : ∀ t, ‖K t‖ = 1) :
    (fun p : ℂ × ℝ => exp p.2 * lim K p.2 p.1 - (1*p.1 + -2*I₁ K p.2*p.1^2
      + (4*I₁ K p.2^2 - 2*J₁ K p.2)*p.1^3)) =O[L T] fun p => p.1^4 := by
  have gl := lim_good T cK nK
  have cI := I_cont cK
  have half {z : ℂ} (h : ‖z‖ ≤ 1/2) : z ∈ D := mem_D.mpr (h.trans_lt (by norm_num))
  have near : ∀ᶠ p in L T, p.1 ∈ D ∧ p.2 ∈ Icc 0 T := ev_L.mpr (by
    filter_upwards [nhds_D zero_mem] with z hz t ht using ⟨hz,ht⟩)
  let g := fun p : ℂ × ℝ => lim K p.2 p.1
  let u := fun p : ℂ × ℝ => K p.2 * g p
  let E := fun p : ℂ × ℝ => -∫ s in (0:ℝ)..p.2, (P (u (p.1,s)) - 1)
  have hu {z : ℂ} (h : ‖z‖ ≤ 1/2) {t : ℝ} (ht : t ∈ Icc 0 T) : ‖u (z,t)‖ ≤ ‖z‖ :=
    gl.arg nK ht (half h)
  have H1 : (fun p => P (u p) - 1) =O[L T] fun p => p.1^1 := ofBound 4 fun z h t ht =>
    ((P_parts ((hu h ht).trans h)).1).trans (by gcongr; exact hu h ht)
  have H2 : (fun p => P (u p) - 1 - 2*u p) =O[L T] fun p => p.1^2 := ofBound 4 fun z h t ht =>
    ((P_parts ((hu h ht).trans h)).2.1).trans (by gcongr; exact hu h ht)
  have H3 : (fun p => P (u p) - 1 - 2*u p - 2*u p^2) =O[L T] fun p => p.1^3 :=
    ofBound 4 fun z h t ht =>
      ((P_parts ((hu h ht).trans h)).2.2).trans (by gcongr; exact hu h ht)
  have gO : g =O[L T] fun p => p.1^1 := ofBound 1 fun z h t ht => by
    simpa using gl.bound t ht z (half h)
  have zO (n : ℕ) : (fun p : ℂ × ℝ => p.1^n) =O[L T] fun p => p.1^n := isBigO_refl _ _
  have eO : (fun p : ℂ × ℝ => exp (-p.2)) =O[L T] fun p => p.1^0 :=
    bddO (φ := fun s : ℝ => exp (-s)) (by fun_prop)
  have KO : (fun p : ℂ × ℝ => 2*K p.2) =O[L T] fun p => p.1^0 := bddO (φ := fun s => 2*K s) (by fun_prop)
  have K2O : (fun p : ℂ × ℝ => 2*K p.2^2) =O[L T] fun p => p.1^0 :=
    bddO (φ := fun s => 2*K s^2) (by fun_prop)
  have IO : (fun p : ℂ × ℝ => 2*I₁ K p.2) =O[L T] fun p => p.1^0 :=
    bddO (φ := fun s => 2*I₁ K s) (by fun_prop)
  have EO : E =O[L T] fun p => p.1^1 := (intO H1).neg_left
  have form : ∀ᶠ p in L T, exp p.2 * g p = p.1 * exp (E p) := by
    filter_upwards [near] with p hp using scaled cK nK hp.2 hp.1
  have form' : ∀ᶠ p in L T, g p = exp (-p.2) * (p.1 * exp (E p)) := by
    filter_upwards [form] with p hp
    rw [← hp,← mul_assoc,← exp_add]; simp
  -- first order
  have X1 : (fun p => exp (E p) - 1) =O[L T] fun p => p.1^1 := by simpa using expO EO 1
  have X2 : (fun p => exp (E p) - 1 - E p) =O[L T] fun p => p.1^2 := by
    simpa [Finset.sum_range_succ,sub_sub] using expO EO 2
  have X3 : (fun p => exp (E p) - 1 - E p - E p^2/2) =O[L T] fun p => p.1^3 := by
    simpa [Finset.sum_range_succ,sub_sub,add_assoc] using expO EO 3
  have A1 : (fun p => g p - exp (-p.2)*p.1) =O[L T] fun p => p.1^2 := by
    refine (mulO 2 rfl eO (mulO 2 rfl (zO 1) X1)).congr' ?_ EventuallyEq.rfl
    filter_upwards [form'] with p hp
    rw [hp]; ring
  have intP (z : ℂ) (hz : z ∈ D) (t : ℝ) (ht : t ∈ Icc 0 T) :
      IntervalIntegrable (fun s => P (u (z,s)) - 1) volume 0 t :=
    (gl.int cK nK hz ht).sub intervalIntegrable_const
  have E1 : (fun p => E p + 2*I₁ K p.2*p.1) =O[L T] fun p => p.1^2 := by
    have φO : (fun p : ℂ × ℝ => P (u p) - 1 - 2*(K p.2*exp (-p.2))*p.1) =O[L T] fun p => p.1^2 := by
      refine (H2.add (mulO 2 rfl KO A1)).congr_left fun p => ?_
      simp only [u]; ring
    refine (intO φO).neg_left.congr' ?_ EventuallyEq.rfl
    filter_upwards [near] with p hp
    rw [intervalIntegral.integral_sub (intP _ hp.1 _ hp.2)
      ((by fun_prop : Continuous fun s : ℝ => 2*(K s*exp (-s))*p.1).intervalIntegrable _ _),
      intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul]
    simp only [E,I₁]; ring
  have A2 : (fun p => g p - exp (-p.2)*(p.1 - 2*I₁ K p.2*p.1^2)) =O[L T] fun p => p.1^3 := by
    refine (mulO 3 rfl eO (mulO 3 rfl (zO 1) (X2.add E1))).congr' ?_ EventuallyEq.rfl
    filter_upwards [form'] with p hp
    rw [hp]; ring
  have A3 : (fun p => g p^2 - exp (-p.2)^2*p.1^2) =O[L T] fun p => p.1^3 := by
    refine (mulO 3 rfl A1 (gO.add (mulO 1 rfl eO (zO 1)))).congr_left fun p => ?_
    ring
  -- second order
  have E2 : (fun p => E p + 2*I₁ K p.2*p.1 - (2*I₁ K p.2^2 - 2*J₁ K p.2)*p.1^2) =O[L T]
      fun p => p.1^3 := by
    have φO : (fun p : ℂ × ℝ => P (u p) - 1 - (2*(K p.2*exp (-p.2))*p.1
        + (-4*(K p.2*exp (-p.2)*I₁ K p.2) + 2*(K p.2^2*exp (-(2*p.2))))*p.1^2)) =O[L T]
        fun p => p.1^3 := by
      refine ((H3.add (mulO 3 rfl KO A2)).add (mulO 3 rfl K2O A3)).congr_left fun p => ?_
      have : exp (-(2*(p.2:ℂ))) = exp (-p.2)^2 := by rw [← exp_natCast_mul]; congr 1; push_cast; ring
      rw [this]
      simp only [u]; ring
    refine (intO φO).neg_left.congr' ?_ EventuallyEq.rfl
    filter_upwards [near] with p hp
    have c1 : Continuous fun s : ℝ => K s*exp (-s) := by fun_prop
    have c2 : Continuous fun s : ℝ => K s*exp (-s)*I₁ K s := c1.mul cI
    have c3 : Continuous fun s : ℝ => K s^2*exp (-(2*s)) := by fun_prop
    rw [intervalIntegral.integral_sub (intP _ hp.1 _ hp.2)
      (combine_cont c1 c2 c3 p.1 |>.intervalIntegrable _ _),combine c1 c2 c3,I_sq cK]
    simp only [E,I₁,J₁]; ring
  have E3 : (fun p => (E p + 2*I₁ K p.2*p.1) * (1/2*(E p - 2*I₁ K p.2*p.1))) =O[L T]
      fun p => p.1^3 :=
    mulO 3 rfl E1 ((EO.sub (mulO 1 rfl IO (zO 1))).const_mul_left (1/2) |>.congr_left fun p => by
      simp only [pow_one])
  refine (mulO 4 rfl (zO 1) ((X3.add E2).add E3)).congr' ?_ EventuallyEq.rfl
  filter_upwards [form] with p hp
  change _ = exp p.2 * g p - _
  rw [hp]; ring

/-! ### The constant function `κ = -1` -/

/-- `k(g(t,z)) = e^{-t} k(z)`, because `k(g)/k'(g) = g (1-g)/(1+g)`. -/
lemma constant {κ y : ℝ → ℂ} (h : Solution κ T z y) (hκ : ∀ t ∈ Icc 0 T, κ t = -1)
    (ht : t ∈ Icc 0 T) : koebe (y t) = exp (-t) * koebe z := by
  have d (s) (hs : s ∈ Icc 0 T) :
      HasDerivWithinAt (fun s : ℝ => exp s * koebe (y s)) 0 (Icc 0 T) s := by
    have n : 1 - y s ≠ 0 := ne_of (mem_D.mp (h.maps hs))
    have n' : 1 + y s ≠ 0 := by
      have := ne_of (w := -y s) (by simpa using mem_D.mp (h.maps hs)); simpa using this
    have dk := koebe_deriv (h.maps hs)
    have de : HasDerivWithinAt (fun s : ℝ => exp (s:ℂ)) (exp s) (Icc 0 T) s := by
      simpa using ((ofRealCLM.hasDerivAt (x := s)).cexp).hasDerivWithinAt
    refine (de.mul (dk.comp_hasDerivWithinAt s (h.eq s hs))).congr_deriv ?_
    rw [hκ s hs]
    simp only [koebe,Function.comp_apply]
    rw [show 1 - -1 * y s = 1 + y s by ring]
    field_simp
    ring
  have c := constant_of_derivWithin_zero (fun s hs => (d s hs).differentiableWithinAt)
    (fun s hs => (d s (Ico_subset_Icc_self hs)).derivWithin
      (uniqueDiffOn_Icc (hs.1.trans_lt hs.2) s (Ico_subset_Icc_self hs))) t ht
  simp only [ofReal_zero,exp_zero,one_mul,h.start] at c
  rw [← c,← mul_assoc,← exp_add]; simp

/-- The image for `κ = -1`: the disc without a segment that starts at `-1`. -/
lemma image {g : ℂ → ℂ} (t0 : 0 ≤ t) (m : MapsTo g D D)
    (h : ∀ z ∈ D, koebe (g z) = exp (-t) * koebe z) :
    ∃ a : ℝ, -1 ≤ a ∧ a < 0 ∧ (0 < t → -1 < a) ∧
      g '' D = D \ {w | ∃ x : ℝ, -1 ≤ x ∧ x ≤ a ∧ w = x} := by
  have e0 := Real.exp_pos (-t)
  have e1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have cont : ContinuousOn kr (Icc (-1) 0) := by
    unfold kr
    have c : Continuous fun x : ℝ => (1-x)^2 := by fun_prop
    exact continuousOn_id.div c.continuousOn fun x hx =>
      pow_ne_zero 2 (show 1 - x ≠ 0 by linarith [hx.2])
  have k1 : kr (-1) = -(1/4) := by norm_num [kr]
  have k0 : kr 0 = 0 := by simp [kr]
  obtain ⟨a,ha,ea⟩ := intermediate_value_Icc (show (-1:ℝ) ≤ 0 by norm_num) cont
    (show -(Real.exp (-t)/4) ∈ Icc (kr (-1)) (kr 0) by
      rw [k1,k0]; exact ⟨by linarith,by linarith⟩)
  have a0 : a < 0 := lt_of_le_of_ne ha.2 fun e => by rw [e,k0] at ea; linarith
  refine ⟨a,ha.1,a0,fun tp => lt_of_le_of_ne ha.1 fun e => ?_,?_⟩
  · rw [← e,k1] at ea
    have := (Real.exp_lt_exp.mpr (show -t < 0 by linarith)).trans_eq Real.exp_zero
    linarith
  have key (w : ℂ) (hw : w ∈ D) : w ∈ g '' D ↔ exp t * koebe w ∈ koebe '' D := by
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨z,hz,?_⟩
      rw [h z hz,← mul_assoc,← exp_add]; simp
    · rintro ⟨z,hz,e⟩
      refine ⟨z,hz,koebe_mem.inj (m hz) hw ?_⟩
      rw [h z hz,e,← mul_assoc,← exp_add]; simp
  have ee : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have ep := Real.exp_pos t
  ext w
  constructor
  · intro hw
    have wD : w ∈ D := by obtain ⟨z,hz,rfl⟩ := hw; exact m hz
    refine ⟨wD,?_⟩
    rintro ⟨x,x1,xa,rfl⟩
    have := (key _ wD).mp hw
    rw [koebe_image] at this
    refine this ⟨Real.exp t * kr x,?_,by rw [koebe_ofReal]; push_cast; rfl⟩
    have le : kr x ≤ kr a := by
      rcases xa.eq_or_lt with rfl | lt
      · exact le_rfl
      · exact (kr_lt x1 lt (by linarith)).le
    rw [ea] at le
    nlinarith
  · rintro ⟨wD,no⟩
    rw [key w wD,koebe_image]
    rintro ⟨x,hx,e⟩
    have kw : koebe w = ((Real.exp (-t) * x : ℝ) : ℂ) := by
      push_cast; rw [← e,← mul_assoc,← exp_add]; simp
    have wr := koebe_real wD (by rw [kw,ofReal_im])
    have wn : |w.re| < 1 := (abs_re_le_norm w).trans_lt (mem_D.mp wD)
    refine no ⟨w.re,(abs_lt.mp wn).1.le,not_lt.mp fun lt => ?_,wr.symm⟩
    have := kr_lt ha.1 lt (abs_lt.mp wn).2
    rw [← wr,koebe_ofReal,ofReal_inj] at kw
    rw [kw,ea] at this
    nlinarith

/-- ana.univalent.equation.proof. Successive approximation inside the disc gives the solution,
uniqueness in both directions of time gives injectivity, and an expansion that is uniform in the
time gives the coefficients. The last part is the remark on `κ = -1`. -/
theorem equation {κ : ℝ → ℂ} (T0 : 0 < T) (cκ : ContinuousOn κ (Icc 0 T))
    (nκ : ∀ t ∈ Icc 0 T, ‖κ t‖ = 1) :
    (∀ z ∈ D, ∃ y, Solution κ T z y ∧ ∀ x, Solution κ T z x → EqOn x y (Icc 0 T)) ∧
    ∀ g : ℝ → ℂ → ℂ, (∀ z ∈ D, Solution κ T z fun t => g t z) → ∀ t ∈ Icc 0 T,
      S (fun z => exp t * g t z) ∧
      coeff (fun z => exp t * g t z) 2 = -2 * ∫ s in (0:ℝ)..t, κ s * exp (-s) ∧
      coeff (fun z => exp t * g t z) 3 = coeff (fun z => exp t * g t z) 2^2
        - 2 * ∫ s in (0:ℝ)..t, κ s^2 * exp (-(2*s)) ∧
      ((∀ s ∈ Icc 0 T, κ s = -1) → (∀ z ∈ D, koebe (g t z) = exp (-t) * koebe z) ∧
        ∃ a : ℝ, -1 ≤ a ∧ a < 0 ∧ (0 < t → -1 < a) ∧
          g t '' D = D \ {w | ∃ x : ℝ, -1 ≤ x ∧ x ≤ a ∧ w = x}) := by
  let K := fun t => κ (projIcc 0 T T0.le t)
  have cK : Continuous K := cκ.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
    fun t => (projIcc 0 T T0.le t).2
  have nK (t) : ‖K t‖ = 1 := nκ _ (projIcc 0 T T0.le t).2
  have eK (t) (ht : t ∈ Icc 0 T) : K t = κ t := by simp only [K,projIcc_of_mem T0.le ht]
  have sol (z) (hz : z ∈ D) : Solution κ T z fun t => lim K t z := by
    have s := lim_solves (T := T) cK nK hz
    exact ⟨s.maps,s.start,fun t ht => by simpa only [eK t ht] using s.eq t ht⟩
  refine ⟨fun z hz => ⟨_,sol z hz,fun x hx => unique cκ nκ hx (sol z hz)⟩,fun g hg t ht => ?_⟩
  have eg : EqOn (fun z => exp t * lim K t z) (fun z => exp t * g t z) D := fun z hz => by
    have e : g t z = lim K t z := unique cκ nκ (hg z hz) (sol z hz) ht
    simp only [e]
  have s := step3 cK nK ht
  obtain ⟨M,h⟩ := (step4 (T := T) cK nK).bound
  obtain ⟨-,c2,c3⟩ := coeffs_bound (M := M) s.diff ((ev_L.mp h).mono fun z hz => by
    simpa only [norm_pow] using hz t ht)
  have ic (F : ℂ → ℝ → ℂ) : (∫ s in (0:ℝ)..t, F (K s) s) = ∫ s in (0:ℝ)..t, F (κ s) s :=
    intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le ht.1] at hs
      simp only [eK s ⟨hs.1,hs.2.trans ht.2⟩]
  have i1 : I₁ K t = ∫ s in (0:ℝ)..t, κ s * exp (-s) := ic fun k s => k * exp (-s)
  have i2 : J₁ K t = ∫ s in (0:ℝ)..t, κ s^2 * exp (-(2*s)) := ic fun k s => k^2 * exp (-(2*s))
  rw [← coeff_congr eg,c2,c3,← i1,← i2]
  refine ⟨s.congr eg,rfl,by ring,fun hκ => ?_⟩
  have c := fun z hz => constant (hg z hz) hκ ht
  exact ⟨c,image ht.1 (fun z hz => (hg z hz).maps ht) c⟩

end Arche.Lessons.Univalent.Equation
