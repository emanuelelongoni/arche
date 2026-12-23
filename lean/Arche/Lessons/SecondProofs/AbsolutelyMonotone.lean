import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Arche.Lessons.RiemannIntegral.Averages

noncomputable section
namespace Arche.Lessons.SecondProofs.AbsolutelyMonotone
open Set Filter Topology intervalIntegral
open scoped ContDiff Nat

/-- All derivatives of f exist and are nonnegative on (a,b). -/
def AbsMono (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (Ioo a b) ∧ ∀ n : ℕ, ∀ x ∈ Ioo a b, 0 ≤ iteratedDeriv n f x

variable {f : ℝ → ℝ} {a b c x y : ℝ}

lemma AbsMono.deriv (h : AbsMono f a b) (n : ℕ) (hx : x ∈ Ioo a b) :
    HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n+1) f x) x := by
  have k : ContDiffAt ℝ ∞ f x := h.1.contDiffAt (isOpen_Ioo.mem_nhds hx)
  have d := k.differentiableAt_iteratedFDeriv (m := n) (by exact_mod_cast WithTop.coe_lt_top n)
  rw [iteratedDeriv_succ]
  exact (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => ℝ) ℝ
    (fun _ => 1)).differentiableAt).comp x d).hasDerivAt

lemma AbsMono.cont (h : AbsMono f a b) (n : ℕ) : ContinuousOn (iteratedDeriv n f) (Ioo a b) :=
  fun _ hx => (h.deriv n hx).continuousAt.continuousWithinAt

/-- Each derivative is increasing in the weak sense. -/
lemma AbsMono.mono (h : AbsMono f a b) (n : ℕ) : MonotoneOn (iteratedDeriv n f) (Ioo a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioo a b) (h.cont n)
  · rw [interior_Ioo]
    exact fun _ hx => (h.deriv n hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ioo]
    exact fun _ hx => by rw [(h.deriv n hx).deriv]; exact h.2 _ _ hx

/-- The Taylor polynomial of degree at most n at c. -/
def P (f : ℝ → ℝ) (c : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), iteratedDeriv k f c / k ! * (x-c)^k
/-- The remainder R_n. -/
def R (f : ℝ → ℝ) (c : ℝ) (n : ℕ) (x : ℝ) : ℝ := f x - P f c n x

/-- The cited integral form of the remainder. -/
lemma remainder (h : AbsMono f a b) (hc : c ∈ Ioo a b) (hx : x ∈ Ioo a b) (n : ℕ) :
    R f c n x = ∫ t in c..x, (x-t)^n / n ! * iteratedDeriv (n+1) f t := by
  have sub : uIcc c x ⊆ Ioo a b := ordConnected_Ioo.uIcc_subset hc hx
  have t := RiemannIntegral.Averages.taylor (K := ℝ) (a := c) (x := x)
    (fun k => iteratedDeriv k f) n (fun k _ => (h.cont k).mono sub)
    (fun k _ t ht => h.deriv k (sub (Ioo_subset_Icc_self ht)))
  simp only [RiemannIntegral.Averages.weight, smul_eq_mul, iteratedDeriv_zero] at t
  rw [R, P, sub_eq_iff_eq_add, add_comm]
  convert t using 2
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma P_nonneg (h : AbsMono f a b) (hc : c ∈ Ioo a b) (hy : c ≤ y) (n : ℕ) : 0 ≤ P f c n y :=
  Finset.sum_nonneg fun k _ =>
    mul_nonneg (div_nonneg (h.2 k c hc) (by positivity)) (pow_nonneg (sub_nonneg.mpr hy) k)

/-- Step 1. The substitution t = c+u(x-c) in the remainder. -/
lemma scaled (h : AbsMono f a b) (hc : c ∈ Ioo a b) (hx : x ∈ Ioo a b) (n : ℕ) :
    R f c n x = (x-c)^(n+1) *
      ∫ u in (0:ℝ)..1, (1-u)^n / n ! * iteratedDeriv (n+1) f (c+(x-c)*u) := by
  have s := smul_integral_comp_add_mul (a := 0) (b := 1)
    (fun t => (x-t)^n / n ! * iteratedDeriv (n+1) f t) (x-c) c
  rw [mul_zero, add_zero, mul_one, add_sub_cancel] at s
  rw [remainder h hc hx, ← s, smul_eq_mul, pow_succ', mul_assoc]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr
  intro u _
  change (x-(c+(x-c)*u))^n / n ! * _ = (x-c)^n * ((1-u)^n / n ! * _)
  rw [show x-(c+(x-c)*u) = (x-c)*(1-u) by ring, mul_pow]
  ring

lemma inside (hc : c ∈ Ioo a b) (hx : x ∈ Ioo a b) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    c+(x-c)*u ∈ Ioo a b := by
  have := (convex_Ioo a b).add_smul_sub_mem hc hx hu
  rwa [smul_eq_mul, mul_comm] at this

/-- Step 1. The remainder to the right of c lies between 0 and f. -/
lemma right_bounds (h : AbsMono f a b) (hc : c ∈ Ioo a b) (hx : c < x) (hxy : x ≤ y)
    (hy : y < b) (n : ℕ) : 0 ≤ R f c n x ∧ R f c n x ≤ ((x-c)/(y-c))^(n+1) * f y := by
  have xm : x ∈ Ioo a b := ⟨hc.1.trans hx, hxy.trans_lt hy⟩
  have ym : y ∈ Ioo a b := ⟨xm.1.trans_le hxy, hy⟩
  let J := fun z : ℝ => ∫ u in (0:ℝ)..1, (1-u)^n / n ! * iteratedDeriv (n+1) f (c+(z-c)*u)
  have int {z : ℝ} (hz : z ∈ Ioo a b) : IntervalIntegrable
      (fun u => (1-u)^n / n ! * iteratedDeriv (n+1) f (c+(z-c)*u)) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    exact (by fun_prop : Continuous fun u : ℝ => (1-u)^n / n !).continuousOn.mul
      ((h.cont (n+1)).comp (by fun_prop) (fun u hu => inside hc hz hu))
  have w {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : 0 ≤ (1-u)^n / n ! :=
    div_nonneg (pow_nonneg (sub_nonneg.mpr hu.2) n) (by positivity)
  have J0 : 0 ≤ J x := integral_nonneg zero_le_one fun u hu =>
    mul_nonneg (w hu) (h.2 _ _ (inside hc xm hu))
  have J1 : J x ≤ J y := integral_mono_on zero_le_one (int xm) (int ym) fun u hu =>
    mul_le_mul_of_nonneg_left (h.mono (n+1) (inside hc xm hu) (inside hc ym hu)
      (by nlinarith [hu.1])) (w hu)
  have X : 0 < x-c := sub_pos.mpr hx
  have Y : 0 < y-c := by linarith
  have ex : R f c n x = (x-c)^(n+1) * J x := scaled h hc xm n
  have ey : R f c n y = (y-c)^(n+1) * J y := scaled h hc ym n
  have top : R f c n y ≤ f y := by
    have := P_nonneg h hc (by linarith : c ≤ y) n
    unfold R; linarith
  refine ⟨by rw [ex]; positivity, ?_⟩
  calc R f c n x ≤ (x-c)^(n+1) * J y := by rw [ex]; gcongr
    _ = ((x-c)/(y-c))^(n+1) * R f c n y := by rw [ey, div_pow]; field_simp
    _ ≤ _ := by gcongr

lemma squeeze_pow {q C : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) :
    Tendsto (fun n : ℕ => q^(n+1) * C) atTop (𝓝 0) := by
  simpa using ((tendsto_add_atTop_iff_nat 1).mpr
    (tendsto_pow_atTop_nhds_zero_of_lt_one q0 q1)).mul_const C

lemma stepOne (h : AbsMono f a b) (hc : c ∈ Ioo a b) (hx : c < x) (xb : x < b) :
    Tendsto (fun n => R f c n x) atTop (𝓝 0) := by
  obtain ⟨y,xy,yb⟩ := exists_between xb
  have Y : 0 < y-c := by linarith
  refine squeeze_zero (fun n => (right_bounds h hc hx xy.le yb n).1)
    (fun n => (right_bounds h hc hx xy.le yb n).2) (squeeze_pow ?_ ?_)
  · exact div_nonneg (by linarith) Y.le
  · rw [div_lt_one Y]; linarith

/-- Step 2. The bound for the coefficients. -/
lemma stepTwo (h : AbsMono f a b) (hc : c ∈ Ioo a b) (hy : c < y) (yb : y < b) (n : ℕ) :
    0 ≤ iteratedDeriv n f c / n ! ∧ iteratedDeriv n f c / n ! ≤ f y / (y-c)^n := by
  have Y : 0 < y-c := by linarith
  refine ⟨div_nonneg (h.2 n c hc) (by positivity), ?_⟩
  rw [le_div_iff₀ (by positivity)]
  have r := (right_bounds h hc hy le_rfl yb n).1
  have t := Finset.single_le_sum (f := fun k => iteratedDeriv k f c / k ! * (y-c)^k)
    (fun k _ => mul_nonneg (div_nonneg (h.2 k c hc) (by positivity)) (by positivity))
    (Finset.self_mem_range_succ n)
  unfold R P at r
  linarith

/-- Step 3. The remainder to the left of c. -/
lemma left_bound (h : AbsMono f a b) (hc : c ∈ Ioo a b) (ax : a < x) (hx : x < c) (n : ℕ) :
    |R f c n x| ≤ iteratedDeriv (n+1) f c / (n+1)! * (c-x)^(n+1) := by
  have xm : x ∈ Ioo a b := ⟨ax, hx.trans hc.2⟩
  have sub : Icc x c ⊆ Ioo a b := ordConnected_Ioo.out xm hc
  rw [remainder h hc xm, integral_symm, abs_neg]
  have ptw (t : ℝ) (ht : t ∈ Icc x c) : |(x-t)^n / n ! * iteratedDeriv (n+1) f t| ≤
      (t-x)^n / n ! * iteratedDeriv (n+1) f c := by
    have p : 0 ≤ t-x := sub_nonneg.mpr ht.1
    rw [abs_mul, abs_of_nonneg (h.2 _ t (sub ht)), abs_div, abs_pow, abs_sub_comm,
      abs_of_nonneg p, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (h.mono (n+1) (sub ht) hc ht.2) (by positivity)
  have ci : ContinuousOn (fun t => (x-t)^n / n ! * iteratedDeriv (n+1) f t) (Icc x c) :=
    (by fun_prop : Continuous fun t : ℝ => (x-t)^n / n !).continuousOn.mul ((h.cont _).mono sub)
  calc _ ≤ ∫ t in x..c, |(x-t)^n / n ! * iteratedDeriv (n+1) f t| :=
        abs_integral_le_integral_abs hx.le
    _ ≤ ∫ t in x..c, (t-x)^n / n ! * iteratedDeriv (n+1) f c :=
        integral_mono_on hx.le (ci.abs.intervalIntegrable_of_Icc hx.le)
          ((by fun_prop : Continuous fun t : ℝ =>
            (t-x)^n / n ! * iteratedDeriv (n+1) f c).intervalIntegrable _ _) ptw
    _ = _ := by
      rw [integral_mul_const, integral_div, integral_comp_sub_right (fun t => t^n), sub_self,
        integral_pow, Nat.factorial_succ]
      push_cast
      field_simp
      simp

lemma stepThree (h : AbsMono f a b) (hc : c ∈ Ioo a b) (ax : a < x) (hx : x < c)
    (near : c-x < b-c) : Tendsto (fun n => R f c n x) atTop (𝓝 0) := by
  obtain ⟨y,l,yb⟩ := exists_between (show c+(c-x) < b by linarith)
  have Y : 0 < y-c := by linarith
  apply squeeze_zero_norm (a := fun n : ℕ => ((c-x)/(y-c))^(n+1) * f y)
  · intro n
    refine (left_bound h hc ax hx n).trans ?_
    refine (mul_le_mul_of_nonneg_right (stepTwo h hc (by linarith) yb (n+1)).2
      (pow_nonneg (by linarith) _)).trans (le_of_eq ?_)
    rw [div_pow]; ring
  · refine squeeze_pow (div_nonneg (by linarith) Y.le) ?_
    rw [div_lt_one Y]; linarith

/-- Steps 1 and 3 together: the Taylor polynomials converge to f. -/
lemma limit (h : AbsMono f a b) (hc : c ∈ Ioo a b) (hx : x ∈ Ioo a b) (near : |x-c| < b-c) :
    Tendsto (fun n => ∑ k ∈ Finset.range n, iteratedDeriv k f c / k ! * (x-c)^k)
      atTop (𝓝 (f x)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have r : Tendsto (fun n => R f c n x) atTop (𝓝 0) := by
    rcases lt_trichotomy x c with l|rfl|l
    · exact stepThree h hc hx.1 l (by rwa [abs_sub_comm, abs_of_pos (sub_pos.mpr l)] at near)
    · have : (fun n => R f x n x) = fun _ => 0 := by
        funext n
        simp [R, P, Finset.sum_range_succ']
      rw [this]; exact tendsto_const_nhds
    · exact stepOne h hc l hx.2
  have := r.const_sub (f x)
  simpa [R, P] using this

/-- The series converges absolutely, by Step 2. -/
lemma series (h : AbsMono f a b) (hc : c ∈ Ioo a b) (hx : x ∈ Ioo a b) (near : |x-c| < b-c) :
    HasSum (fun n : ℕ => iteratedDeriv n f c / n ! * (x-c)^n) (f x) := by
  obtain ⟨y,l,yb⟩ := exists_between (show c+|x-c| < b by linarith)
  have Y : 0 < y-c := by linarith [abs_nonneg (x-c)]
  have s : Summable (fun n : ℕ => iteratedDeriv n f c / n ! * (x-c)^n) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => f y * (|x-c|/(y-c))^n)
      ((summable_geometric_of_lt_one (by positivity)
        ((div_lt_one Y).mpr (by linarith))).mul_left _) fun n => ?_
    obtain ⟨p,q⟩ := stepTwo h hc (by linarith) yb n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg p, abs_pow]
    refine (mul_le_mul_of_nonneg_right q (by positivity)).trans (le_of_eq ?_)
    rw [div_pow]; ring
  exact (s.hasSum_iff_tendsto_nat).mpr (limit h hc hx near)

/-- The consequence in the statement: f is analytic at each point. -/
lemma analytic (h : AbsMono f a b) (hc : c ∈ Ioo a b) : AnalyticAt ℝ f c := by
  obtain ⟨r,r0,hr⟩ := exists_between (show 0 < min (c-a) (b-c) from
    lt_min (sub_pos.mpr hc.1) (sub_pos.mpr hc.2))
  obtain ⟨ra,rb⟩ := lt_min_iff.mp hr
  let p := FormalMultilinearSeries.ofScalars ℝ (fun n : ℕ => iteratedDeriv n f c / n !)
  refine ⟨p, ENNReal.ofReal r, ?_, by simpa using r0, ?_⟩
  · have := p.le_radius_of_bound (f (c+r)) (r := ⟨r,r0.le⟩) (fun n => by
      obtain ⟨u,v⟩ := stepTwo h hc (y := c+r) (by linarith) (by linarith) n
      rw [add_sub_cancel_left] at v
      rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, abs_of_nonneg u]
      exact (le_div_iff₀ (pow_pos r0 n)).mp v)
    convert this using 1
    exact ENNReal.ofReal_eq_coe_nnreal r0.le
  · intro z hz
    have hz' : |z| < r := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm] at hz
      exact (ENNReal.ofReal_lt_ofReal_iff r0).mp hz
    obtain ⟨z1,z2⟩ := abs_lt.mp hz'
    have s := series h hc (x := c+z) ⟨by linarith, by linarith⟩
      (by rw [add_sub_cancel_left]; linarith)
    rw [add_sub_cancel_left] at s
    simpa [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using s

/-- The derivatives of 1-√(1-x) are nonnegative multiples of powers of 1-x. -/
lemma rootDeriv (n : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, x < 1 →
    iteratedDeriv (n+1) (fun x : ℝ => 1-√(1-x)) x = K * (1-x)^(-(1/2:ℝ)-n) := by
  induction n with
  | zero =>
    refine ⟨1/2, by norm_num, fun x hx => ?_⟩
    have p : 0 < 1-x := sub_pos.mpr hx
    rw [zero_add, iteratedDeriv_one]
    have d := (((hasDerivAt_id x).const_sub 1).sqrt p.ne').const_sub 1
    simp only [id] at d
    rw [d.deriv, Nat.cast_zero, sub_zero, Real.rpow_neg p.le, ← Real.sqrt_eq_rpow]
    field_simp
  | succ n ih =>
    obtain ⟨K,K0,H⟩ := ih
    refine ⟨K*(1/2+n), by positivity, fun x hx => ?_⟩
    have p : 0 < 1-x := sub_pos.mpr hx
    rw [iteratedDeriv_succ]
    have ev : iteratedDeriv (n+1) (fun x : ℝ => 1-√(1-x)) =ᶠ[𝓝 x]
        fun x => K * (1-x)^(-(1/2:ℝ)-n) := by
      filter_upwards [Iio_mem_nhds hx] with z hz using H z hz
    have d := (((hasDerivAt_id x).const_sub 1).rpow_const (p := -(1/2:ℝ)-n)
      (Or.inl p.ne')).const_mul K
    simp only [id] at d
    rw [ev.deriv_eq, d.deriv, show -(1/2:ℝ)-(n+1:ℕ) = -(1/2)-n-1 by push_cast; ring]
    ring

/-- The remark of the statement: 1-√(1-x) on (0,1), with an unbounded derivative. -/
lemma root : AbsMono (fun x : ℝ => 1-√(1-x)) 0 1 ∧
    ¬ ∃ M, ∀ x ∈ Ioo (0:ℝ) 1, |deriv (fun x : ℝ => 1-√(1-x)) x| ≤ M := by
  refine ⟨⟨?_, fun n x hx => ?_⟩, ?_⟩
  · intro x hx
    exact (contDiffAt_const.sub ((contDiffAt_const.sub contDiffAt_id).sqrt
      (sub_pos.mpr hx.2).ne')).contDiffWithinAt
  · cases n with
    | zero =>
      rw [iteratedDeriv_zero]
      exact sub_nonneg.mpr (Real.sqrt_le_one.mpr (by linarith [hx.1]))
    | succ n =>
      obtain ⟨K,K0,H⟩ := rootDeriv n
      rw [H x hx.2]
      have : 0 < 1-x := sub_pos.mpr hx.2
      positivity
  · rintro ⟨M,HM⟩
    let m := |M|+1
    have m1 : 1 ≤ m := by have := abs_nonneg M; simp only [m]; linarith
    let x := 1 - (1/(2*m))^2
    have q0 : 0 < 1/(2*m) := by positivity
    have q1 : 1/(2*m) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have hx : x ∈ Ioo (0:ℝ) 1 := by constructor <;> simp only [x] <;> nlinarith
    have e : 1-x = (1/(2*m))^2 := by simp only [x]; ring
    have d := (((hasDerivAt_id x).const_sub 1).sqrt (sub_pos.mpr hx.2).ne').const_sub 1
    simp only [id] at d
    have k := HM x hx
    rw [d.deriv, e, Real.sqrt_sq q0.le] at k
    have : -(-1/(2*(1/(2*m)))) = m := by field_simp
    rw [this] at k
    have := (le_abs_self m).trans k
    simp only [m] at this
    linarith [le_abs_self M]

/-- ana.second-proofs.bernstein.proof. The expansion, the analyticity and the remark on the end b. -/
theorem bernstein :
    (∀ (f : ℝ → ℝ) (a b : ℝ), a < b → AbsMono f a b →
      (∀ c ∈ Ioo a b, ∀ x ∈ Ioo a b, |x-c| < b-c →
        HasSum (fun n : ℕ => iteratedDeriv n f c / n ! * (x-c)^n) (f x)) ∧
      AnalyticOnNhd ℝ f (Ioo a b)) ∧
    AbsMono (fun x : ℝ => 1-√(1-x)) 0 1 ∧
    ¬ ∃ M, ∀ x ∈ Ioo (0:ℝ) 1, |deriv (fun x : ℝ => 1-√(1-x)) x| ≤ M :=
  ⟨fun _ _ _ _ h => ⟨fun _ hc _ hx near => series h hc hx near, fun _ hc => analytic h hc⟩, root⟩

end Arche.Lessons.SecondProofs.AbsolutelyMonotone
