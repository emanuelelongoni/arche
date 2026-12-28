import Mathlib
import Arche.Lessons.EntirePaths.Hadamard
import Arche.Lessons.Astra.ClaimsTwoEnds1.Listing

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsTwoEnds1.Singular

open Set Real
noncomputable section

/-- Here v is the flux x²u'. The first integral avoids splitting according
to the discriminant of the indicial equation. -/
private def F (u v : ℝ → ℝ) (l x : ℝ) :=
  v x ^ 2 / x + v x * u x + l * x * u x ^ 2

variable {u v : ℝ → ℝ} {l : ℝ}

private theorem first (du : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt u (v x / x^2) x)
    (dv : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt v (-l * u x) x)
    (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt (F u v l) 0 x := by
  have a := du x hx
  have b := dv x hx
  have d := hasDerivAt_id' x
  have nx := hx.1.ne'
  convert ((((b.pow 2).div d nx).add (b.mul a)).add ((d.const_mul l).mul (a.pow 2))) using 1
  · rfl
  simp only [Pi.pow_apply]
  field_simp
  ring

private theorem upper (du : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt u (v x / x^2) x)
    (dv : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt v (-l * u x) x)
    (B : ℝ) (hb : ∀ x ∈ Ioc (0:ℝ) 1, |u x| ≤ B)
    (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : F u v l x ≤ 0 := by
  by_contra! h
  have xp := hx.1
  have xl := hx.2
  have bp := (abs_nonneg _).trans (hb 1 ⟨zero_lt_one, le_rfl⟩)
  let C := (4*B)^2 + (4*B)*B + |l| *B^2 + 1
  have cp : 0 < C := by unfold C; positivity
  let t := min (x/4) (F u v l x / (4*C))
  have tp : 0 < t := lt_min (by positivity) (by positivity)
  have tx : 2*t < x := by linarith [show t ≤ x/4 from min_le_left _ _]
  have tc : t*(4*C) ≤ F u v l x :=
    (le_div_iff₀ (by positivity : 0 < 4*C)).mp (min_le_right _ _)
  have sub : Icc t (2*t) ⊆ Ioo (0:ℝ) 1 := by
    rintro z ⟨a,b⟩
    constructor <;> linarith
  obtain ⟨z,hz,e⟩ := exists_hasDerivAt_eq_slope u (fun y => v y/y^2)
    (by linarith : t < 2*t)
    (fun y hy => (du y (sub hy)).continuousAt.continuousWithinAt)
    (fun y hy => du y (sub (Ioo_subset_Icc_self hy)))
  have zi := sub (Ioo_subset_Icc_self hz)
  have zp := zi.1
  have zt := hz.2
  have zx : z < x := by linarith
  have eq : F u v l x = F u v l z := by
    have inside : Icc z x ⊆ Ioo (0:ℝ) 1 := fun y hy => ⟨zp.trans_le hy.1, hy.2.trans_lt xl⟩
    obtain ⟨y,_,ey⟩ := exists_hasDerivAt_eq_slope (F u v l) (fun _ => 0) zx
      (fun y hy => (first du dv y (inside hy)).continuousAt.continuousWithinAt)
      (fun y hy => first du dv y (inside (Ioo_subset_Icc_self hy)))
    exact sub_eq_zero.mp (by simpa using ((eq_div_iff (sub_ne_zero.mpr zx.ne')).mp ey).symm)
  have db : |u (2*t) - u t| ≤ 2*B := by
    have p := hb (2*t) ⟨by linarith, by linarith⟩
    have q := hb t ⟨tp, by linarith⟩
    linarith [abs_sub (u (2*t)) (u t)]
  have vb : |v z / z| ≤ 4*B := by
    rw [show v z / z = z * ((u (2*t) - u t) / t) by
          rw [show 2*t - t = t by ring] at e
          rw [← e]
          field_simp,
        abs_mul, abs_of_pos zp, abs_div, abs_of_pos tp, ← mul_div_assoc]
    apply (div_le_iff₀ tp).mpr
    nlinarith [mul_le_mul_of_nonneg_left db zp.le]
  have ub := hb z (Ioo_subset_Ioc_self zi)
  have bound : (v z / z)^2 + (v z / z) * u z + l * u z ^ 2 ≤ C := by
    have sq := pow_le_pow_left₀ (abs_nonneg _) vb 2
    have usq := pow_le_pow_left₀ (abs_nonneg _) ub 2
    rw [sq_abs] at sq usq
    have prod := mul_le_mul vb ub (abs_nonneg _) (by positivity)
    rw [← abs_mul] at prod
    unfold C
    linarith [le_abs_self (v z / z * u z),
      mul_le_mul (le_abs_self l) usq (sq_nonneg _) (abs_nonneg _)]
  have he : F u v l z = z * ((v z / z)^2 + (v z / z) * u z + l * u z ^ 2) := by
    unfold F
    field_simp
  linarith only [eq, he, tc, mul_le_mul_of_nonneg_left bound zp.le,
    mul_lt_mul_of_pos_right (show z < 4*t by linarith) cp]

/-- The flux form needs no differentiability at the held endpoint. -/
theorem no_tones (l : ℝ) (u v : ℝ → ℝ)
    (du : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt u (v x / x^2) x)
    (dv : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt v (-l * u x) x)
    (cu : ContinuousOn u (Ioc 0 1)) (h1 : u 1 = 0)
    (bound : ∃ B, ∀ x ∈ Ioc (0:ℝ) 1, |u x| ≤ B) :
    ∀ x ∈ Ioc (0:ℝ) 1, u x = 0 := by
  obtain ⟨B,hb⟩ := bound
  obtain ⟨n,hn⟩ := exists_nat_gt (2*(4-l))
  let g := fun x : ℝ => x^(n+1)*u x^2
  have mg : MonotoneOn g (Ioc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 1)
      ((continuousOn_id.pow _).mul (cu.pow 2))
      (f' := fun x => x^n * (((n:ℝ)+1)*u x^2 + 2*(v x/x)*u x)) ?_ ?_
    · rw [interior_Ioc]
      intro x hx
      have xp := hx.1
      apply HasDerivAt.hasDerivWithinAt
      convert (hasDerivAt_pow (n+1) x).mul ((du x hx).pow 2) using 1
      simp only [Pi.pow_apply, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
      field_simp
      ring
    · rw [interior_Ioc]
      intro x hx
      have xp := hx.1
      have eq : (v x/x)^2 + (v x/x)*u x + l*u x^2 = F u v l x / x := by
        unfold F
        field_simp
      have b := eq.le.trans (div_nonpos_of_nonpos_of_nonneg (upper du dv B hb x hx) xp.le)
      apply mul_nonneg (pow_nonneg xp.le _)
      have p : 0 ≤ 3*((n:ℝ)+1) - 2*(4-l) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith only [mul_nonneg p (sq_nonneg (u x)), sq_nonneg (v x/x + 2*u x), b]
  intro x hx
  have e := mg hx (show (1:ℝ) ∈ Ioc 0 1 from ⟨zero_lt_one, le_rfl⟩) hx.2
  simp only [g, h1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at e
  by_contra h
  have xp := hx.1
  exact (not_lt.mpr e) (by positivity)

open Filter Metric Complex
open scoped Topology Nat

/-- b = 2-a. The regular solution with value one at zero is P(λx^b). -/
def coeff (b : ℝ) : ℕ → ℂ
  | 0 => 1
  | n+1 => -coeff b n / (b * ((n:ℂ)+1) * (1+b*n))

def term (b : ℝ) (n : ℕ) (z : ℂ) := coeff b n * z^n
def aux (b : ℝ) (n : ℕ) (z : ℂ) := term b n z / (1+b*n)
def P (b : ℝ) (z : ℂ) := ∑' n, term b n z
def Q (b : ℝ) (z : ℂ) := ∑' n, aux b n z
def maj (b r : ℝ) (n : ℕ) := ((√r/b)^n / (n ! : ℝ))^2

variable {b : ℝ}

theorem estimate (hb : 0 < b) (h1 : b ≤ 1) {r : ℝ} {z : ℂ} (hz : ‖z‖ ≤ r)
    (n : ℕ) : ‖term b n z‖ ≤ maj b r n := by
  have hr := (norm_nonneg _).trans hz
  induction n with
  | zero => simp [term, coeff, maj]
  | succ n ih =>
    have e : ‖term b (n+1) z‖ =
        ‖term b n z‖ * ‖z‖ / (b*((n:ℝ)+1)*(1+b*n)) := by
      unfold term
      rw [coeff, pow_succ, div_mul_eq_mul_div, norm_div, norm_mul, norm_neg, norm_mul,
        norm_mul, norm_mul, norm_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_one,
        ← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_add,
        Complex.norm_real, Complex.norm_real, Complex.norm_real]
      simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ b),
        abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1),
        abs_of_nonneg (by positivity : 0 ≤ 1+b*n)]
      ring
    rw [e]
    calc
      _ ≤ maj b r n * r / (b*((n:ℝ)+1)*(b*((n:ℝ)+1))) := by
        have hm : 0 ≤ maj b r n := by unfold maj; positivity
        gcongr
        linarith
      _ = _ := by
        unfold maj
        rw [pow_succ, Nat.factorial_succ]
        push_cast
        field_simp
        rw [pow_succ (√r/b) n, mul_pow, div_pow (√r) b 2, Real.sq_sqrt hr]
        field_simp

theorem estimateQ (hb : 0 < b) (h1 : b ≤ 1) {r : ℝ} {z : ℂ} (hz : ‖z‖ ≤ r)
    (n : ℕ) : ‖aux b n z‖ ≤ maj b r n := by
  unfold aux
  rw [norm_div]
  refine (div_le_self (norm_nonneg _) ?_).trans (estimate hb h1 hz n)
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_mul,
    ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
  exact le_trans (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (le_abs_self _)

theorem majorant (hb : 0 < b) (r : ℝ) :
    Summable (maj b r) ∧ (∑' n, maj b r n) ≤ Real.exp (2/b * r^((1:ℝ)/2)) := by
  let t := √r/b
  have ht : 0 ≤ t := by unfold t; positivity
  have he : HasSum (fun n : ℕ => t^n / (n ! : ℝ)) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial t).hasSum
  have hm : ∀ n : ℕ, maj b r n ≤ t^n / (n ! : ℝ) * Real.exp t := by
    intro n
    unfold maj
    rw [sq]
    exact mul_le_mul_of_nonneg_left ((he.summable.le_tsum n (fun i _ => by positivity)).trans_eq he.tsum_eq) (by positivity)
  have summ := Summable.of_nonneg_of_le (fun n => show 0 ≤ maj b r n by unfold maj; positivity)
    hm (he.summable.mul_right _)
  refine ⟨summ, (summ.tsum_le_tsum hm (he.summable.mul_right _)).trans_eq ?_⟩
  rw [(he.mul_right _).tsum_eq, ← Real.exp_add, ← Real.sqrt_eq_rpow]
  unfold t
  congr 1
  ring

theorem analyticSeries (hb : 0 < b) (A : ℕ → ℂ → ℂ)
    (dA : ∀ i, Differentiable ℂ (A i))
    (hA : ∀ {r : ℝ} {w : ℂ}, ‖w‖ ≤ r → ∀ i, ‖A i w‖ ≤ maj b r i) (z : ℂ) :
    HasSum (fun n => A n z) (∑' n, A n z) ∧
    DifferentiableAt ℂ (fun w => ∑' n, A n w) z ∧
    HasSum (fun n => deriv (A n) z) (deriv (fun w => ∑' n, A n w) z) := by
  have sm := (majorant hb (‖z‖+1)).1
  have bound : ∀ n w, w ∈ ball (0:ℂ) (‖z‖+1) → ‖A n w‖ ≤ maj b (‖z‖+1) n :=
    fun n w hw => hA (by simpa using (mem_ball.1 hw).le) n
  have hz : z ∈ ball (0:ℂ) (‖z‖+1) := by simp
  exact ⟨(Summable.of_norm_bounded sm (fun n => bound n z hz)).hasSum,
    (Complex.differentiableOn_tsum_of_summable_norm sm
      (fun i => (dA i).differentiableOn) isOpen_ball bound).differentiableAt (isOpen_ball.mem_nhds hz),
    Complex.hasSum_deriv_of_summable_norm sm
      (fun i => (dA i).differentiableOn) isOpen_ball bound hz⟩

theorem eqs (hb : 0 < b) (h1 : b ≤ 1) (z : ℂ) :
    HasDerivAt (P b) (-Q b z / b) z ∧
    DifferentiableAt ℂ (Q b) z ∧ Q b z + b*z*deriv (Q b) z = P b z := by
  obtain ⟨p,dp,ps⟩ := analyticSeries hb (term b) (by intro i; unfold term; fun_prop)
    (estimate hb h1) z
  obtain ⟨q,dq,qs⟩ := analyticSeries hb (aux b) (by intro i; unfold aux term; fun_prop)
    (estimateQ hb h1) z
  have ne (n : ℕ) : 1 + (b:ℂ)*n ≠ 0 := by
    exact_mod_cast (by positivity : 1+b*(n:ℝ) ≠ 0)
  have dn (n : ℕ) : HasDerivAt (term b n) (coeff b n * (n * z^(n-1))) z :=
    (hasDerivAt_pow n z).const_mul _
  refine ⟨?_, dq, ?_⟩
  · have hs := (hasSum_nat_add_iff' 1).2 ps
    simp only [Finset.range_one, Finset.sum_singleton, (dn 0).deriv, Nat.cast_zero,
      zero_mul, mul_zero, sub_zero] at hs
    have e : deriv (P b) z = -Q b z / b := hs.unique (by
      convert q.neg.div_const (b:ℂ) using 1
      funext n
      simp only [(dn (n+1)).deriv, coeff, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel,
        aux, term]
      have nz : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have nb : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
      have := ne n
      field_simp
      rfl)
    rw [← e]
    exact dp.hasDerivAt
  · refine (q.add (qs.mul_left ((b:ℂ)*z))).unique ?_
    convert p using 1
    funext n
    rw [show deriv (aux b n) z = _ from ((dn n).div_const (1+(b:ℂ)*n)).deriv]
    unfold aux term
    have := ne n
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.add_sub_cancel, pow_succ]
      field_simp
    rfl

def Y (b : ℝ) (z : ℂ) (x : ℝ) := P b (z * ↑(x^b))
def V (b : ℝ) (z : ℂ) (x : ℝ) := -z * x * Q b (z * ↑(x^b))

set_option maxHeartbeats 600000 in
theorem sol (hb : 0 < b) (h1 : b ≤ 1) (z : ℂ) :
    Continuous (Y b z) ∧ Continuous (V b z) ∧
    Y b z 0 = 1 ∧ V b z 0 = 0 ∧ Y b z 1 = P b z ∧
    ∀ x : ℝ, 0 < x → HasDerivAt (Y b z) (V b z x / ↑(x^(2-b))) x ∧
      HasDerivAt (V b z) (-z * Y b z x) x := by
  have cp : Continuous (P b) := continuous_iff_continuousAt.mpr fun w =>
    (eqs hb h1 w).1.continuousAt
  have cq : Continuous (Q b) := continuous_iff_continuousAt.mpr fun w =>
    (eqs hb h1 w).2.1.continuousAt
  have cr : Continuous (fun x : ℝ => x^b) :=
    continuous_id'.rpow_const (fun _ => Or.inr hb.le)
  refine ⟨cp.comp (continuous_const.mul (continuous_ofReal.comp cr)),
    (continuous_const.mul continuous_ofReal).mul (cq.comp (continuous_const.mul
      (continuous_ofReal.comp cr))), ?_, by simp [V], by simp [Y], ?_⟩
  · simp only [Y, Real.zero_rpow hb.ne', ofReal_zero, mul_zero, P]
    rw [tsum_eq_single 0]
    · simp [term, coeff]
    · intro n hn
      simp [term, zero_pow hn]
  intro x hx
  obtain ⟨dp,dq,eq⟩ := eqs hb h1 (z * ↑(x^b))
  have da := (((hasDerivAt_id' x).rpow_const (p := b) (.inl hx.ne')).ofReal_comp).const_mul z
  have dx := ((hasDerivAt_id' x).ofReal_comp).const_mul (-z)
  have nx : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have nb : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  constructor
  · apply (dp.comp x da).congr_deriv
    unfold V
    rw [Real.rpow_sub_one hx.ne', Real.rpow_sub hx, Real.rpow_two]
    push_cast
    field_simp
  · apply (dx.mul (dq.hasDerivAt.comp x da)).congr_deriv
    unfold Y
    rw [Function.comp_apply, ← eq, Real.rpow_sub_one hx.ne']
    push_cast
    field_simp
    ring

theorem flat {g d : ℝ → ℝ} (hc : Continuous g) (endpoints : g 0 = g 1)
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt g (d x) x)
    (hp : ∀ x ∈ Ioo (0:ℝ) 1, 0 ≤ d x) :
    ∀ x ∈ Ioo (0:ℝ) 1, d x = 0 := by
  have mg : MonotoneOn g (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hc.continuousOn (f' := d) ?_ ?_
    · rw [interior_Icc]
      exact fun x hx => (hd x hx).hasDerivWithinAt
    · rwa [interior_Icc]
  intro x hx
  have h : g =ᶠ[𝓝 x] fun _ => g 1 := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    have yl := Ioo_subset_Icc_self hy
    exact (mg yl ⟨zero_le_one,le_rfl⟩ hy.2.le).antisymm
      (endpoints ▸ mg ⟨le_rfl,zero_le_one⟩ yl hy.1.le : g 1 ≤ g y)
  exact (hd x hx).unique ((hasDerivAt_const x (g 1)).congr_of_eventuallyEq h)

theorem root (hb : 0 < b) (h1 : b ≤ 1) (z : ℂ) (hz : P b z = 0) :
    z.im = 0 ∧ 0 < z.re := by
  obtain ⟨cy,cv,y0,v0,y1,dy⟩ := sol hb h1 z
  let c := fun x => V b z x * (starRingEnd ℂ) (Y b z x)
  have cc : Continuous c := by unfold c; fun_prop
  have ends : c 0 = c 1 := by simp [c, v0, y1, hz]
  have dc (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      HasDerivAt c (-z * ↑(normSq (Y b z x)) + ↑(normSq (V b z x) / x^(2-b))) x := by
    obtain ⟨a,d⟩ := dy x hx.1
    have w := conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x a
    apply (d.mul w).congr_deriv
    change -z * Y b z x * (starRingEnd ℂ) (Y b z x) +
      V b z x * (starRingEnd ℂ) (V b z x / ↑(x^(2-b))) = _
    rw [mul_assoc, mul_conj, map_div₀, conj_ofReal, ← mul_div_assoc, mul_conj, ofReal_div]
  obtain ⟨t,ht,ne⟩ : ∃ t ∈ Ioo (0:ℝ) 1, Y b z t ≠ 0 := by
    by_contra! h
    have m : (0:ℝ) ∈ closure (Ioo (0:ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact ⟨le_rfl, zero_le_one⟩
    exact one_ne_zero (y0.symm.trans (closure_minimal (s := Ioo (0:ℝ) 1)
      (t := {x | Y b z x = 0}) h (isClosed_eq cy continuous_const) m))
  have nt := normSq_pos.mpr ne
  have im : z.im = 0 := by
    have e := flat (g := fun x => -z.im * (c x).im)
      (d := fun x => z.im^2 * normSq (Y b z x))
      (by fun_prop) (by rw [ends]) (fun x hx => by
        apply ((imCLM.hasFDerivAt.comp_hasDerivAt x (dc x hx)).const_mul (-z.im)).congr_deriv
        simp
        ring) (fun x _ => mul_nonneg (sq_nonneg _) (normSq_nonneg _)) t ht
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_right nt.ne')
  refine ⟨im, ?_⟩
  by_contra! le
  have e := flat (g := fun x => (c x).re)
    (d := fun x => -z.re * normSq (Y b z x) + normSq (V b z x) / x^(2-b))
    (by fun_prop) (by rw [ends]) (fun x hx => by
      apply (reCLM.hasFDerivAt.comp_hasDerivAt x (dc x hx)).congr_deriv
      simp) (fun x hx => add_nonneg (mul_nonneg (neg_nonneg.mpr le) (normSq_nonneg _))
        (div_nonneg (normSq_nonneg _) (Real.rpow_nonneg hx.1.le _))) t ht
  have et := div_nonneg (normSq_nonneg (V b z t)) (Real.rpow_nonneg ht.1.le (2-b))
  have zr : z.re = 0 := by nlinarith
  have zz : z = 0 := Complex.ext zr im
  exact zero_ne_one (hz.symm.trans (by simpa [Y, zz] using y0))


theorem energy {a : ℝ} (ha : 0 < a)
    (du : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt u (v x / x^a) x)
    (dv : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt v (-l * u x) x)
    (cu : ContinuousOn u (Ioc 0 1)) (cv : ContinuousOn v (Ioc 0 1))
    (h1 : u 1 = 0) (k1 : v 1 = 0) : ∀ x ∈ Ioc (0:ℝ) 1, v x = 0 ∧ u x = 0 := by
  intro t ht
  let C := 1/t^a + |l|
  let E := fun x => Real.exp (C*x)*(u x^2 + v x^2)
  have st : Icc t 1 ⊆ Ioc (0:ℝ) 1 := fun _ h => ⟨ht.1.trans_le h.1,h.2⟩
  have mg : MonotoneOn E (Icc t 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t 1)
      ((by fun_prop : Continuous (fun x => Real.exp (C*x))).continuousOn.mul
        (((cu.mono st).pow 2).add ((cv.mono st).pow 2)))
      (f' := fun x => Real.exp (C*x) * (C*(u x^2 + v x^2) + (1/x^a-l)*(2*u x*v x))) ?_ ?_
    · rw [interior_Icc]
      intro x hx
      have xi : x ∈ Ioo (0:ℝ) 1 := ⟨ht.1.trans hx.1,hx.2⟩
      apply HasDerivAt.hasDerivWithinAt
      apply ((((hasDerivAt_id' x).const_mul C).exp).mul
        (((du x xi).pow 2).add ((dv x xi).pow 2))).congr_deriv
      simp only [Pi.add_apply, Pi.pow_apply, div_eq_mul_inv]
      ring
    · rw [interior_Icc]
      intro x hx
      have tp := ht.1
      have xp := tp.trans hx.1
      have q : 1/x^a ≤ 1/t^a := by gcongr; exact hx.1.le
      have q' : 0 ≤ 1/x^a := by positivity
      have cq : 0 ≤ C - (1/x^a-l) := by unfold C; linarith [neg_le_abs l]
      have cq' : 0 ≤ C + (1/x^a-l) := by unfold C; linarith [le_abs_self l]
      exact mul_nonneg (Real.exp_pos _).le (by
        linarith only [mul_nonneg cq (sq_nonneg (u x-v x)), mul_nonneg cq' (sq_nonneg (u x+v x))])
  have e := mg ⟨le_rfl, ht.2⟩ ⟨ht.2, le_rfl⟩ ht.2
  simp only [E, h1, k1, zero_pow (by decide : 2 ≠ 0), add_zero, mul_zero] at e
  have nn := nonpos_of_mul_nonpos_right e (Real.exp_pos _)
  constructor <;> nlinarith [sq_nonneg (u t),sq_nonneg (v t)]

theorem realSol (hb : 0 < b) (h1 : b ≤ 1) (l : ℝ) :
    ∃ U W : ℝ → ℝ, Continuous U ∧ Continuous W ∧ U 0 = 1 ∧ W 0 = 0 ∧
      U 1 = (P b l).re ∧ W 1 = (-l * Q b l).re ∧
      ∀ x : ℝ, 0 < x → HasDerivAt U (W x / x^(2-b)) x ∧ HasDerivAt W (-l * U x) x := by
  obtain ⟨cy,cv,y0,v0,y1,dy⟩ := sol hb h1 l
  refine ⟨fun x => (Y b l x).re, fun x => (V b l x).re, cy.re, cv.re,
    by simp [y0], by simp [v0], by simp [y1], by simp [V], ?_⟩
  intro x hx
  obtain ⟨a,d⟩ := dy x hx
  constructor
  · apply (reCLM.hasFDerivAt.comp_hasDerivAt x a).congr_deriv
    simp
  · apply (reCLM.hasFDerivAt.comp_hasDerivAt x d).congr_deriv
    simp

theorem simple (hb : 0 < b) (h1 : b ≤ 1) (z : ℂ) (hz : P b z = 0) :
    deriv (P b) z ≠ 0 := by
  obtain ⟨im, pos⟩ := root hb h1 z hz
  have zz : (z.re:ℂ) = z := Complex.ext rfl im.symm
  obtain ⟨U,W,cu,cw,u0,_,u1,w1,d⟩ := realSol hb h1 z.re
  rw [zz,hz,zero_re] at u1
  rw [zz] at w1
  rw [(eqs hb h1 z).1.deriv]
  intro he
  have qz : Q b z = 0 := neg_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right (by exact_mod_cast hb.ne'))
  rw [qz,mul_zero,zero_re] at w1
  have h := energy (a := 2-b) (by linarith) (fun x hx => (d x hx.1).1)
    (fun x hx => (d x hx.1).2) cu.continuousOn cw.continuousOn u1 w1
  have m : (0:ℝ) ∈ closure (Ioc (0:ℝ) 1) := by
    rw [closure_Ioc zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  exact one_ne_zero (u0.symm.trans (closure_minimal (s := Ioc (0:ℝ) 1)
    (t := {x | U x = 0}) (fun x hx => (h x hx).2) (isClosed_eq cu continuous_const) m))


/-- Small flux somewhere arbitrarily near the singular endpoint. -/
theorem small_flux {a : ℝ} (ha : 1 ≤ a)
    (du : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt u (v x / x^a) x)
    (cu : ContinuousOn u (Ioc 0 1)) (B : ℝ) (hb : ∀ x ∈ Ioc (0:ℝ) 1, |u x| ≤ B)
    {r e : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (he : 0 < e) :
    ∃ x ∈ Ioo (0:ℝ) r, |v x| < e := by
  obtain ⟨t, tl, tp, tr⟩ := ((Real.tendsto_log_nhdsGT_zero.eventually
    (eventually_lt_atBot (Real.log r - 2*B/e))) |>.and
    (eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds hr)))).exists
  change 0 < t at tp
  change t < r at tr
  obtain ⟨x,hx,eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope u (fun x => v x / x^a) tr
    (cu.mono fun _ hy => ⟨tp.trans_le hy.1,hy.2.trans hr'⟩)
    (fun _ hy => du _ ⟨tp.trans hy.1, hy.2.trans_le hr'⟩)
    Real.log (fun x => x⁻¹)
    (fun _ hy => (Real.continuousAt_log (tp.trans_le hy.1).ne').continuousWithinAt)
    (fun _ hy => Real.hasDerivAt_log (tp.trans hy.1).ne')
  have xp := tp.trans hx.1
  have x1 := hx.2.trans_le hr'
  have gap := sub_pos.mpr (Real.log_lt_log tp tr)
  refine ⟨x,⟨xp,hx.2⟩,?_⟩
  have h : v x = (u r-u t)/(Real.log r-Real.log t) * (x^a/x) := by
    field_simp at eq ⊢
    linarith
  rw [h, abs_mul, abs_div, abs_of_pos gap, abs_of_pos (by positivity : 0 < x^a/x)]
  refine lt_of_le_of_lt (mul_le_of_le_one_right (by positivity)
    ((div_le_one xp).mpr ?_)) ?_
  · simpa using Real.rpow_le_rpow_of_exponent_ge xp x1.le ha
  · apply (div_lt_iff₀ gap).mpr
    linarith [(div_lt_iff₀ he).mp (show 2*B/e < Real.log r-Real.log t by linarith),
      abs_sub (u r) (u t), hb r ⟨hr,hr'⟩, hb t ⟨tp,tr.le.trans hr'⟩]

theorem wronskian {a : ℝ} (ha : 1 ≤ a)
    (du : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt u (v x / x^a) x)
    (dv : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt v (-l * u x) x)
    (cu : ContinuousOn u (Ioc 0 1)) (cv : ContinuousOn v (Ioc 0 1))
    (B : ℝ) (hb : ∀ x ∈ Ioc (0:ℝ) 1, |u x| ≤ B)
    {U W : ℝ → ℝ} (cU : Continuous U) (cW : Continuous W) (w0 : W 0 = 0)
    (d : ∀ x : ℝ, 0 < x → HasDerivAt U (W x / x^a) x ∧ HasDerivAt W (-l * U x) x) :
    u 1 * W 1 - v 1 * U 1 = 0 := by
  let f := fun x => u x * W x - v x * U x
  have cf : ContinuousOn f (Ioc 0 1) :=
    (cu.mul cW.continuousOn).sub (cv.mul cU.continuousOn)
  by_contra hn
  have hp : 0 < |f 1| := abs_pos.mpr hn
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (cU.continuousOn (s := Icc 0 1))
  have lp : 0 ≤ L := (norm_nonneg _).trans (hL 0 ⟨le_rfl,zero_le_one⟩)
  have bp := (abs_nonneg _).trans (hb 1 ⟨zero_lt_one, le_rfl⟩)
  let e := |f 1| / (B+L+1)
  have ep : 0 < e := by unfold e; positivity
  obtain ⟨r,rp,hr⟩ := Metric.continuousAt_iff.mp (cW.continuousAt (x := 0)) e ep
  obtain ⟨x,⟨xp,xr⟩,vx⟩ := small_flux ha du cu B hb (lt_min rp zero_lt_one) (min_le_right _ _) ep
  obtain ⟨xr',xl⟩ := lt_min_iff.mp xr
  have wx : |W x| < e := by simpa [Real.dist_eq,w0] using hr (show dist x 0 < r by
    simpa [Real.dist_eq, abs_of_pos xp] using xr')
  obtain ⟨y,hy,eq⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) xl
    (cf.mono fun _ hz => ⟨xp.trans_le hz.1,hz.2⟩) (fun y hy => by
      have yi : y ∈ Ioo (0:ℝ) 1 := ⟨xp.trans hy.1,hy.2⟩
      apply (((du y yi).mul (d y yi.1).2).sub ((dv y yi).mul (d y yi.1).1)).congr_deriv
      simp only [div_eq_mul_inv]
      ring)
  have ev : f 1 = f x := sub_eq_zero.mp (by simpa using
    ((eq_div_iff (sub_ne_zero.mpr xl.ne')).mp eq).symm)
  have lhs : |f 1| ≤ B*e + e*L := by
    rw [ev]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul (hb x ⟨xp,xl.le⟩) wx.le (abs_nonneg _) bp)
      (mul_le_mul vx.le (hL x ⟨xp.le,xl.le⟩) (abs_nonneg _) ep.le)
  have ee : e * (B+L+1) = |f 1| := div_mul_cancel₀ _ (by positivity)
  linarith

/-- The equation on (0,1] uses the flux v=x^a u', with one-sided
derivatives at the held endpoint. -/
def tone (a l : ℝ) : Prop :=
  ∃ u v : ℝ → ℝ,
    (∀ x ∈ Ioc (0:ℝ) 1, HasDerivWithinAt u (v x / x^a) (Ioc 0 1) x) ∧
    (∀ x ∈ Ioc (0:ℝ) 1, HasDerivWithinAt v (-l * u x) (Ioc 0 1) x) ∧
    (∃ B, ∀ x ∈ Ioc (0:ℝ) 1, |u x| ≤ B) ∧ u 1 = 0 ∧
    ∃ x ∈ Ioc (0:ℝ) 1, u x ≠ 0

theorem tone_iff (hb : 0 < b) (h1 : b ≤ 1) (l : ℝ) : tone (2-b) l ↔ P b l = 0 := by
  obtain ⟨U,W,cu,cw,u0,w0,u1,_,d⟩ := realSol hb h1 l
  constructor
  · rintro ⟨u,v,du,dv,⟨B,hB⟩,hu,x,hx,nx⟩
    have uc : ContinuousOn u (Ioc 0 1) := fun y hy => (du y hy).continuousWithinAt
    have vc : ContinuousOn v (Ioc 0 1) := fun y hy => (dv y hy).continuousWithinAt
    have der {f g : ℝ → ℝ}
        (h : ∀ y ∈ Ioc (0:ℝ) 1, HasDerivWithinAt f (g y) (Ioc 0 1) y) :
        ∀ y ∈ Ioo (0:ℝ) 1, HasDerivAt f (g y) y :=
      fun y hy => (h y (Ioo_subset_Ioc_self hy)).hasDerivAt
        (mem_of_superset (isOpen_Ioo.mem_nhds hy) Ioo_subset_Ioc_self)
    have ud := der (g := fun y => v y/y^(2-b)) du
    have vd := der (g := fun y => -l*u y) dv
    have rel := wronskian (a := 2-b) (l := l) (by linarith) ud vd uc vc B hB cu cw w0 d
    have ne : v 1 ≠ 0 := fun h => nx ((energy (a := 2-b) (l := l)
      (by linarith) ud vd uc vc hu h x hx).2)
    rw [hu,zero_mul,zero_sub,neg_eq_zero,mul_eq_zero] at rel
    have hr := u1.symm.trans (rel.resolve_left ne)
    have co (n : ℕ) : (starRingEnd ℂ) (coeff b n) = coeff b n := by
      induction n with
      | zero => simp [coeff]
      | succ n ih => simp [coeff, ih]
    have conj : (starRingEnd ℂ) (P b l) = P b l := by
      simp [P,term,Complex.conj_tsum,co]
    exact Complex.ext hr (by have e := congrArg Complex.im conj; simp at e; simp; linarith)
  · intro h
    obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (cu.continuousOn (s := Icc 0 1))
    refine ⟨U,W,fun x hx => (d x hx.1).1.hasDerivWithinAt,
      fun x hx => (d x hx.1).2.hasDerivWithinAt,⟨L,fun x hx => hL x ⟨hx.1.le,hx.2⟩⟩,
      by rw [u1,h,zero_re],?_⟩
    by_contra! h
    have m : (0:ℝ) ∈ closure (Ioc (0:ℝ) 1) := by
      rw [closure_Ioc zero_ne_one]
      exact ⟨le_rfl, zero_le_one⟩
    exact one_ne_zero (u0.symm.trans (closure_minimal (s := Ioc (0:ℝ) 1)
      (t := {x | U x = 0}) h (isClosed_eq cu continuous_const) m))


open Arche.Lessons.EntirePaths.Hadamard Arche.Lessons.EntirePaths.Canonical

theorem at_zero (b : ℝ) : P b 0 = 1 ∧ Q b 0 = 1 := by
  constructor
  · unfold P
    rw [tsum_eq_single 0]
    · simp [term, coeff]
    · intro n hn
      simp [term, zero_pow hn]
  · unfold Q
    rw [tsum_eq_single 0]
    · simp [aux,term, coeff]
    · intro n hn
      simp [aux,term, zero_pow hn]

def spectrum (b : ℝ) : Set ℝ := {t | P b t = 0}

theorem spectralProduct (hb : 0 < b) (h1 : b ≤ 1) :
    ∀ r : ℝ, HasProdUniformlyOn (fun (t : spectrum b) (z : ℂ) => 1 - z / (t.val:ℂ))
      (P b) (closedBall 0 r) := by
  have p0 := (at_zero b).1
  have np : P b 0 ≠ 0 := by rw [p0]; exact one_ne_zero
  have dn : Differentiable ℂ (P b) := fun z => (eqs hb h1 z).1.differentiableAt
  have hn : P b ≠ 0 := fun h => np (congrFun h 0)
  have gr : ∀ z, ‖P b z‖ ≤ 1 * Real.exp (2/b * ‖z‖^((1:ℝ)/2)) := by
    intro z
    obtain ⟨sm,le⟩ := majorant hb ‖z‖
    rw [one_mul]
    have hs : Summable (fun n => ‖term b n z‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (estimate hb h1 le_rfl) sm
    exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum (estimate hb h1 le_rfl) sm).trans le)
  let A := fun t : spectrum b => (t.val:ℂ)
  have An : ∀ t, A t ≠ 0 := fun t h => np ((congrArg (P b) h.symm).trans t.property)
  have counts (w : ℂ) (_ : w ≠ 0) : {t | A t = w}.encard = analyticOrderAt (P b) w := by
    by_cases hw : P b w = 0
    · obtain ⟨im,_⟩ := root hb h1 w hw
      have e : (w.re:ℂ) = w := Complex.ext rfl im.symm
      let i : spectrum b := ⟨w.re,show P b w.re = 0 by rw [e,hw]⟩
      have eq : {t | A t = w} = {i} := by
        ext t
        change A t = w ↔ t = i
        constructor
        · intro h
          exact Subtype.ext (ofReal_injective (h.trans e.symm))
        · rintro rfl
          exact e
      rw [eq,encard_singleton,(dn.analyticAt w).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
        hw (simple hb h1 w hw)]
    · rw [(dn.analyticAt w).analyticOrderAt_eq_zero.mpr hw,Set.encard_eq_zero]
      exact eq_empty_iff_forall_notMem.mpr fun t ht =>
        hw (by rw [← show A t = w from ht]; exact t.property)
  obtain ⟨_,conv,H,hH,expan⟩ := hadamard dn hn (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (0:ℝ) < 1) (by positivity : 0 < 2/b) gr A An counts
  have fl : ⌊(1:ℝ)/2⌋₊ = 0 := by norm_num
  have m : analyticOrderNatAt (P b) 0 = 0 := by
    simp [analyticOrderNatAt, (dn.analyticAt 0).analyticOrderAt_eq_zero.mpr np]
  rw [fl] at hH
  have eH := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hH)
  simp only [fl, E, Finset.range_zero, Finset.sum_empty, Complex.exp_zero, mul_one] at conv expan
  have eH' : ∀ z, H.eval z = H.coeff 0 := fun z => by conv_lhs => rw [eH, Polynomial.eval_C]
  simp only [m, pow_zero, one_mul, eH'] at expan
  have c : Complex.exp (H.coeff 0) = 1 := by simpa [p0] using (expan 0).symm
  simp only [c,one_mul] at expan
  rw [show P b = _ from funext expan]
  exact conv

open Polynomial in
theorem infinite_spectrum (hb : 0 < b) (h1 : b ≤ 1) : (spectrum b).Infinite := by
  classical
  intro fin
  let _ : Fintype (spectrum b) := fin.fintype
  let f : ℂ[X] := ∏ t : spectrum b, (1 - X * C ((t.val:ℂ)⁻¹))
  have fe : P b = fun z => f.eval z := by
    funext z
    have e := (spectralProduct hb h1 ‖z‖).hasProd (x := z) (by simp)
    rw [← e.tprod_eq, tprod_fintype]
    simp [f,Polynomial.eval_prod,div_eq_mul_inv]
    exact Finset.prod_congr rfl fun t _ => by rw [mul_comm]
  let g : ℂ[X] := C (-(b:ℂ)) * derivative f
  have ge : Q b = fun z => g.eval z := by
    funext z
    have h := (eqs hb h1 z).1.deriv
    rw [fe, Polynomial.deriv] at h
    simp only [g,eval_mul,eval_C,h]
    have nb : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    field_simp
  have id : f = g + C (b:ℂ) * (X * derivative g) := by
    apply Polynomial.funext
    intro z
    have h := (eqs hb h1 z).2.2
    rw [ge,fe,Polynomial.deriv] at h
    simp only [eval_add,eval_mul,eval_C,eval_X]
    rw [← mul_assoc]
    exact h.symm
  have nz : f ≠ 0 := by
    intro h
    have e := (at_zero b).1
    rw [fe,h] at e
    simp at e
  have top : g.coeff f.natDegree = 0 := by
    unfold g
    rw [coeff_C_mul, coeff_derivative,
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), zero_mul, mul_zero]
  have zero : (X * derivative g).coeff f.natDegree = 0 := by
    generalize f.natDegree = n at top ⊢
    cases n with
    | zero => exact coeff_X_mul_zero _
    | succ n => rw [coeff_X_mul, coeff_derivative, top,zero_mul]
  have eq := congrArg (fun p : ℂ[X] => p.coeff f.natDegree) id
  simp only [coeff_natDegree, coeff_add, coeff_C_mul, zero, top, mul_zero, add_zero] at eq
  exact leadingCoeff_ne_zero.mpr nz eq

/-- The nonzero bounded modes have precisely this increasing sequence of
parameters. The parameter of P is b=2-a, and its linear coefficient at
the origin gives the reciprocal sum by the genus-zero factorisation. -/
theorem gentle_ends (a : ℝ) (ha : 1 ≤ a) (ha' : a < 2) :
    ∃ f : ℕ → ℝ, StrictMono f ∧ (∀ n, 0 < f n) ∧ Set.range f = {l | tone a l} ∧
    HasSum (fun n => 1/f n) (1/(2-a)) := by
  let b := 2-a
  have hb : 0 < b := sub_pos.mpr ha'
  have h1 : b ≤ 1 := by unfold b; linarith
  have eq : {l | tone a l} = spectrum b := by
    ext l
    have e := tone_iff hb h1 l
    rw [show 2-b = a by unfold b;ring] at e
    exact e
  have hp : ∀ t ∈ spectrum b, 0 < t := fun t ht => by simpa using (root hb h1 t ht).2
  have der : deriv (P b) 0 = -((1/b:ℝ):ℂ) := by
    rw [(eqs hb h1 0).1.deriv,(at_zero b).2]
    simp [div_eq_mul_inv]
  rw [eq]
  exact Listing.enumerate (spectrum b) hp (infinite_spectrum hb h1)
    (Listing.productSum (spectrum b) hp (P b) (fun z => (eqs hb h1 z).1.differentiableAt)
      (1/b) der (spectralProduct hb h1))

end
end Arche.Lessons.Astra.ClaimsTwoEnds1.Singular

