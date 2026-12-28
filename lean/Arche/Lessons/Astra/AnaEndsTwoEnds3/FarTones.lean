import Arche.Lessons.Astra.AnaEndsTwoEnds2.Tones

/-! # High tones and the travel time

We use the phase of the earlier tones proof. Its gain is estimated on a
short interval by integrating the reciprocal angular speed for constant
coefficients. The two bounds on each piece of an equal partition converge
to the lower and upper sums in the text.
-/

noncomputable section
namespace Arche.Lessons.Astra.AnaEndsTwoEnds3.FarTones

open Arche.Lessons.Astra.AnaEndsTwoEnds2
open Set Real Filter MeasureTheory intervalIntegral Topology Shared OneEnd Sturm

section Turn

/-- The extra angle in the continuous lift of arctan(k tan z).
Its denominator stays positive even where tan has a pole. -/
def ratio (k z : ℝ) :=
  (k-1) * sin z * cos z / (cos z ^ 2 + k * sin z ^ 2)

def turn (k z : ℝ) := z + arctan (ratio k z)

def speed (P L z : ℝ) := cos z ^ 2 / P + L * sin z ^ 2

lemma trig_pos {k : ℝ} (hk : 0 < k) (z : ℝ) : 0 < cos z ^ 2 + k * sin z ^ 2 := by
  by_cases hs : sin z = 0
  · have H := cos_sq_add_sin_sq z
    rw [hs] at H ⊢
    rw [zero_pow (by decide), add_zero] at H
    rw [H]
    positivity
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hk (sq_pos_of_ne_zero hs))

lemma turn_alg {k s c : ℝ} (e : c^2 + s^2 = 1)
    (b : 0 < c^2+k*s^2) :
    1 + 1 / (1 + ((k-1)*s*c / (c^2+k*s^2)) ^ 2) *
      (((k-1)*c*c + (k-1)*s*(-s)) * (c^2+k*s^2) -
       (k-1)*s*c * (2*c*(-s)+k*(2*s*c))) / (c^2+k*s^2)^2 =
    k / (c^2 + k^2*s^2) := by
  have E : (c^2+k*s^2)^2 + ((k-1)*s*c)^2 = c^2+k^2*s^2 := by
    linear_combination (c^2+k^2*s^2)*e
  have ne : 0 < c^2+k^2*s^2 := by rw [← E]; positivity
  have H : 1 + ((k-1)*s*c / (c^2+k*s^2)) ^ 2 = (c^2+k^2*s^2) / (c^2+k*s^2)^2 := by
    rw [div_pow, ← E, add_div, div_self (by positivity)]
  rw [H]
  field_simp
  linear_combination (k*(c^2+s^2+1) - (c^2+k^2*s^2))*e

lemma turn_deriv {k : ℝ} (hk : 0 < k) (z : ℝ) :
    HasDerivAt (turn k) (k / (cos z^2 + k^2 * sin z^2)) z := by
  have ds := hasDerivAt_sin z
  have dc := hasDerivAt_cos z
  have num := (ds.const_mul (k-1)).fun_mul dc
  have den := (dc.fun_pow 2).fun_add ((ds.fun_pow 2).const_mul k)
  have der := (hasDerivAt_id' z).fun_add
    (num.fun_div den (trig_pos hk z).ne').arctan
  rw [← turn_alg (cos_sq_add_sin_sq z) (trig_pos hk z)]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at der
  convert der using 1
  · rfl
  · rw [mul_div_assoc]

variable {P L : ℝ}

lemma speed_pos (hp : 0 < P) (hl : 0 < L) (z : ℝ) : 0 < speed P L z := by
  unfold speed
  have h := trig_pos (mul_pos hp hl) z
  have : 0 < (cos z ^ 2 + P * L * sin z ^ 2) / P := div_pos h hp
  convert this using 1
  field_simp

lemma clock_deriv (hp : 0 < P) (hl : 0 < L) (z : ℝ) :
    HasDerivAt (fun x ↦ turn (√(L/P)*P) x / √(L/P)) (1 / speed P L z) z := by
  have hlp := div_pos hl hp
  have d := (turn_deriv (mul_pos (sqrt_pos.mpr hlp) hp) z).div_const (√(L/P))
  convert d using 1
  rw [mul_pow, sq_sqrt hlp.le]
  unfold speed
  have hs := sqrt_pos.mpr hlp
  field_simp

lemma clock_integ (hp : 0 < P) (hl : 0 < L) (u v : ℝ) :
    (∫ z in u..v, 1 / speed P L z) =
    (turn (√(L/P)*P) v - turn (√(L/P)*P) u) / √(L/P) := by
  have sc : Continuous (speed P L) := by unfold speed; fun_prop
  have c : Continuous (fun z ↦ 1 / speed P L z) :=
    continuous_const.div sc fun z ↦ (speed_pos hp hl z).ne'
  rw [sub_div]
  exact integral_eq_sub_of_hasDerivAt (fun z _ ↦ clock_deriv hp hl z) (c.intervalIntegrable _ _)

/-- Time for one half-turn, independently of its starting angle. -/
lemma half_turn (hp : 0 < P) (hl : 0 < L) (u : ℝ) :
    (∫ z in u..u+π, 1 / speed P L z) = π * √(P/L) := by
  have e (k) : ratio k (u+π) = ratio k u := by
    unfold ratio
    rw [sin_add_pi, cos_add_pi]; ring
  rw [clock_integ hp hl, turn, turn, e, sqrt_div hp.le, sqrt_div hl.le]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

lemma clock_bounds (hp : 0 < P) (hl : 0 < L) (u v : ℝ) :
    v - u - π ≤ (∫ z in u..v, 1 / speed P L z) * √(L/P) ∧
    (∫ z in u..v, 1 / speed P L z) * √(L/P) ≤ v - u + π := by
  rw [clock_integ hp hl, div_mul_cancel₀ _ (sqrt_pos.mpr (div_pos hl hp)).ne']
  let k := √(L/P)*P
  unfold turn
  constructor
  · linarith only [neg_pi_div_two_lt_arctan (ratio k v), arctan_lt_pi_div_two (ratio k u)]
  · linarith only [neg_pi_div_two_lt_arctan (ratio k u), arctan_lt_pi_div_two (ratio k v)]

end Turn


section Estimates

variable {a b A : ℝ} {p q w : ℝ → ℝ} {θ : ℝ → ℝ → ℝ}
    (h : Angle.Family a b A p q w θ) {u v : ℝ}
    (uv : u < v) (sub : Icc u v ⊆ Icc a b)

include h uv sub

lemma clock_change (l P L : ℝ) (hp : 0 < P) (hl : 0 < L) :
    ∃ t ∈ Icc u v, speed (p t) (l*w t - q t) (θ l t) / speed P L (θ l t) =
      (∫ z in θ l u..θ l v, 1 / speed P L z) / (v-u) := by
  let F z := turn (√(L/P)*P) z / √(L/P)
  have hc : Continuous F :=
    continuous_iff_continuousAt.mpr fun z ↦ (clock_deriv hp hl z).continuousAt
  have der (t) (ht : t ∈ Ioo u v) : HasDerivAt (fun x ↦ F (θ l x))
      (1 / speed P L (θ l t) * speed (p t) (l * w t - q t) (θ l t)) t := by
    exact (clock_deriv hp hl _).comp t ((h.ode l t (sub (Ioo_subset_Icc_self ht))).hasDerivAt
      (Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2) sub))
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope _ _ uv
    (hc.comp_continuousOn ((Angle.cont h l).mono sub)) der
  refine ⟨t,Ioo_subset_Icc_self ht,?_⟩
  rw [clock_integ hp hl, sub_div (turn _ _) (turn _ _)]
  simpa only [F, Function.comp_apply, one_div, inv_mul_eq_div] using eq

/-- Step 1, with the two positive comparison speeds. -/
theorem piece (l Pm PM Lm LM : ℝ) (hp : 0 < Pm) (hl : 0 < Lm)
    (bounds : ∀ t ∈ Icc u v, Pm ≤ p t ∧ p t ≤ PM ∧ Lm ≤ l*w t - q t ∧ l*w t - q t ≤ LM) :
    (v-u) * √(Lm/PM) - π ≤ θ l v - θ l u ∧
    θ l v - θ l u ≤ (v-u) * √(LM/Pm) + π := by
  have hb := bounds u (left_mem_Icc.mpr uv.le)
  have hP := lt_of_lt_of_le hp (hb.1.trans hb.2.1)
  have hL := lt_of_lt_of_le hl (hb.2.2.1.trans hb.2.2.2)
  have dt := sub_pos.mpr uv
  constructor
  · obtain ⟨t,ht,e⟩ := clock_change h uv sub l PM Lm hP hl
    obtain ⟨_,pu,lo,_⟩ := bounds t ht
    have le : speed PM Lm (θ l t) ≤ speed (p t) (l*w t - q t) (θ l t) :=
      add_le_add (div_le_div_of_nonneg_left (sq_nonneg _) (h.pp t (sub ht)) pu)
        (mul_le_mul_of_nonneg_right lo (sq_nonneg _))
    have time := (one_le_div (speed_pos hP hl (θ l t))).mpr le
    rw [e, one_le_div dt] at time
    have H := (mul_le_mul_of_nonneg_right time (sqrt_nonneg _)).trans
      (clock_bounds hP hl (θ l u) (θ l v)).2
    exact sub_le_iff_le_add.mpr H
  · obtain ⟨t,ht,e⟩ := clock_change h uv sub l Pm LM hp hL
    obtain ⟨pl,_,_,hi⟩ := bounds t ht
    have le : speed (p t) (l*w t - q t) (θ l t) ≤ speed Pm LM (θ l t) :=
      add_le_add (div_le_div_of_nonneg_left (sq_nonneg _) hp pl)
        (mul_le_mul_of_nonneg_right hi (sq_nonneg _))
    have time := (div_le_one (speed_pos hp hL (θ l t))).mpr le
    rw [e, div_le_one dt] at time
    have H := (clock_bounds hp hL (θ l u) (θ l v)).1.trans
      (mul_le_mul_of_nonneg_right time (sqrt_nonneg _))
    exact sub_le_iff_le_add.mp H

end Estimates


section Travel

/-- After division by √λ the bounded potential and one possible extra
half-turn both disappear. -/
lemma scaled (d W P Q R : ℝ) :
    Tendsto (fun l : ℝ ↦ (d * √((l*W + Q)/P) + R) / √l)
      atTop (𝓝 (d * √(W/P))) := by
  have t : Tendsto (fun l : ℝ ↦ d * √((W + Q/l)/P) + R / √l)
      atTop (𝓝 (d * √(W/P))) := by
    simpa only [add_zero,id_eq] using
      ((((tendsto_const_nhds (x := W)).add (tendsto_id.const_div_atTop Q)).div_const P).sqrt.const_mul d).add
        (tendsto_sqrt_atTop.const_div_atTop R)
  apply t.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with l hl
  have e : (W + Q/l)/P = ((l*W+Q)/P)/l := by
    rw [div_right_comm (l*W+Q) P l, add_div (l*W) Q l, mul_div_cancel_left₀ _ hl.ne']
  rw [e, sqrt_div' _ hl.le, add_div (d * _) R, mul_div_assoc d]

def slow (p w : ℝ → ℝ) (x : ℝ) := √(w x / p x)

variable {a b A : ℝ} {p q w : ℝ → ℝ} {θ : ℝ → ℝ → ℝ}
    (h : Angle.Family a b A p q w θ)

include h

lemma slow_cont : ContinuousOn (slow p w) (Icc a b) :=
  (h.cw.div h.cp fun x hx ↦ (h.pp x hx).ne').sqrt

lemma slow_pos : 0 < ∫ t in a..b, slow p w t := by
  obtain ⟨x,hx,hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h.ab.le) (slow_cont h)
  have e : 0 < slow p w x := sqrt_pos.mpr (div_pos (h.pw x hx) (h.pp x hx))
  have hi := integral_mono_on h.ab.le
    (intervalIntegrable_const (μ := volume) (c := slow p w x))
    ((slow_cont h).intervalIntegrable_of_Icc h.ab.le) (fun _ hz ↦ hmin hz)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hi
  exact lt_of_lt_of_le (mul_pos (sub_pos.mpr h.ab) e) hi

/-- Joint uniform continuity permits the minimum of w and maximum of p
to be attained at different points. -/
lemma mesh {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ u v : ℝ, Icc u v ⊆ Icc a b → v-u < δ →
      ∀ r ∈ Icc u v, ∀ s ∈ Icc u v, ∀ t ∈ Icc u v,
        |√(w r / p s) - slow p w t| < ε := by
  let D := Icc a b ×ˢ Icc a b
  have cw : ContinuousOn (fun z : ℝ × ℝ ↦ w z.1) D :=
    h.cw.comp continuous_fst.continuousOn (fun _ hz ↦ hz.1)
  have cp : ContinuousOn (fun z : ℝ × ℝ ↦ p z.2) D :=
    h.cp.comp continuous_snd.continuousOn (fun _ hz ↦ hz.2)
  have c : ContinuousOn (fun z : ℝ × ℝ ↦ √(w z.1 / p z.2)) D :=
    (cw.div cp fun _ hz ↦ (h.pp _ hz.2).ne').sqrt
  obtain ⟨δ,hd,f⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous c) ε he
  refine ⟨δ,hd,?_⟩
  intro u v sub hδ r hr s hs t ht
  have e (x : ℝ) (hx : x ∈ Icc u v) : dist x t < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith only [hx.1,hx.2,ht.1,ht.2,hδ]
  have E := f (r,s) ⟨sub hr,sub hs⟩ (t,t) ⟨sub ht,sub ht⟩ (by
    rw [Prod.dist_eq]; exact max_lt (e _ hr) (e _ hs))
  exact Real.dist_eq _ _ ▸ E

/-- On one fixed piece the limiting lower and upper estimates have
constants √(w⁻/p⁺) and √(w⁺/p⁻). Compare their integrals with the true
travel time, allowing ε per unit length in each limiting step. -/
lemma local_gain {u v Q ε : ℝ} (uv : u < v) (sub : Icc u v ⊆ Icc a b)
    (bound : ∀ t ∈ Icc a b, |q t| ≤ Q) (he : 0 < ε)
    (close : ∀ r ∈ Icc u v, ∀ s ∈ Icc u v, ∀ t ∈ Icc u v,
      |√(w r / p s) - slow p w t| < ε) :
    ∀ᶠ l : ℝ in atTop, |(θ l v - θ l u) / √l - ∫ t in u..v, slow p w t| ≤
      (v-u) * (2*ε) := by
  have ne := nonempty_Icc.mpr uv.le
  obtain ⟨i,hi,pi⟩ := isCompact_Icc.exists_isMinOn ne (h.cp.mono sub)
  obtain ⟨j,hj,pj⟩ := isCompact_Icc.exists_isMaxOn ne (h.cp.mono sub)
  obtain ⟨r,hr,wr⟩ := isCompact_Icc.exists_isMinOn ne (h.cw.mono sub)
  obtain ⟨s,hs,ws⟩ := isCompact_Icc.exists_isMaxOn ne (h.cw.mono sub)
  have integ := ((slow_cont h).mono sub).intervalIntegrable_of_Icc (μ := volume) uv.le
  have hlo := integral_mono_on uv.le integ
    (intervalIntegrable_const (c := √(w r/p j)+ε)) (fun t ht ↦ by
      linarith only [(abs_lt.mp (close r hr j hj t ht)).1])
  have hup := integral_mono_on uv.le
    (intervalIntegrable_const (c := √(w s/p i)-ε)) integ (fun t ht ↦ by
      linarith only [(abs_lt.mp (close s hs i hi t ht)).2])
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlo hup
  have pos := mul_pos (sub_pos.mpr uv) he
  have low := (scaled (v-u) (w r) (p j) (-Q) (-π)).eventually
    (lt_mem_nhds (sub_lt_self _ pos))
  have high := (scaled (v-u) (w s) (p i) Q π).eventually
    (gt_mem_nhds (lt_add_of_pos_right _ pos))
  filter_upwards [low, high, eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (Q / w r)]
    with l l1 l2 hl hl'
  have hlm : 0 < l*w r - Q := sub_pos.mpr ((div_lt_iff₀ (h.pw r (sub hr))).mp hl')
  have bounds (t : ℝ) (ht : t ∈ Icc u v) :
      p i ≤ p t ∧ p t ≤ p j ∧ l*w r-Q ≤ l*w t-q t ∧ l*w t-q t ≤ l*w s+Q := by
    obtain ⟨h1,h2⟩ := abs_le.mp (bound t (sub ht))
    exact ⟨pi ht, pj ht, sub_le_sub (mul_le_mul_of_nonneg_left (wr ht) hl.le) h2, by
      linarith only [mul_le_mul_of_nonneg_left (ws ht) hl.le, h1]⟩
  obtain ⟨H1,H2⟩ := piece h uv sub _ _ _ _ _ (h.pp i (sub hi)) hlm bounds
  have k1 := div_le_div_of_nonneg_right H1 (sqrt_nonneg l)
  have k2 := div_le_div_of_nonneg_right H2 (sqrt_nonneg l)
  simp only [← sub_eq_add_neg] at l1 l2
  rw [abs_le]
  constructor
  · linarith only [l1, k1, hlo]
  · linarith only [l2, k2, hup]


/-- Step 2. First choose the equal partition, then let λ grow with that
partition fixed. The resulting total error is at most 2ε times the length. -/
lemma sum_gain {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ l : ℝ in atTop, |(θ l b - θ l a) / √l - ∫ t in a..b, slow p w t| ≤
      (b-a) * (2*ε) := by
  obtain ⟨r,_,Q⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h.ab.le) h.cq.abs
  obtain ⟨δ,hd,close⟩ := mesh h he
  obtain ⟨m,hm⟩ := exists_nat_gt ((b-a)/δ)
  have ba := sub_pos.mpr h.ab
  have pm := (div_pos ba hd).trans hm
  let d := (b-a)/m
  have pd : 0 < d := div_pos ba pm
  have md : d < δ := (div_lt_iff₀ pm).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hd).mp hm)
  let x (i : ℕ) := a + i*d
  have x0 : x 0 = a := by simp [x]
  have xm : x m = b := by simp [x,d,mul_div_cancel₀ _ pm.ne']
  have mono : StrictMono x :=
    fun i j h ↦ add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) pd) _
  have lt (i) := mono (Nat.lt_succ_self i)
  have sub (i) (hi : i < m) : Icc (x i) (x (i+1)) ⊆ Icc a b :=
    Icc_subset_Icc ((x0.symm.le).trans (mono.monotone (Nat.zero_le i)))
      ((mono.monotone hi).trans xm.le)
  have sz (i) : x (i+1) - x i < δ := by
    rw [show x (i+1) - x i = d by simp only [x, Nat.cast_add, Nat.cast_one]; ring]
    exact md
  let g (l : ℝ) (i : ℕ) :=
    (θ l (x (i+1)) - θ l (x i)) / √l - ∫ t in x i..x (i+1), slow p w t
  have est : ∀ᶠ l in atTop, ∀ i ∈ (↑(Finset.range m) : Set ℕ),
      |g l i| ≤ (x (i+1) - x i) * (2*ε) := by
    refine (eventually_all_finite (Finset.finite_toSet _)).mpr fun i hi ↦ ?_
    have s := sub i (Finset.mem_range.mp hi)
    exact local_gain h (lt i) s (Q := |q r|) (fun _ hx ↦ Q hx) he (close _ _ s (sz i))
  have hi (i) (h' : i < m) : IntervalIntegrable (slow p w) volume (x i) (x (i+1)) :=
    ((slow_cont h).mono (sub i h')).intervalIntegrable_of_Icc (lt i).le
  filter_upwards [est] with l hl
  have S := (Finset.abs_sum_le_sum_abs (g l) (Finset.range m)).trans
    (Finset.sum_le_sum fun i hi ↦ hl i hi)
  unfold g at S
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_range_sub (fun i ↦ θ l (x i)),
    sum_integral_adjacent_intervals hi, ← Finset.sum_mul, Finset.sum_range_sub x, x0, xm] at S
  exact S

lemma phase_limit :
    Tendsto (fun l : ℝ ↦ θ l b / √l) atTop (𝓝 (∫ t in a..b, slow p w t)) := by
  have t : Tendsto (fun l : ℝ ↦ (θ l b - θ l a) / √l) atTop
      (𝓝 (∫ t in a..b, slow p w t)) := by
    refine Metric.tendsto_nhds.mpr fun ε he ↦ ?_
    have pos := sub_pos.mpr h.ab
    filter_upwards [sum_gain h (div_pos he (mul_pos (by norm_num : (4:ℝ) > 0) pos))] with l hl
    rw [Real.dist_eq]
    refine lt_of_le_of_lt hl ?_
    field_simp
    linarith
  have q0 := t.add (tendsto_sqrt_atTop.const_div_atTop A)
  rw [add_zero] at q0
  exact q0.congr' (.of_forall fun l ↦ by rw [h.start, sub_div, sub_add_cancel])

/-- Step 3. Indices start at zero, so the number of the tone is n+1. -/
lemma tone_limit {Λ : ℕ → ℝ} (lim : Tendsto Λ atTop atTop) {B : ℝ}
    (hit : ∀ n : ℕ, θ (Λ n) b = B + n * π) :
    Tendsto (fun n : ℕ ↦ √(Λ n) / (n+1 : ℝ)) atTop
      (𝓝 (π / ∫ t in a..b, slow p w t)) := by
  have ha := (phase_limit h).comp lim
  have hc := (tendsto_sqrt_atTop.comp lim).const_div_atTop (π-B)
  have hz : Tendsto (fun n : ℕ ↦ (n+1 : ℝ)*π / √(Λ n)) atTop
      (𝓝 (∫ t in a..b, slow p w t)) := by
    have H := ha.add hc
    rw [add_zero] at H
    exact H.congr' (.of_forall fun n ↦ by simp only [Function.comp_apply, hit]; ring)
  refine ((tendsto_const_nhds (x := π)).div hz (slow_pos h).ne').congr'
    (.of_forall fun n ↦ ?_)
  simp only [Pi.div_apply]
  rw [div_div_eq_mul_div, mul_comm π, mul_div_mul_right _ _ pi_pos.ne']

end Travel


section EndConditions

variable {P : Coeff} {q w : ℝ → ℝ}

/-- The actual list of eigenvalues with the two separated end conditions,
using the flux as second coordinate as in the earlier certificate. -/
def OrderedTones (P : Coeff) (q w : ℝ → ℝ) (l r : BC) (Λ : ℕ → ℝ) : Prop :=
  StrictMono Λ ∧ ∀ z : ℂ, (∃ u v, Eigen P q w l r z u v) ↔ ∃ n, z = (Λ n : ℂ)

set_option maxHeartbeats 450000 in
/-- Obtain the phase and its endpoint values from the same boundary
problem. The phase is not an extra hypothesis on the spectrum. -/
lemma phase_of_tones (cq : ContinuousOn q P.I) (cw : ContinuousOn w P.I)
    (pw : ∀ t ∈ P.I, 0 < w t) (l r : BC) {Λ : ℕ → ℝ} (ord : OrderedTones P q w l r Λ) :
    ∃ (θ : ℝ → ℝ → ℝ) (A B : ℝ), Angle.Family P.a P.b A P.p q w θ ∧
      B ∈ Ioc 0 π ∧ Tendsto Λ atTop atTop ∧ ∀ n : ℕ, θ (Λ n) P.b = B + n*π := by
  have coeff (d : BC) (x : ℝ) (hx : x ∈ P.I) :
      d.α ≠ 0 ∨ d.β / P.p x ≠ 0 := d.nz.imp_right fun h ↦ div_ne_zero h (P.pos x hx).ne'
  obtain ⟨A,hA,_,_,hl,_⟩ := Angle.endpoint (coeff l _ P.left)
  obtain ⟨_,_,B,hB,_,hr⟩ := Angle.endpoint (coeff r _ P.right)
  have cont (t : ℝ) : ContinuousOn (fun x ↦ q x - t*w x) P.I :=
    cq.sub (continuousOn_const.mul cw)
  choose u v hu hv sol der using fun t ↦ realSol (cont t) P.left (sin A) (cos A)
  have nz (t) : ¬ EqOn (cx (u t)) 0 P.I := by
    intro he
    have e1 : sin A = 0 := by simpa only [cx,hu,Pi.zero_apply,Complex.ofReal_eq_zero] using he P.left
    have e2 : cos A = 0 := by
      simpa only [cx,hv,Pi.zero_apply,Complex.ofReal_eq_zero] using Identity.fluxEq (sol t) (Sol.zero P _) he P.left
    have H := sin_sq_add_cos_sq A
    norm_num [e1,e2] at H
  have both (t x) (hx : x ∈ P.I) : u t x ≠ 0 ∨ v t x ≠ 0 := by
    simpa [cx] using Identity.nonvanish (cc (cont t)) (sol t) (nz t) hx
  obtain ⟨θ,h,polar⟩ := Angle.liftFamily P.lt P.cont cq cw P.pos pw hA
    (fun t ↦ ⟨hu t, hv t⟩) both der
  obtain ⟨M,mono,lim,all,hit,_⟩ := Angle.tones h hB
  have bc (d : BC) (x t : ℝ) : d.holds P x (cx (u t)) (cx (v t)) ↔
      d.α * u t x + d.β / P.p x * v t x = 0 := by
    rw [← Complex.ofReal_eq_zero]
    simp [BC.holds, cx, Coeff.r, div_eq_mul_inv, mul_assoc]
  have left (t) := (bc l P.a t).mpr (by rw [hu t,hv t]; exact hl)
  have right (t) : r.holds P P.b (cx (u t)) (cx (v t)) ↔ t ∈ range M := by
    obtain ⟨R,Rp,e1,e2⟩ := polar t P.b P.right
    rw [bc, e1, e2, mul_left_comm r.α R, mul_left_comm (r.β / P.p P.b) R,
      ← mul_add, mul_eq_zero, or_iff_right Rp.ne', hr, all]
  have eq : Λ = M := by
    apply (ord.1.range_inj_of_wellFoundedLT mono).mp
    ext t
    rw [← right]
    have eig : t ∈ range Λ ↔ ∃ y z, Eigen P q w l r (t : ℂ) y z := by
      rw [ord.2, Set.mem_range]
      exact exists_congr fun _ ↦ by rw [Complex.ofReal_inj, eq_comm]
    rw [eig]
    constructor
    · rintro ⟨y,z,hy⟩
      have sy : Sol P (cx (fun x ↦ q x - t*w x)) 0 y z := by
        simpa only [Sol,cx,Pi.zero_apply,Complex.ofReal_sub,Complex.ofReal_mul,sub_zero,sub_mul]
          using hy.1.1
      obtain ⟨c,hc,ey,ez⟩ := Identity.prop (cc (cont t)) (sol t) sy (nz t) hy.2
        (Identity.same (left t) hy.1.2.1 P.left)
      have e := hy.1.2.2
      simp only [BC.holds, ey P.right, ez P.right, Pi.smul_apply, smul_eq_mul] at e
      rw [mul_left_comm (r.α : ℂ) c, mul_left_comm (P.r P.b) c,
        mul_left_comm (r.β : ℂ) c, ← mul_add] at e
      exact (mul_eq_zero.mp e).resolve_left hc
    · intro he
      refine ⟨cx (u t), cx (v t), ⟨?_,left t,he⟩,nz t⟩
      simpa only [Sol,cx,Pi.zero_apply,Complex.ofReal_sub,Complex.ofReal_mul,sub_zero,sub_mul]
        using sol t
  rw [eq]
  exact ⟨θ,A,B,h,hB,lim,hit⟩

/-- For every pair of separated end conditions, the strictly increasing
list exists and every such enumeration has the stated asymptotic. -/
theorem certificate (cq : ContinuousOn q P.I) (cw : ContinuousOn w P.I)
    (pw : ∀ t ∈ P.I, 0 < w t) (l r : BC) :
    (∃ Λ, OrderedTones P q w l r Λ) ∧
    0 < (∫ x in P.a..P.b, √(w x / P.p x)) ∧
    ∀ Λ, OrderedTones P q w l r Λ →
      Tendsto (fun n : ℕ ↦ √(Λ n) / (n+1 : ℝ)) atTop
        (𝓝 (π / (∫ x in P.a..P.b, √(w x / P.p x)))) := by
  obtain ⟨M,_,_,mono,_,all,_⟩ := Tones.certificate cq cw pw l r
  have ord : OrderedTones P q w l r M := ⟨mono,all⟩
  obtain ⟨_,_,_,h,_,_,_⟩ := phase_of_tones cq cw pw l r ord
  refine ⟨⟨M,ord⟩,slow_pos h,?_⟩
  intro Λ spectral
  obtain ⟨_,_,_,family,_,lim',hit'⟩ := phase_of_tones cq cw pw l r spectral
  exact tone_limit family lim' hit'

end EndConditions
end Arche.Lessons.Astra.AnaEndsTwoEnds3.FarTones
