import Mathlib
import Arche.Lessons.FourierSeries.Fejer
open Metric Filter Set Topology
namespace Arche.Lessons.FourierSeries.Heat

open MeasureTheory ComplexConjugate Real
open Bessel Fejer
noncomputable section

def freq (n : ℤ) := 2 * π * Complex.I * n
def rate (n : ℤ) := 4 * π^2 * (n:ℝ)^2
def wave (c : ℤ → ℂ) (k : ℕ) (n : ℤ) (x t : ℝ) :=
  c n * freq n ^ k * (Real.exp (-rate n*t) : ℂ) * e n x
def D (c : ℤ → ℂ) (k : ℕ) (x t : ℝ) := ∑' n, wave c k n x t

lemma dx (c : ℤ → ℂ) (k : ℕ) (n : ℤ) (x t : ℝ) :
    HasDerivAt (fun y => wave c k n y t) (wave c (k+1) n x t) x := by
  unfold wave e freq
  convert (AddCircle.hasDerivAt_fourier 1 n x).const_mul
    (c n * (2 * π * Complex.I * n)^k * (Real.exp (-rate n*t) : ℂ)) using 1
  push_cast
  ring

lemma dt (c : ℤ → ℂ) (k : ℕ) (n : ℤ) (x t : ℝ) :
    HasDerivAt (wave c k n x) (wave c (k+2) n x t) t := by
  have h := (((hasDerivAt_id' t).const_mul (-rate n)).exp).ofReal_comp
  unfold wave
  convert (h.const_mul (c n * freq n ^ k)).mul_const (e n x) using 1
  rw [pow_add, show freq n ^ 2 = ((-rate n : ℝ) : ℂ) by
    unfold freq rate
    push_cast
    simp only [mul_pow, Complex.I_sq]
    ring]
  push_cast
  ring

def major (M : ℝ) (k : ℕ) (t : ℝ) (n : ℤ) :=
  M * (2*π)^k * (|(n:ℝ)|^k * Real.exp (-(4*π^2*t)* |(n:ℝ)|))

lemma sm (M : ℝ) (k : ℕ) {t : ℝ} (ht : 0 < t) : Summable (major M k t) := by
  have h := (Real.summable_pow_mul_exp_neg_nat_mul k
    (show 0 < 4*π^2*t by positivity)).mul_left (M * (2*π)^k)
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [major] using h

lemma estimate {c : ℤ → ℂ} {M : ℝ} (hc : ∀ n, ‖c n‖ ≤ M)
    (k : ℕ) (n : ℤ) (x : ℝ) {t s : ℝ} (ht : 0 < t) (hs : t ≤ s) :
    ‖wave c k n x s‖ ≤ major M k t n := by
  have hn : |(n:ℝ)| ≤ (n:ℝ)^2 := by
    have hh : n.natAbs ≤ n.natAbs^2 := by nlinarith
    simpa [sq_abs] using (show (n.natAbs:ℝ) ≤ (n.natAbs:ℝ)^2 by exact_mod_cast hh)
  have he : -rate n*s ≤ -(4*π^2*t)* |(n:ℝ)| := by
    unfold rate
    have h := mul_le_mul hn hs ht.le (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg π)]
  simp only [wave, norm_mul, norm_pow, waveNorm, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), freq, Complex.norm_I,
    Complex.norm_ofNat, abs_of_pos pi_pos, Complex.norm_intCast]
  unfold major
  calc
    _ ≤ M * (2*π*|(n:ℝ)|)^k * Real.exp (-(4*π^2*t)* |(n:ℝ)|) := by
      have := hc n
      have hm := (norm_nonneg _).trans this
      gcongr
    _ = _ := by ring

lemma series {c : ℤ → ℂ} {M : ℝ} (hc : ∀ n, ‖c n‖ ≤ M)
    (k : ℕ) (x : ℝ) {t : ℝ} (ht : 0 < t) : Summable (fun n => wave c k n x t) :=
  .of_norm_bounded (sm M k ht) fun n => estimate hc k n x ht le_rfl

lemma regular {c : ℤ → ℂ} {M : ℝ} (hc : ∀ n, ‖c n‖ ≤ M)
    (k : ℕ) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun p : ℝ × ℝ => D c k p.1 p.2) (x,t) ∧
    HasDerivAt (fun y => D c k y t) (D c (k+1) x t) x ∧
    HasDerivAt (D c k x) (D c (k+2) x t) t := by
  have ht' := half_pos ht
  have hlt : t ∈ Ioi (t/2) := half_lt_self ht
  refine ⟨?_, ?_, ?_⟩
  · have hu := tendstoUniformlyOn_tsum (sm M k ht')
      (f := fun n (p : ℝ × ℝ) => wave c k n p.1 p.2)
      (s := {p | t/2 < p.2}) (fun n p hp => estimate hc k n p.1 ht' (le_of_lt hp))
    apply ContinuousOn.continuousAt (hu.continuousOn ?_)
      ((isOpen_lt continuous_const continuous_snd).mem_nhds hlt)
    apply Eventually.frequently
    apply Eventually.of_forall
    intro s
    apply Continuous.continuousOn
    unfold wave e
    fun_prop
  · exact hasDerivAt_tsum_of_isPreconnected (sm M (k+1) ht) isOpen_univ isPreconnected_univ
      (g := fun n y => wave c k n y t) (g' := fun n y => wave c (k+1) n y t)
      (fun n y _ => dx c k n y t) (fun n y _ => estimate hc _ n y ht le_rfl)
      (mem_univ x) (series hc k x ht) (mem_univ x)
  · exact hasDerivAt_tsum_of_isPreconnected (sm M (k+2) ht') isOpen_Ioi isPreconnected_Ioi
      (g := fun n => wave c k n x) (g' := fun n => wave c (k+2) n x)
      (fun n s _ => dt c k n x s) (fun n s hs => estimate hc _ n x ht' (le_of_lt hs))
      hlt (series hc k x ht) hlt

def Sol (v : ℝ → ℝ → ℝ) :=
  ContinuousOn (fun p : ℝ × ℝ => v p.1 p.2) (univ ×ˢ Ici 0) ∧
  (∀ t, 0 ≤ t → Function.Periodic (fun x => v x t) 1) ∧
  ∀ t, 0 < t → ∃ g : ℝ → ℝ, ∀ x, HasDerivAt (fun y => v y t) (g x) x ∧
    ∃ b, HasDerivAt g b x ∧ HasDerivAt (v x) b t

lemma curvature {f g : ℝ → ℝ} {a b : ℝ} (hm : ∀ x, f x ≤ f a)
    (df : ∀ x, HasDerivAt f (g x) x) (dg : HasDerivAt g b a) : b ≤ 0 := by
  have zero := (show IsLocalMax f a from Eventually.of_forall hm).hasDerivAt_eq_zero (df a)
  by_contra! h
  have ev := dg.tendsto_slope_zero_right.eventually (lt_mem_nhds h)
  obtain ⟨δ, hd, he⟩ := Metric.mem_nhdsWithin_iff.mp ev
  obtain ⟨c, hc, eq⟩ := exists_hasDerivAt_eq_slope f g
    (show a < a+δ by linarith) (continuous_iff_continuousAt.mpr
      fun x => (df x).continuousAt).continuousOn (fun x _ => df x)
  have hh := @he (c-a) ⟨by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr hc.1)]; linarith [hc.2], sub_pos.mpr hc.1⟩
  change 0 < (c-a)⁻¹ • (g (a+(c-a)) - g a) at hh
  simp only [add_sub_cancel, zero, sub_zero, smul_eq_mul] at hh
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (sub_nonneg.mpr hc.1.le))
    (eq.le.trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm _)) (by linarith))))) hh

set_option maxHeartbeats 600000 in
lemma maximum {v : ℝ → ℝ → ℝ} (hv : Sol v) {M : ℝ} (init : ∀ x, v x 0 ≤ M)
    (x T : ℝ) (ht : 0 ≤ T) : v x T ≤ M := by
  apply le_of_tendsto_of_tendsto (f := fun _ : ℝ => v x T) (g := fun ε => M + ε*T)
    (b := 𝓝[>] 0) tendsto_const_nhds (by
      simpa using (show Continuous (fun ε : ℝ => M+ε*T) by fun_prop).continuousWithinAt
        (x := 0) (s := Ioi 0) |>.tendsto)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  let W (p : ℝ × ℝ) := v p.1 p.2 - ε*p.2
  have hw : ContinuousOn W (Icc 0 1 ×ˢ Icc 0 T) :=
    (hv.1.mono (show Icc 0 1 ×ˢ Icc 0 T ⊆ (univ : Set ℝ) ×ˢ Ici 0 from fun _ h => ⟨trivial, h.2.1⟩)).sub (by fun_prop)
  obtain ⟨⟨a,s⟩, ha, best⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(0,0), ⟨le_rfl, zero_le_one⟩, le_rfl, ht⟩ hw
  have hs : s ∈ Icc 0 T := ha.2
  have top (y t : ℝ) (hy : t ∈ Icc 0 T) : v y t - ε*t ≤ v a s - ε*s := by
    obtain ⟨z, hz, eq⟩ := (hv.2.1 t hy.1).exists_mem_Ico one_pos y 0
    rw [zero_add] at hz
    change v y t = v z t at eq
    rw [eq]
    exact best (show (z,t) ∈ Icc 0 1 ×ˢ Icc 0 T from ⟨⟨hz.1,hz.2.le⟩,hy⟩)
  rcases hs.1.eq_or_lt with h | h
  · subst s
    linarith [top x T ⟨ht, le_rfl⟩, init a]
  obtain ⟨g, hg⟩ := hv.2.2 s h
  obtain ⟨b, hb, time⟩ := (hg a).2
  have space := curvature (f := fun y => v y s) (fun y => by linarith [top y s hs])
    (fun y => (hg y).1) hb
  have left := (time.sub ((hasDerivAt_id' s).const_mul ε)).tendsto_slope_zero_left
  have pos : 0 ≤ b - ε*1 := by
    apply ge_of_tendsto left
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (show -s < 0 by linarith))] with r hr hr'
    change r < 0 at hr
    change -s < r at hr'
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hr.le)
      (sub_nonpos.mpr (top a (s+r) ⟨by linarith, by linarith [hs.2]⟩))
  linarith

lemma project {g : ℝ → ℂ} {b : ℂ} {x : ℝ} (h : HasDerivAt g b x) :
    HasDerivAt (fun y => (g y).re) b.re x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h

def eval (c : ℤ → ℂ) (x t : ℝ) := (D c 0 x t).re

lemma solves {c : ℤ → ℂ} {M : ℝ} (hc : ∀ n, ‖c n‖ ≤ M)
    {v : ℝ → ℝ → ℝ} (h : ∀ x t, 0 < t → v x t = eval c x t)
    (per : Function.Periodic (fun x => v x 0) 1)
    (cont : ContinuousOn (fun p : ℝ × ℝ => v p.1 p.2) (univ ×ˢ Ici 0)) : Sol v := by
  refine ⟨cont, ?_, ?_⟩
  · intro t ht
    rcases ht.eq_or_lt with rfl | ht
    · exact per
    intro x
    simp only [h _ _ ht, eval, D, wave]
    simp
  intro t ht
  refine ⟨fun y => (D c 1 y t).re, fun x => ⟨?_, (D c 2 x t).re,
    project (regular hc 1 x ht).2.1, ?_⟩⟩
  · simp only [h _ _ ht]
    exact project (regular hc 0 x ht).2.1
  · apply (project (regular hc 0 x ht).2.2).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with s hs using h x s hs

lemma minus {v u : ℝ → ℝ → ℝ} (hv : Sol v) (hu : Sol u) :
    Sol (fun x t => v x t - u x t) := by
  refine ⟨hv.1.sub hu.1, fun t ht => (hv.2.1 t ht).sub (hu.2.1 t ht), ?_⟩
  intro t ht
  obtain ⟨g,hg⟩ := hv.2.2 t ht
  obtain ⟨j,hj⟩ := hu.2.2 t ht
  refine ⟨fun x => g x - j x, fun x => ?_⟩
  obtain ⟨b,hb,bt⟩ := (hg x).2
  obtain ⟨d,hd,dt'⟩ := (hj x).2
  exact ⟨(hg x).1.sub (hj x).1, b-d, hb.sub hd, bt.sub dt'⟩

lemma negative {v : ℝ → ℝ → ℝ} (hv : Sol v) : Sol (fun x t => -v x t) := by
  refine ⟨hv.1.neg, fun t ht => fun x => congrArg Neg.neg (hv.2.1 t ht x), ?_⟩
  intro t ht
  obtain ⟨g,hg⟩ := hv.2.2 t ht
  refine ⟨fun x => -g x, fun x => ?_⟩
  obtain ⟨b,hb,bt⟩ := (hg x).2
  exact ⟨(hg x).1.neg, -b, hb.neg, bt.neg⟩

lemma contract {v : ℝ → ℝ → ℝ} (hv : Sol v) {M : ℝ} (init : ∀ x, |v x 0| ≤ M)
    (x t : ℝ) (ht : 0 ≤ t) : |v x t| ≤ M := by
  exact abs_le.mpr ⟨neg_le.mp (maximum (negative hv)
    (fun y => (neg_le_abs _).trans (init y)) x t ht),
    maximum hv (fun y => (le_abs_self _).trans (init y)) x t ht⟩

lemma coeff (f : F) (i : ℤ) : ‖a f i‖ ≤ ‖f‖ := by
  apply (norm_integral_le_integral_norm _).trans
  have cmp (t : T) : ‖AddCircle.fourier (-i) t • f t‖ ≤ ‖f‖ := by
    simpa [norm_smul, AddCircle.fourier_apply] using f.norm_coe_le_norm t
  exact (integral_mono (integ (by fun_prop)) (integrable_const _) cmp).trans (by simp)

def cN (f : F) (N : ℕ) (n : ℤ) := Fejer.w N n * a f n

lemma weight (N : ℕ) (n : ℤ) : ‖Fejer.w N n‖ ≤ 1 := by
  by_cases hn : N = 0
  · simp [hn, Fejer.w]
  rw [Fejer.w, norm_div, Complex.norm_natCast, Complex.norm_natCast,
    div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast Nat.sub_le N n.natAbs

lemma bound (f : F) (N : ℕ) (n : ℤ) : ‖cN f N n‖ ≤ ‖f‖ := by
  rw [cN, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (weight N n)).trans (coeff f n)

lemma finite (f : F) (N : ℕ) (x t : ℝ) :
    D (cN f N) 0 x t = ∑ n ∈ band N, wave (cN f N) 0 n x t := by
  apply tsum_eq_sum
  intro n hn
  simp only [band, Finset.mem_Icc] at hn
  have h : N ≤ n.natAbs := by omega
  simp [wave, cN, Fejer.w, Nat.sub_eq_zero_of_le h]

lemma start (f : F) (N : ℕ) (x : ℝ) :
    eval (cN f N) x 0 = (sigma f N x).re := by
  simp [eval, finite, sigma, poly, wave, cN, ContinuousMap.sum_apply]

lemma polynomial (f : F) (N : ℕ) : Sol (eval (cN f N)) := by
  apply solves (bound f N) (fun _ _ _ => rfl)
  · intro x
    simp [start]
  · apply Continuous.continuousOn
    simp only [eval, finite]
    apply Complex.continuous_re.comp
    apply continuous_finsetSum
    intro n _
    unfold wave e
    fun_prop

def U (f : F) (x t : ℝ) := if t = 0 then (f x).re else eval (a f) x t

lemma weights (n : ℤ) : Tendsto (fun N => Fejer.w N n) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (n.natAbs:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have g : Tendsto (fun N : ℕ => 1 - (n.natAbs:ℝ)/N) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub h
  rw [← Complex.ofReal_one]
  apply (tendsto_ofReal_iff.mpr g).congr'
  filter_upwards [eventually_gt_atTop n.natAbs] with N hn
  have hp : 0 < N := by omega
  unfold Fejer.w
  rw [Nat.cast_sub hn.le]
  push_cast
  rw [sub_div, div_self (by exact_mod_cast hp.ne' : (N : ℂ) ≠ 0)]

lemma approx (f : F) (x t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun N => eval (cN f N) x t) atTop (𝓝 (U f x t)) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp only [start, U, ite_true]
    exact (Complex.continuous_re.tendsto _).comp
      ((continuous_eval_const (x : T)).tendsto _ |>.comp (fejer f))
  rw [U, ite_eq_right ht.ne']
  apply (Complex.continuous_re.tendsto _).comp
    (f := fun N => D (cN f N) 0 x t)
  exact tendsto_tsum_of_dominated_convergence
    (f := fun N n => wave (cN f N) 0 n x t) (g := fun n => wave (a f) 0 n x t)
    (sm ‖f‖ 0 ht) (fun n => by
      simpa only [wave, cN, one_mul] using ((((weights n).mul_const (a f n)).mul_const
        (freq n ^ 0)).mul_const (Real.exp (-rate n*t) : ℂ)).mul_const (e n x))
    (Eventually.of_forall fun N n => estimate (bound f N) 0 n x ht le_rfl)

lemma supBound (f : F) (x t : ℝ) (ht : 0 ≤ t) : |U f x t| ≤ ‖f‖ := by
  apply le_of_tendsto_of_tendsto (approx f x t ht).abs (fejer f).norm
  exact Eventually.of_forall fun N => contract (polynomial f N) (fun y => by
    rw [start]
    exact (Complex.abs_re_le_norm _).trans ((sigma f N).norm_coe_le_norm _)) x t ht

lemma closed (f : F) :
    ContinuousOn (fun p : ℝ × ℝ => U f p.1 p.2) (univ ×ˢ Ici 0) := by
  have uniform : TendstoUniformlyOn (fun N (p : ℝ × ℝ) => eval (cN f N) p.1 p.2)
      (fun p => U f p.1 p.2) atTop (univ ×ˢ Ici 0) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε he
    filter_upwards [(fejer f).eventually (ball_mem_nhds _ he)] with N hn p hp
    have ht : 0 ≤ p.2 := hp.2
    rw [dist_comm] at hn
    apply lt_of_le_of_lt _ hn
    rw [Real.dist_eq]
    apply le_of_tendsto_of_tendsto ((approx f p.1 p.2 ht).sub_const _).abs
      ((fejer f).dist (tendsto_const_nhds (x := sigma f N)))
    apply Eventually.of_forall
    intro m
    apply contract (minus (polynomial f m) (polynomial f N)) _ p.1 p.2 ht
    intro y
    dsimp only
    rw [start, start, ← Complex.sub_re, dist_eq_norm]
    exact (Complex.abs_re_le_norm _).trans ((sigma f m - sigma f N).norm_coe_le_norm _)
  exact uniform.continuousOn (Eventually.of_forall fun N => (polynomial f N).1).frequently

lemma realSum (f : F) (hf : ∀ y, conj (f y) = f y) (x t : ℝ) :
    conj (D (a f) 0 x t) = D (a f) 0 x t := by
  have sym (n : ℤ) : conj (a f n) = a f (-n) := by
    simp only [a, AddCircle.fourierCoeff, smul_eq_mul, ← integral_conj, map_mul, hf,
      AddCircle.fourier_neg, starRingEnd_self_apply]
  unfold D
  rw [Complex.conj_tsum]
  refine Eq.trans ?_ ((Equiv.neg ℤ).tsum_eq (fun n => wave (a f) 0 n x t))
  apply tsum_congr
  intro n
  simp [wave, sym, rate, e, ← Complex.exp_conj, map_ofNat]

/-- ana.fourier.heat.proof. D k lists every mixed partial, with time counted twice. -/
theorem heat (f : F) (hf : ∀ y, conj (f y) = f y) :
    (∀ k x t, 0 < t →
      ContinuousAt (fun p : ℝ × ℝ => D (a f) k p.1 p.2) (x,t) ∧
      HasDerivAt (fun y => D (a f) k y t) (D (a f) (k+1) x t) x ∧
      HasDerivAt (D (a f) k x) (D (a f) (k+2) x t) t) ∧
    (∀ x t, 0 < t → (U f x t : ℂ) = D (a f) 0 x t) ∧
    (∀ x : ℝ, (U f x 0 : ℂ) = f x) ∧ Sol (U f) ∧
    (∀ x t, 0 ≤ t → |U f x t| ≤ ‖f‖) ∧
    ∀ v, Sol v → (∀ x : ℝ, (v x 0 : ℂ) = f x) → ∀ x t, 0 ≤ t → v x t = U f x t := by
  have sol : Sol (U f) := solves (coeff f) (by intro x t ht; simp [U, ht.ne'])
    (by intro x; simp [U]) (closed f)
  have real (z : ℂ) (hz : conj z = z) : (z.re : ℂ) = z := by
    have h := Complex.add_conj z
    rw [hz] at h
    push_cast at h
    linear_combination -h / 2
  have init (x : ℝ) : (U f x 0 : ℂ) = f x := by simpa [U] using real _ (hf x)
  refine ⟨fun k x _ ht => regular (coeff f) k x ht, ?_, init, sol, supBound f, ?_⟩
  · intro x t ht
    simpa [U, ht.ne', eval] using real _ (realSum f hf x t)
  intro v hv h0 x t ht
  have eq (y : ℝ) := Complex.ofReal_injective ((h0 y).trans (init y).symm)
  exact le_antisymm (sub_nonpos.mp (maximum (minus hv sol) (M := 0)
    (fun y => by simp [eq]) x t ht)) (sub_nonpos.mp (maximum (minus sol hv) (M := 0)
    (fun y => by simp [eq]) x t ht))

end
end Arche.Lessons.FourierSeries.Heat
