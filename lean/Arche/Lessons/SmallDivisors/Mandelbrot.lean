import Mathlib
import Arche.Lessons.SmallDivisors.BoettcherMain

open Set Metric Filter Topology Function Bornology ComplexConjugate
open Arche.Lessons.SmallDivisors.Escape Arche.Lessons.SmallDivisors.Infinity
open Arche.Lessons.SmallDivisors.Boettcher
noncomputable section
namespace Arche.Lessons.SmallDivisors.Mandelbrot

/-- The Mandelbrot set: the sequence `0, f_c(0), f_c(f_c(0)), …` is bounded. -/
def M : Set ℂ := {c | ∃ B : ℝ, ∀ n, ‖(fun z => z ^ 2 + c)^[n] 0‖ ≤ B}

/-- The function `g(c) = G_c(c) = 2 G_c(0)`. -/
def g (c : ℂ) : ℝ := G c c

/-- The map of the parameters, `Φ(c) = φ_c(c)`. -/
def Φ (c : ℂ) : ℂ := coordinate c c

section
attribute [local irreducible] G coordinate Escape.φ f

lemma continuousg : Continuous g := by
  have a : Continuous fun c : ℂ => (c, c) := continuous_id.prodMk continuous_id
  exact continuousG.comp a

lemma nonnegg (c : ℂ) : 0 ≤ g c := nonneg c c
end

lemma mem_M (c : ℂ) : c ∈ M ↔ g c = 0 := by
  have a : c ∈ M ↔ G c 0 = 0 := (zero_iff c 0).symm
  rw [a, g, valueAt]
  constructor <;> intro h <;> linarith

lemma compl_M : Mᶜ = {c | 0 < g c} := by
  ext c
  rw [mem_compl_iff, mem_M]
  exact ⟨fun h => lt_of_le_of_ne (nonnegg c) (Ne.symm h), fun h => (show 0 < g c from h).ne'⟩

lemma inU {c : ℂ} (h : 0 < g c) : c ∈ V c (G c 0) := by
  have a := valueAt c
  have b : 0 < G c c := h
  show G c 0 < G c c
  linarith

/-! Step 1. -/

lemma first (c : ℂ) (n : ℕ) : (f c)^[n + 1] 0 = (f c)^[n] c := by
  rw [iterate_succ_apply]; congr 1; unfold f; ring

/-- Step 1. If one member is larger than `2`, the sequence is not bounded. -/
lemma unbounded {c : ℂ} {n : ℕ} (h : 2 < ‖(f c)^[n] 0‖) (B : ℝ) : ∃ k, B < ‖(f c)^[k] 0‖ := by
  rcases le_or_gt ‖c‖ 2 with hc | hc
  · obtain ⟨ε, hε, e⟩ : ∃ ε > 0, ‖(f c)^[n] 0‖ = 2 + ε := ⟨_, sub_pos.mpr h, by ring⟩
    have grow (k : ℕ) : 2 + 4 ^ k * ε ≤ ‖(f c)^[n + k] 0‖ := by
      induction k with
      | zero => simp [e]
      | succ k ih =>
        have p : 0 < (4 : ℝ) ^ k * ε := by positivity
        have a := below c ((f c)^[n + k] 0)
        rw [← add_assoc, iterate_succ_apply', pow_succ]
        nlinarith
    have t : Tendsto (fun k : ℕ => (4 : ℝ) ^ k * ε) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const hε
    obtain ⟨k, hk⟩ := (t.eventually_gt_atTop B).exists
    exact ⟨n + k, by linarith [grow k]⟩
  · obtain ⟨ε, hε, e⟩ : ∃ ε > 0, ‖c‖ = 2 + ε := ⟨_, sub_pos.mpr hc, by ring⟩
    have grow (k : ℕ) : ‖c‖ * (1 + ε) ^ k ≤ ‖(f c)^[k + 1] 0‖ := by
      induction k with
      | zero => rw [first]; simp
      | succ k ih =>
        have a := below c ((f c)^[k + 1] 0)
        have one : 1 ≤ (1 + ε) ^ k := one_le_pow₀ (by linarith)
        have big : ‖c‖ ≤ ‖(f c)^[k + 1] 0‖ :=
          (le_mul_of_one_le_right (norm_nonneg c) one).trans ih
        rw [iterate_succ_apply' (f c) (k + 1)]
        have b : ‖(f c)^[k + 1] 0‖ * (1 + ε) ≤ ‖f c ((f c)^[k + 1] 0)‖ := by nlinarith
        refine le_trans ?_ b
        rw [pow_succ, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right ih (by linarith)
    have t : Tendsto (fun k : ℕ => ‖c‖ * (1 + ε) ^ k) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by linarith)).const_mul_atTop (by linarith)
    obtain ⟨k, hk⟩ := (t.eventually_gt_atTop B).exists
    exact ⟨k + 1, hk.trans_le (grow k)⟩

/-- Part (a). -/
lemma partA : M = {c | ∀ n, ‖(fun z => z ^ 2 + c)^[n] 0‖ ≤ 2} := by
  ext c
  constructor
  · rintro ⟨B, hB⟩ n
    by_contra! h
    obtain ⟨k, hk⟩ := unbounded (c := c) h B
    exact hk.not_ge (hB k)
  · exact fun h => ⟨2, h⟩

lemma normM {c : ℂ} (h : c ∈ M) : ‖c‖ ≤ 2 := by
  rw [partA] at h
  simpa using h 1

lemma compactM : IsCompact M := by
  apply isCompact_of_isClosed_isBounded
  · rw [partA, ofPred_forall]
    refine isClosed_iInter fun n => ?_
    have a : Continuous fun c : ℂ => (c, (0 : ℂ)) := continuous_id.prodMk continuous_const
    exact isClosed_le ((continuousIterate n).comp a).norm continuous_const
  · exact isBounded_iff_forall_norm_le.mpr ⟨2, fun c h => normM h⟩

lemma positive {c : ℂ} (h : 2 < ‖c‖) : 0 < g c := by
  have : c ∈ Mᶜ := fun k => h.not_ge (normM k)
  rwa [compl_M] at this

/-! Step 2. -/

lemma logΦ {c : ℂ} (h : 0 < g c) : Φ c ≠ 0 ∧ Real.log ‖Φ c‖ = g c :=
  ⟨out_ne ((isStage c).bij.mapsTo (inU h)), (isStage c).log c (inU h)⟩

section
attribute [local irreducible] G coordinate Escape.φ f

lemma continuousΦ : ContinuousOn Φ {c | 0 < g c} := by
  have a : Continuous fun c : ℂ => (c, c) := continuous_id.prodMk continuous_id
  exact BoettcherMain.continuousCoordinate.comp a.continuousOn fun c hc => inU hc

end

/-- Step 2. The map of the parameters is holomorphic: near `c₀` it is a constant times a
holomorphic root of the product near infinity. -/
lemma holΦ : DifferentiableOn ℂ Φ {c | 0 < g c} := by
  intro c₀ h₀
  have h₀ : 0 < g c₀ := h₀
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 2 * Real.log (2 + 2 * ‖c₀‖) < 2 ^ n * g c₀ := by
    have : Tendsto (fun N : ℕ => (2 : ℝ) ^ N * g c₀) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const h₀
    exact (this.eventually_gt_atTop _).exists
  have start : (c₀, (f c₀)^[n] c₀) ∈ Far := farOf (by rw [doubles]; exact hn)
  have cw : Continuous fun c : ℂ => (c, (f c)^[n] c) := by
    have a : Continuous fun c : ℂ => (c, c) := continuous_id.prodMk continuous_id
    exact continuous_id.prodMk ((continuousIterate n).comp a)
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff_ball.mp
    ((cw.continuousAt.eventually (openFar.mem_nhds start)).and
      (continuousg.continuousAt.eventually (lt_mem_nhds h₀)))
  let B := ball c₀ ε
  have B0 : c₀ ∈ B := mem_ball_self hε
  let F := fun c => Escape.φ c ((f c)^[n] c)
  have dF : DifferentiableOn ℂ F B := holφ isOpen_ball differentiableOn_id
    (holIterate differentiableOn_id differentiableOn_id n) fun c hc => (H c hc).1
  have nF : ∀ c ∈ B, F c ≠ 0 := fun c hc => (logφ (H c hc).1).1
  have pw (c) (hc : c ∈ B) : Φ c ^ 2 ^ n = F c := by
    rw [Φ, ← (BoettcherMain.powers (inU (H c hc).2) n).2, isProduct (H c hc).1]
  obtain ⟨L, _, dL, -, hL⟩ := (Conformal.Star.star isOpen_ball B0
    ((convex_ball _ _).starConvex B0) dF).2 nF
  obtain ⟨d, hd⟩ : ∃ d, d = 2 ^ n := ⟨_, rfl⟩
  have d0 : d ≠ 0 := by rw [hd]; positivity
  simp only [← hd] at pw
  let r := fun c => Complex.exp (L c / d)
  have dr : DifferentiableOn ℂ r B := (dL.div_const _).cexp
  have rn (c) : r c ≠ 0 := Complex.exp_ne_zero _
  have rp (c) (hc : c ∈ B) : r c ^ d = F c := by
    rw [(hL c hc).1, ← Complex.exp_natCast_mul]
    congr 1
    have : (d : ℂ) ≠ 0 := by exact_mod_cast d0
    field_simp
  have cq : ContinuousOn (fun c => Φ c / r c) B :=
    (continuousΦ.mono fun c hc => (H c hc).2).div dr.continuousOn fun c _ => rn c
  have mt : MapsTo (fun c => Φ c / r c) B {x : ℂ | x ^ d = 1} := by
    intro c hc
    show (Φ c / r c) ^ d = 1
    rw [div_pow, pw c hc, rp c hc, div_self (nF c hc)]
  have con (c) (hc : c ∈ B) : Φ c / r c = Φ c₀ / r c₀ :=
    (convex_ball c₀ ε).isPreconnected.constant_of_mapsTo (BoettcherMain.rootsDiscrete d0) cq mt
      hc B0
  have : DifferentiableAt ℂ (fun c => Φ c₀ / r c₀ * r c) c₀ :=
    (dr.differentiableAt (isOpen_ball.mem_nhds B0)).const_mul _
  refine (this.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [isOpen_ball.mem_nhds B0] with c hc
  rw [← con c hc, div_mul_cancel₀ _ (rn c)]

/-! Step 3. -/

lemma secondFar {c : ℂ} (h : 4 ≤ ‖c‖) : (c, f c c) ∈ Far ∧ 2 * ‖c‖ < ‖f c c‖ := by
  have a := below c c
  have b : 2 + 2 * ‖c‖ < ‖f c c‖ := by nlinarith
  exact ⟨b, by linarith⟩

/-- Step 3. The square of `Φ(c)/c` tends to `1`. -/
lemma squareLimit : Tendsto (fun c => (Φ c / c) ^ 2) (cobounded ℂ) (𝓝 1) := by
  have inv : Tendsto (fun c : ℂ => c⁻¹) (cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded
  have s : Tendsto (fun c => S c (f c c)) (cobounded ℂ) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using inv.norm)
    filter_upwards [far 4] with c hc
    obtain ⟨a, b⟩ := secondFar hc.le
    refine (boundS a).trans ?_
    have c0 : 0 < ‖c‖ := by linarith
    rw [← one_div, ← mul_div_assoc, div_le_div_iff₀ (by nlinarith) c0]
    nlinarith
  have a : Tendsto (fun c => (1 + c⁻¹) * Complex.exp (S c (f c c))) (cobounded ℂ) (𝓝 1) := by
    have x := inv.const_add 1
    have y := (Complex.continuous_exp.tendsto 0).comp s
    simpa using x.mul y
  refine a.congr' ?_
  filter_upwards [far 4] with c hc
  obtain ⟨A, -⟩ := secondFar hc.le
  have c0 : c ≠ 0 := norm_pos_iff.mp (by linarith)
  have pos := positive (c := c) (by linarith)
  have e : Φ c ^ 2 = f c c * Complex.exp (S c (f c c)) := by
    rw [Φ, ← (isStage c).sq c (inU pos), isProduct A, Escape.φ]
  rw [div_pow, e]
  unfold f; field_simp

/-- For real `c` the coordinate commutes with the conjugation. -/
lemma realCoordinate (a : ℝ) {z : ℂ} (hz : z ∈ V (a : ℂ) (G a 0)) :
    conj (coordinate a (conj z)) = coordinate a z := by
  have it (n : ℕ) (z : ℂ) : (f a)^[n] (conj z) = conj ((f a)^[n] z) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ih]; simp [f]
  have Gc (z : ℂ) : G a (conj z) = G a z := by
    refine tendsto_nhds_unique (tendsG a (conj z)) ((tendsG a z).congr fun n => ?_)
    unfold u; rw [it, Complex.norm_conj]
  have mem (z : ℂ) (hz : z ∈ V (a : ℂ) (G a 0)) : conj z ∈ V (a : ℂ) (G a 0) := by
    show G a 0 < G a (conj z)
    rw [Gc]; exact hz
  refine uniqueCoordinate (isStage a) (ψ := fun z => conj (coordinate a (conj z))) ⟨?_, ?_, ?_⟩ hz
  · intro z hz
    have := (isStage a).hol.differentiableAt ((openV _ _).mem_nhds (mem z hz))
    have := this.conj_conj
    rw [Complex.conj_conj] at this
    exact this.differentiableWithinAt
  · intro z hz
    have e : conj (f a z) = f a (conj z) := by simp [f]
    simp only [e]
    rw [(isStage a).sq _ (mem z hz), map_pow]
  · have t : Tendsto (fun z : ℂ => conj z) (cobounded ℂ) (cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      simpa using tendsto_norm_cobounded_atTop (E := ℂ)
    have := (Complex.continuous_conj.tendsto 1).comp ((isStage a).asym.comp t)
    rw [map_one] at this
    refine this.congr fun z => ?_
    simp

/-- For real `c > 4` the number `Φ(c)` is positive. -/
lemma positiveΦ {a : ℝ} (ha : 4 < a) : 0 < (Φ a).re := by
  have a0 : 0 < a := by linarith
  have pos : 0 < g a := positive (by
    rw [Complex.norm_real, Real.norm_of_nonneg a0.le]; linarith)
  let q := fun x : ℝ => x ^ 2 + a
  have it (n : ℕ) (x : ℝ) : (f a)^[n] x = ((q^[n] x : ℝ) : ℂ) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ih]; simp [f, q]
  have mono (x : ℝ) (hx : a ≤ x) (n : ℕ) : 0 < q^[n] a ∧ q^[n] a ≤ q^[n] x := by
    induction n with
    | zero => exact ⟨a0, hx⟩
    | succ n ih =>
      rw [iterate_succ_apply', iterate_succ_apply']
      exact ⟨by simp only [q]; positivity, by
        simp only [q]; linarith [pow_le_pow_left₀ ih.1.le ih.2 2]⟩
  -- the half-line from `c` on lies in `U_c`
  have mem (x : ℝ) (hx : a ≤ x) : (x : ℂ) ∈ V (a : ℂ) (G a 0) := by
    have le : G a a ≤ G a x := by
      refine le_of_tendsto_of_tendsto' (tendsG a a) (tendsG a x) fun n => ?_
      obtain ⟨p, m⟩ := mono x hx n
      unfold u
      rw [it, it, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg p.le,
        Real.norm_of_nonneg (p.le.trans m)]
      exact mul_le_mul_of_nonneg_left (Real.posLog_le_posLog (by linarith) m) (by positivity)
    exact lt_of_lt_of_le (show G a 0 < G a a from inU pos) le
  let h := fun x : ℝ => (coordinate a x).re
  have real (x : ℝ) (hx : a ≤ x) : ((h x : ℝ) : ℂ) = coordinate a x := by
    have := realCoordinate a (mem x hx)
    rw [Complex.conj_ofReal] at this
    exact Complex.conj_eq_iff_re.mp this
  have ch : ContinuousOn h (Ici a) := by
    have : ContinuousOn (fun x : ℝ => coordinate a x) (Ici a) :=
      (isStage a).hol.continuousOn.comp Complex.continuous_ofReal.continuousOn mem
    exact Complex.continuous_re.comp_continuousOn this
  have nz (x : ℝ) (hx : a ≤ x) : h x ≠ 0 := by
    intro e
    have := real x hx
    rw [e] at this
    exact out_ne ((isStage a).bij.mapsTo (mem x hx)) (by rw [← this]; simp)
  obtain ⟨y, hy, py⟩ : ∃ y, a ≤ y ∧ 0 < h y := by
    have t : Tendsto (fun x : ℝ => (x : ℂ)) atTop (cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      simpa using tendsto_abs_atTop_atTop (G := ℝ)
    have s := (Complex.continuous_re.tendsto 1).comp ((isStage a).asym.comp t)
    obtain ⟨y, e, hy⟩ := ((s.eventually (lt_mem_nhds (by simp : (0 : ℝ) < (1 : ℂ).re))).and
      (eventually_ge_atTop a)).exists
    have y0 : 0 < y := by linarith
    refine ⟨y, hy, ?_⟩
    simp only [comp_apply, Complex.div_ofReal_re] at e
    exact (div_pos_iff_of_pos_right y0).mp e
  show 0 < h a
  by_contra! le
  obtain ⟨x, hx, e⟩ := (isPreconnected_Icc (a := a) (b := y)).intermediate_value
    (left_mem_Icc.mpr hy) (right_mem_Icc.mpr hy) (ch.mono Icc_subset_Ici_self)
    (show (0 : ℝ) ∈ Icc (h a) (h y) from ⟨le, py.le⟩)
  exact nz x hx.1 e

/-- Step 3. `Φ(c)/c → 1`. -/
lemma asymΦ : Tendsto (fun c => Φ c / c) (cobounded ℂ) (𝓝 1) := by
  have close : ∀ᶠ c in cobounded ℂ, ‖(Φ c / c) ^ 2 - 1‖ < 1 := by
    filter_upwards [squareLimit.eventually (ball_mem_nhds (1 : ℂ) one_pos)] with c hc
    simpa [dist_eq_norm] using hc
  obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.mp close
  let T := max R 4
  have T4 : 4 ≤ T := le_max_right _ _
  have T0 : 0 < T := by linarith
  have cO : IsPreconnected {c : ℂ | T < ‖c‖} := by
    have := (connectedOut (Real.log T)).isPreconnected
    rwa [Out, Real.exp_log T0] at this
  have cont : ContinuousOn (fun c => (Φ c / c).re) {c : ℂ | T < ‖c‖} := by
    refine Complex.continuous_re.comp_continuousOn ((continuousΦ.mono fun c hc => ?_).div
      continuousOn_id fun c hc => ?_)
    · exact positive (by have : T < ‖c‖ := hc; linarith)
    · exact norm_pos_iff.mp (T0.trans hc)
  -- the real part has no zero
  have nz (c : ℂ) (hc : T < ‖c‖) : (Φ c / c).re ≠ 0 := by
    intro e
    have l := hR (x := c) ((le_max_left R 4).trans hc.le)
    have k := (Complex.abs_re_le_norm _).trans_lt l
    rw [pow_two, Complex.sub_re, Complex.mul_re, e, Complex.one_re] at k
    have := (abs_lt.mp k).1
    nlinarith [mul_self_nonneg (Φ c / c).im]
  -- it is positive at a real point, so everywhere
  have pos (c : ℂ) (hc : T < ‖c‖) : 0 < (Φ c / c).re := by
    by_contra! le
    have T1 : (((T + 1 : ℝ) : ℂ)) ∈ {c : ℂ | T < ‖c‖} := by
      show T < ‖((T + 1 : ℝ) : ℂ)‖
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
    have p : 0 < (Φ ((T + 1 : ℝ) : ℂ) / ((T + 1 : ℝ) : ℂ)).re := by
      rw [Complex.div_ofReal_re]
      exact div_pos (positiveΦ (by linarith)) (by linarith)
    obtain ⟨x, hx, e⟩ := cO.intermediate_value hc T1 cont
      (show (0 : ℝ) ∈ Icc _ _ from ⟨le, p.le⟩)
    exact nz x hx e
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_iff_norm_sub_tendsto_zero.mp squareLimit)
  filter_upwards [far T] with c hc
  have one : 1 ≤ ‖Φ c / c + 1‖ := by
    have := Complex.re_le_norm (Φ c / c + 1)
    rw [Complex.add_re, Complex.one_re] at this
    linarith [pos c hc]
  have e : (Φ c / c) ^ 2 - 1 = (Φ c / c - 1) * (Φ c / c + 1) := by ring
  rw [e, norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) one

/-- Step 3. Part (b), and the complement is connected. -/
lemma partB : BijOn Φ {c | 0 < g c} (Out 0) ∧
    DifferentiableOn ℂ (invFunOn Φ {c | 0 < g c}) (Out 0) ∧ IsConnected {c | 0 < g c} := by
  have g0 : g 0 = 0 := (mem_M 0).mp (by
    rw [partA]
    intro n
    have : (fun z : ℂ => z ^ 2 + 0)^[n] 0 = 0 := iterate_fixed (by simp) n
    rw [this]; simp)
  exact outside continuousg g0.le holΦ (fun c hc => (logΦ hc).1) (fun c hc => (logΦ hc).2) asymΦ
    ((far 2).mono fun c hc => positive hc)

/-! Step 4. -/

/-- The set `L_r`. -/
def L (r : ℝ) : Set ℂ := {c | g c ≤ r}

lemma compactL (r : ℝ) : IsCompact (L r) := by
  apply isCompact_of_isClosed_isBounded (isClosed_le continuousg continuous_const)
  have t : Tendsto (fun c => Real.log ‖Φ c‖) (cobounded ℂ) atTop :=
    Real.tendsto_log_atTop.comp (tendsto_norm_cobounded_atTop.comp (escapes asymΦ))
  have e : ∀ᶠ c in cobounded ℂ, c ∈ (L r)ᶜ := by
    filter_upwards [t.eventually_gt_atTop r, far 2] with c hc h2
    rw [(logΦ (positive h2)).2] at hc
    exact not_le.mpr hc
  exact isBounded_def.mpr e

/-- Step 4. The level set is the image of a circle. -/
lemma level {r : ℝ} (hr : 0 < r) : IsPreconnected {c | g c = r} := by
  obtain ⟨b, d, -⟩ := partB
  have sub : sphere (0 : ℂ) (Real.exp r) ⊆ Out 0 := by
    intro w hw
    show Real.exp 0 < ‖w‖
    rw [mem_sphere_zero_iff_norm.mp hw]; exact Real.exp_lt_exp.mpr hr
  have im : invFunOn Φ {c | 0 < g c} '' sphere (0 : ℂ) (Real.exp r) = {c | g c = r} := by
    ext c
    constructor
    · rintro ⟨w, hw, rfl⟩
      have a := b.surjOn (sub hw)
      have p : 0 < g (invFunOn Φ {c | 0 < g c} w) := invFunOn_mem a
      have e : Φ (invFunOn Φ {c | 0 < g c} w) = w := invFunOn_eq a
      show g _ = r
      rw [← (logΦ p).2, e, mem_sphere_zero_iff_norm.mp hw, Real.log_exp]
    · intro hc
      have hc : g c = r := hc
      have p : 0 < g c := by rw [hc]; exact hr
      refine ⟨Φ c, ?_, b.injOn.leftInvOn_invFunOn p⟩
      rw [mem_sphere_zero_iff_norm, ← Real.exp_log (norm_pos_iff.mpr (logΦ p).1), (logΦ p).2, hc]
  rw [← im]
  exact (isPreconnected_sphere (by simp) _ _).image _ (d.continuousOn.mono sub)

/-- Step 4. A part of `L_r` that does not meet the level set would be open and closed. -/
lemma oneSide {r : ℝ} {A B : Set ℂ} (hA : IsClosed A) (hB : IsClosed B) (cover : L r ⊆ A ∪ B)
    (dis : L r ∩ (A ∩ B) = ∅) (h : {c | g c = r} ⊆ A) : L r ⊆ A := by
  have none (c) (hc : c ∈ L r) (a : c ∈ A) (b : c ∈ B) : False := by
    have : c ∈ L r ∩ (A ∩ B) := ⟨hc, a, b⟩
    rw [dis] at this; exact this
  have cl : IsClosed (L r ∩ B) := (compactL r).isClosed.inter hB
  have op : IsOpen (L r ∩ B) := by
    rw [isOpen_iff_mem_nhds]
    rintro c ⟨hc, b⟩
    have lt : g c < r := lt_of_le_of_ne hc fun e => none c hc (h e) b
    filter_upwards [continuousg.continuousAt.eventually (gt_mem_nhds lt),
      hA.isOpen_compl.mem_nhds (fun a => none c hc a b)] with x hx a
    have hx' : x ∈ L r := le_of_lt hx
    exact ⟨hx', (cover hx').resolve_left a⟩
  have empty : L r ∩ B = ∅ := by
    refine (isClopen_iff.mp ⟨cl, op⟩).resolve_right fun e => ?_
    exact noncompact_univ ℂ (by rw [← e]; exact (compactL r).inter_right hB)
  intro c hc
  refine (cover hc).resolve_right fun b => ?_
  have : c ∈ L r ∩ B := ⟨hc, b⟩
  rw [empty] at this; exact this

lemma connectedL {r : ℝ} (hr : 0 < r) : IsPreconnected (L r) := by
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro A B hA hB cover dis
  have sub : {c | g c = r} ⊆ L r := fun c hc => le_of_eq hc
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp (level hr) A B hA hB (sub.trans cover)
    (subset_empty_iff.mp (dis ▸ inter_subset_inter_left _ sub)) with h | h
  · exact Or.inl (oneSide hA hB cover dis h)
  · exact Or.inr (oneSide hB hA (by rwa [union_comm]) (by rwa [inter_comm B A]) h)

/-! Step 5. -/

/-- Step 5. The set `M` is connected. -/
lemma connectedM : IsConnected M := by
  refine ⟨⟨0, 0, fun n => ?_⟩, ?_⟩
  · have : (fun z : ℂ => z ^ 2 + 0)^[n] 0 = 0 := iterate_fixed (by simp) n
    rw [this]; simp
  let r := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have r0 (n) : 0 < r n := by positivity
  have lim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have inter : ⋂ n, L (r n) = M := by
    ext c
    rw [mem_iInter, mem_M]
    exact ⟨fun h => le_antisymm (ge_of_tendsto' lim h) (nonnegg c),
      fun h n => by show g c ≤ r n; rw [h]; exact (r0 n).le⟩
  have ML (n) : M ⊆ L (r n) := by rw [← inter]; exact iInter_subset _ n
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro A B hA hB cover dis
  have dj : Disjoint (M ∩ A) (M ∩ B) := by
    rw [Set.disjoint_left]
    rintro c ⟨m, a⟩ ⟨-, b⟩
    have : c ∈ M ∩ (A ∩ B) := ⟨m, a, b⟩
    rw [dis] at this; exact this
  obtain ⟨O, O', oO, oO', hO, hO', dO⟩ := SeparatedNhds.of_isCompact_isCompact
    (compactM.inter_right hA) (compactM.inter_right hB) dj
  have sub : M ⊆ O ∪ O' := fun c m => (cover m).imp (fun a => hO ⟨m, a⟩) fun b => hO' ⟨m, b⟩
  -- the compact sets `L_r \ (O ∪ O')` decrease and have no common point
  obtain ⟨n, hn⟩ : ∃ n, L (r n) ⊆ O ∪ O' := by
    have anti : Antitone fun n => L (r n) := fun m n h c hc =>
      le_trans (show g c ≤ r n from hc) (one_div_le_one_div_of_le (by positivity)
        (by have : (m : ℝ) ≤ n := by exact_mod_cast h
            linarith))
    refine exists_subset_nhds_of_isCompact' anti.directed_ge (fun n => compactL _)
      (fun n => (compactL _).isClosed) ?_
    rw [inter]
    exact (oO.union oO').mem_nhdsSet.mpr sub
  rcases (connectedL (r0 n)).subset_or_subset oO oO' dO hn with h | h
  · refine Or.inl fun c m => (cover m).resolve_right fun b => ?_
    exact Set.disjoint_left.mp dO (h (ML n m)) (hO' ⟨m, b⟩)
  · refine Or.inr fun c m => (cover m).resolve_left fun a => ?_
    exact Set.disjoint_left.mp dO (hO ⟨m, a⟩) (h (ML n m))

/-- ana.conformal.mandelbrot-connected.proof. Parts (a), (b) and (c). Here `coordinate c` is
Böttcher's coordinate, determined by the theorem `BoettcherMain.boettcher`. -/
theorem mandelbrot :
    (M = {c | ∀ n, ‖(fun z => z ^ 2 + c)^[n] 0‖ ≤ 2} ∧ IsCompact M) ∧
    (DifferentiableOn ℂ (fun c => coordinate c c) Mᶜ ∧
      BijOn (fun c => coordinate c c) Mᶜ {w | 1 < ‖w‖} ∧
      Tendsto (fun c => coordinate c c / c) (cobounded ℂ) (𝓝 1)) ∧
    IsConnected M ∧ IsConnected Mᶜ := by
  obtain ⟨b, -, k⟩ := partB
  have e : Out 0 = {w | 1 < ‖w‖} := by simp [Out]
  rw [compl_M, ← e]
  exact ⟨⟨partA, compactM⟩, ⟨holΦ, b, asymΦ⟩, connectedM, k⟩

end Arche.Lessons.SmallDivisors.Mandelbrot
