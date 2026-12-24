import Mathlib
import Arche.Lessons.ComplexAnalysis.Removable
import Arche.Lessons.Conformal.Star
import Arche.Lessons.SmallDivisors.Escape
import Arche.Lessons.SmallDivisors.Infinity

/-! Steps 3, 4 and 5 of ana.conformal.boettcher.proof: the coordinate is pulled back until the
critical point is met. -/

open Set Metric Filter Topology Function Bornology
open Arche.Lessons.SmallDivisors.Escape Arche.Lessons.SmallDivisors.Infinity
noncomputable section
namespace Arche.Lessons.SmallDivisors.Boettcher

variable {c : ℂ} {t : ℝ} {φ : ℂ → ℂ}

/-- The set `V_r` with `t = log r`. -/
def V (c : ℂ) (t : ℝ) : Set ℂ := {z | t < G c z}

lemma openV (c : ℂ) (t : ℝ) : IsOpen (V c t) := isOpen_lt continuous_const (continuousG' c)

/-- A coordinate on `V_r`: a holomorphic bijection to `|w| > r` with the properties of step 4 and
the functional equation. -/
structure Stage (c : ℂ) (t : ℝ) (φ : ℂ → ℂ) : Prop where
  hol : DifferentiableOn ℂ φ (V c t)
  bij : BijOn φ (V c t) (Out t)
  log : ∀ z ∈ V c t, Real.log ‖φ z‖ = G c z
  asym : Tendsto (fun z => φ z / z) (cobounded ℂ) (𝓝 1)
  sq : ∀ z ∈ V c t, φ (f c z) = φ z ^ 2

/-- `V_r` contains all points with a large absolute value. -/
lemma bigV (c : ℂ) (t : ℝ) : ∀ᶠ z in cobounded ℂ, z ∈ V c t := by
  filter_upwards [far (Real.exp (t + Real.log (2 + 2 * ‖c‖)))] with z hz
  have z0 : 0 < ‖z‖ := (Real.exp_pos _).trans hz
  have a := (abs_le.mp (near (c := c) le_rfl z)).1
  have b : Real.log ‖z‖ ≤ Real.posLog ‖z‖ := le_max_right _ _
  have d := (Real.lt_log_iff_exp_lt z0).mpr hz
  show t < G c z
  linarith

lemma stage_inverse (S : Stage c t φ) : DifferentiableOn ℂ (invFunOn φ (V c t)) (Out t) := by
  have := (Arche.Lessons.Conformal.Injective.injective (openV c t) S.hol S.bij.injOn).2.2
  rwa [S.bij.image_eq] at this

lemma stage_connected (S : Stage c t φ) : IsConnected (V c t) := by
  have im : invFunOn φ (V c t) '' Out t = V c t := by
    rw [← S.bij.image_eq]; exact S.bij.injOn.invFunOn_image Subset.rfl
  have := (connectedOut t).image _ (stage_inverse S).continuousOn
  rwa [im] at this

/-- Step 3. If `G_c(z) > log R + M`, then `|z| > R`. -/
lemma farOf {z : ℂ} (h : 2 * Real.log (2 + 2 * ‖c‖) < G c z) : (c, z) ∈ Far := by
  have p : (0 : ℝ) < 2 + 2 * ‖c‖ := by positivity
  have pos : 0 < Real.log (2 + 2 * ‖c‖) := Real.log_pos (by linarith [norm_nonneg c])
  have a := (abs_le.mp (near (c := c) le_rfl z)).2
  have b : Real.log (2 + 2 * ‖c‖) < Real.posLog ‖z‖ := by linarith
  rw [Real.posLog_apply] at b
  have d := (lt_max_iff.mp b).resolve_left (by linarith)
  have z0 : 0 < ‖z‖ := by
    by_contra n
    have : ‖z‖ = 0 := le_antisymm (not_lt.mp n) (norm_nonneg z)
    rw [this, Real.log_zero] at d; linarith
  exact (Real.log_lt_log_iff p z0).mp d

/-- Step 3. The product near infinity is a coordinate on `V_r` for large `r`. -/
lemma start (c : ℂ) (h : 2 * Real.log (2 + 2 * ‖c‖) < t) : Stage c t (Escape.φ c) := by
  have pos : 0 < Real.log (2 + 2 * ‖c‖) := Real.log_pos (by linarith [norm_nonneg c])
  have sub (z) (hz : z ∈ V c t) : (c, z) ∈ Far := farOf (h.trans hz)
  have hol : DifferentiableOn ℂ (Escape.φ c) (V c t) :=
    holφ (openV c t) (differentiableOn_const c) differentiableOn_id sub
  have g0 : G c 0 ≤ t := by
    by_contra! l
    have := normPos (sub 0 l)
    rw [norm_zero] at this; linarith
  obtain ⟨b, -, -⟩ := outside (continuousG' c) g0 hol (fun z hz => (logφ (sub z hz)).1)
    (fun z hz => (logφ (sub z hz)).2) (asymφ c) (bigV c t)
  exact ⟨hol, b, fun z hz => (logφ (sub z hz)).2, asymφ c, fun z hz => square (sub z hz)⟩

lemma escapesf (c : ℂ) : Tendsto (f c) (cobounded ℂ) (cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop_mono' _ ?_ tendsto_norm_cobounded_atTop
  filter_upwards [farFar c] with z hz using (grows hz).le

set_option maxHeartbeats 800000 in
/-- Step 4. One step back: `φ₁(z) = z s(z² + c)`, where `s(ζ)² = φ(ζ)/(ζ - c)`. The new map agrees
with the old one on the smaller region, as step 5 shows. -/
lemma back (t0 : 0 ≤ t) (hc : G c c ≤ t) (S : Stage c t φ) :
    ∃ φ₁, Stage c (t / 2) φ₁ ∧ EqOn φ₁ φ (V c t) := by
  let k := invFunOn φ (V c t)
  let B := ball (0 : ℂ) (Real.exp (-t))
  have B0 : (0 : ℂ) ∈ B := mem_ball_self (Real.exp_pos _)
  have kV (w) (hw : w ∈ Out t) : k w ∈ V c t := invFunOn_mem (S.bij.surjOn hw)
  have hk (w) (hw : w ∈ Out t) : φ (k w) = w := invFunOn_eq (S.bij.surjOn hw)
  have kh (z) (hz : z ∈ V c t) : k (φ z) = z := S.bij.injOn.leftInvOn_invFunOn hz
  have ne (z) (hz : z ∈ V c t) : z - c ≠ 0 := by
    intro e; rw [sub_eq_zero.mp e] at hz; exact hc.not_gt hz
  have out (w) (hw : w ∈ B \ {0}) : w⁻¹ ∈ Out t := (inv_out hw.2).mpr hw.1
  let q := fun w => φ (k w⁻¹) / (k w⁻¹ - c)
  have dk : DifferentiableOn ℂ (fun w => k w⁻¹) (B \ {0}) :=
    (stage_inverse S).comp (fun w hw => (differentiableAt_inv hw.2).differentiableWithinAt) out
  have dq : DifferentiableOn ℂ q (B \ {0}) :=
    (S.hol.comp dk fun w hw => kV _ (out w hw)).div (dk.sub_const c)
      fun w hw => ne _ (kV _ (out w hw))
  have near0 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ∈ B \ {0} :=
    inter_mem (nhdsWithin_le_nhds (isOpen_ball.mem_nhds B0)) self_mem_nhdsWithin
  have inv : Tendsto (fun u : ℂ => u⁻¹) (𝓝[≠] 0) (cobounded ℂ) := tendsto_inv₀_nhdsNE_zero
  -- `ζ → ∞` for `w → 0`
  have kinf : Tendsto (fun w => k w⁻¹) (𝓝[≠] 0) (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    have a : Tendsto (fun w : ℂ => Real.log ‖w⁻¹‖ - Real.log (2 + 2 * ‖c‖)) (𝓝[≠] 0) atTop :=
      tendsto_atTop_add_const_right _ _
        (Real.tendsto_log_atTop.comp (tendsto_norm_cobounded_atTop.comp inv))
    refine tendsto_atTop_mono' _ ?_ a
    filter_upwards [near0] with w hw
    have o := out w hw
    have l := S.log _ (kV _ o)
    rw [hk _ o] at l
    rw [l]
    have n := (abs_le.mp (near (c := c) le_rfl (k w⁻¹))).2
    have m := Real.posLog_le_abs ‖k w⁻¹‖
    rw [abs_of_nonneg (norm_nonneg _)] at m
    linarith
  have ratio : Tendsto (fun ζ => φ ζ / (ζ - c)) (cobounded ℂ) (𝓝 1) := by
    have a : Tendsto (fun ζ : ℂ => 1 - c * ζ⁻¹) (cobounded ℂ) (𝓝 1) := by
      simpa using (tendsto_inv₀_cobounded (α := ℂ)).const_mul c |>.const_sub 1
    have b := S.asym.div a one_ne_zero
    rw [div_one] at b
    refine b.congr' ?_
    filter_upwards [far 0] with ζ hζ
    have : ζ ≠ 0 := norm_pos_iff.mp hζ
    simp only [Pi.div_apply]
    rw [div_div]; congr 1; field_simp
  have qlim : Tendsto q (𝓝[≠] 0) (𝓝 1) := ratio.comp kinf
  -- the removable point
  obtain ⟨Q, dQ, eQ⟩ := ComplexAnalysis.Removable.extend isOpen_ball B0 dq
    ⟨2, (qlim.norm.eventually (gt_mem_nhds (by norm_num : ‖(1 : ℂ)‖ < 2))).mono fun _ h => h.le⟩
  have Q0 : Q 0 = 1 := by
    have a : Tendsto Q (𝓝[≠] 0) (𝓝 (Q 0)) :=
      (dQ.differentiableAt (isOpen_ball.mem_nhds B0)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    exact tendsto_nhds_unique a (qlim.congr' (near0.mono fun w hw => (eQ hw).symm))
  have nQ : ∀ w ∈ B, Q w ≠ 0 := by
    intro w hw
    by_cases h : w = 0
    · rw [h, Q0]; exact one_ne_zero
    · rw [eQ ⟨hw, h⟩]
      have o := out w ⟨hw, h⟩
      exact div_ne_zero (by rw [hk _ o]; exact inv_ne_zero h) (ne _ (kV _ o))
  -- the square root
  obtain ⟨_, h, -, dh, Hh⟩ := (Conformal.Star.star isOpen_ball B0
    ((convex_ball _ _).starConvex B0) dQ).2 nQ
  have h2 (w) (hw : w ∈ B) : h w ^ 2 = Q w := (Hh w hw).2.symm
  have h0 : h 0 ^ 2 = 1 := by rw [h2 0 B0, Q0]
  let s := fun ζ => h (φ ζ)⁻¹ * h 0
  have inB (ζ) (hζ : ζ ∈ V c t) : (φ ζ)⁻¹ ∈ B := by
    have o := S.bij.mapsTo hζ
    exact (inv_out (inv_ne_zero (out_ne o))).mp (by rwa [inv_inv])
  have s2 (ζ) (hζ : ζ ∈ V c t) : s ζ ^ 2 = φ ζ / (ζ - c) := by
    have n := inv_ne_zero (out_ne (S.bij.mapsTo hζ))
    simp only [s]
    rw [mul_pow, h0, mul_one, h2 _ (inB ζ hζ), eQ ⟨inB ζ hζ, n⟩]
    simp only [q]
    rw [inv_inv, kh ζ hζ]
  have ds : DifferentiableOn ℂ s (V c t) :=
    (dh.comp (S.hol.inv fun ζ hζ => out_ne (S.bij.mapsTo hζ)) inB).mul_const _
  have slim : Tendsto s (cobounded ℂ) (𝓝 1) := by
    have a : Tendsto (fun ζ => (φ ζ)⁻¹) (cobounded ℂ) (𝓝 0) :=
      tendsto_inv₀_cobounded.comp (escapes S.asym)
    have b := ((dh.differentiableAt (isOpen_ball.mem_nhds B0)).continuousAt.tendsto.comp a).mul_const
      (h 0)
    rw [← sq, h0] at b
    exact b
  let φ₁ := fun z => z * s (f c z)
  have half (z) : z ∈ V c (t / 2) ↔ f c z ∈ V c t := by
    simp only [V, mem_ofPred_eq, double]
    constructor <;> intro <;> linarith
  have sqr (z) (hz : z ∈ V c (t / 2)) : φ₁ z ^ 2 = φ (f c z) := by
    have hz' := (half z).mp hz
    have e : f c z - c = z ^ 2 := by unfold f; ring
    have n := ne _ hz'
    rw [e] at n
    simp only [φ₁]
    rw [mul_pow, s2 _ hz', e, mul_div_cancel₀ _ n]
  have ne1 (z) (hz : z ∈ V c (t / 2)) : φ₁ z ≠ 0 := by
    intro e
    have := sqr z hz
    rw [e] at this
    exact out_ne (S.bij.mapsTo ((half z).mp hz)) (by rw [← this]; simp)
  have hol1 : DifferentiableOn ℂ φ₁ (V c (t / 2)) :=
    differentiableOn_id.mul (ds.comp (by unfold f; fun_prop) fun z hz => (half z).mp hz)
  have log1 (z) (hz : z ∈ V c (t / 2)) : Real.log ‖φ₁ z‖ = G c z := by
    have a := S.log _ ((half z).mp hz)
    rw [← sqr z hz, norm_pow, Real.log_pow, double] at a
    push_cast at a; linarith
  have asym1 : Tendsto (fun z => φ₁ z / z) (cobounded ℂ) (𝓝 1) := by
    refine (slim.comp (escapesf c)).congr' ?_
    filter_upwards [far 0] with z hz
    have : z ≠ 0 := norm_pos_iff.mp hz
    simp only [φ₁, comp_apply]; field_simp
  have odd (z) : φ₁ (-z) = -φ₁ z := by
    have : f c (-z) = f c z := by unfold f; ring
    simp only [φ₁, this]; ring
  have sub : V c t ⊆ V c (t / 2) := fun z hz => lt_of_le_of_lt (by linarith : t / 2 ≤ t) hz
  -- the new map agrees with the old one
  have agree : EqOn φ₁ φ (V c t) := by
    have con := stage_connected S
    rcases con.isPreconnected.eq_or_eq_neg_of_sq_eq (hol1.continuousOn.mono sub)
      S.hol.continuousOn (fun z hz => by
        simp only [Pi.pow_apply]; rw [sqr z (sub hz), S.sq z hz])
      (fun {z} hz => out_ne (S.bij.mapsTo hz)) with e | e
    · exact e
    · exfalso
      have a : Tendsto (fun z => φ₁ z / z) (cobounded ℂ) (𝓝 (-1)) := by
        refine S.asym.neg.congr' ?_
        filter_upwards [bigV c t] with z hz
        rw [e hz]; simp [neg_div]
      have := tendsto_nhds_unique asym1 a
      norm_num at this
  refine ⟨φ₁, ⟨hol1, ⟨?_, ?_, ?_⟩, log1, asym1, ?_⟩, agree⟩
  · intro z hz
    rw [mem_out (ne1 z hz), log1 z hz]; exact hz
  · intro x hx y hy e
    have a : φ (f c x) = φ (f c y) := by rw [← sqr x hx, ← sqr y hy, e]
    have b := S.bij.injOn ((half x).mp hx) ((half y).mp hy) a
    have d : x ^ 2 = y ^ 2 := by unfold f at b; exact add_right_cancel b
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp d with d | d
    · exact d
    · exfalso
      rw [d, odd] at e
      exact ne1 y hy (self_eq_neg.mp e.symm)
  · intro w hw
    have w0 := out_ne hw
    have w2 : w ^ 2 ∈ Out t := by
      rw [mem_out (pow_ne_zero 2 w0), norm_pow, Real.log_pow]
      have := (mem_out w0).mp hw
      push_cast; linarith
    obtain ⟨ζ, hζ, e⟩ := S.bij.surjOn w2
    obtain ⟨z, hz⟩ := IsSquare.exists_sq (ζ - c) (IsAlgClosed.isSquare _)
    have fz : f c z = ζ := by unfold f; rw [← hz]; ring
    have zV : z ∈ V c (t / 2) := (half z).mpr (by rwa [fz])
    have zV' : -z ∈ V c (t / 2) := (half _).mpr (by
      have : f c (-z) = f c z := by unfold f; ring
      rwa [this, fz])
    have d : φ₁ z ^ 2 = w ^ 2 := by rw [sqr z zV, fz, e]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp d with d | d
    · exact ⟨z, zV, d⟩
    · exact ⟨-z, zV', by rw [odd, d, neg_neg]⟩
  · intro z hz
    rw [agree ((half z).mp hz), sqr z hz]

lemma valueAt (c : ℂ) : G c c = 2 * G c 0 := by
  rw [← double]; congr 1; unfold f; ring

/-- Step 5. The coordinate exists on the whole set `U_c`. -/
lemma full (c : ℂ) : ∃ φ, Stage c (G c 0) φ := by
  let M := 2 * Real.log (2 + 2 * ‖c‖)
  have g0 := nonneg c 0
  rcases g0.eq_or_lt with e | pos
  · -- the fourth step is applied without end
    let T := max M 0 + 1
    have T0 : 0 < T := by positivity
    let τ := fun n : ℕ => T / 2 ^ n
    have τ0 (n) : 0 < τ n := by positivity
    have τs (n) : τ (n + 1) = τ n / 2 := by simp only [τ, pow_succ]; field_simp
    have step (n) (φ : {φ // Stage c (τ n) φ}) :
        ∃ φ₁ : {φ // Stage c (τ (n + 1)) φ}, EqOn φ₁.1 φ.1 (V c (τ n)) := by
      obtain ⟨φ₁, S, a⟩ := back (τ0 n).le (by rw [valueAt, ← e, mul_zero]; exact (τ0 n).le) φ.2
      rw [← τs] at S
      exact ⟨⟨φ₁, S⟩, a⟩
    choose next hn using step
    have first : Stage c (τ 0) (Escape.φ c) := start c (by
      simp only [τ, T, pow_zero, div_one]; linarith [le_max_left M 0])
    let s : ∀ n, {φ // Stage c (τ n) φ} := fun n => Nat.rec ⟨_, first⟩ (fun n φ => next n φ) n
    have mono {m n : ℕ} (h : m ≤ n) : V c (τ m) ⊆ V c (τ n) := fun z hz =>
      lt_of_le_of_lt (div_le_div_of_nonneg_left T0.le (by positivity)
        (pow_le_pow_right₀ one_le_two h)) (show τ m < G c z from hz)
    have agree {m n : ℕ} (h : m ≤ n) : EqOn (s n).1 (s m).1 (V c (τ m)) := by
      induction n, h using Nat.le_induction with
      | base => exact fun _ _ => rfl
      | succ n h ih => exact fun z hz => (hn n (s n) (mono h hz)).trans (ih hz)
    have small : Tendsto τ atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    have ex (z) (hz : z ∈ V c (G c 0)) : ∃ n, z ∈ V c (τ n) := by
      have hz' : G c 0 < G c z := hz
      rw [← e] at hz'
      exact (small.eventually (gt_mem_nhds hz')).exists
    classical
    let φ := fun z => if h : ∃ n, z ∈ V c (τ n) then (s (Nat.find h)).1 z else 0
    have val (n) : EqOn φ (s n).1 (V c (τ n)) := by
      intro z hz
      have h : ∃ n, z ∈ V c (τ n) := ⟨n, hz⟩
      simp only [φ, dite_eq_left h]
      exact (agree (Nat.find_min' h hz) (Nat.find_spec h)).symm
    have inside (n) : V c (τ n) ⊆ V c (G c 0) := fun z hz => by
      show G c 0 < G c z
      rw [← e]; exact (τ0 n).trans hz
    refine ⟨φ, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨n, h⟩ := ex z hz
      have o := (openV c (τ n)).mem_nhds h
      exact (((s n).2.hol.differentiableAt o).congr_of_eventuallyEq
        ((val n).eventuallyEq_of_mem o)).differentiableWithinAt
    · intro z hz
      obtain ⟨n, h⟩ := ex z hz
      rw [val n h]
      have a := (s n).2.bij.mapsTo h
      rw [mem_out (out_ne a), (s n).2.log z h]; exact hz
    · intro x hx y hy exy
      obtain ⟨m, hm⟩ := ex x hx
      obtain ⟨n, h⟩ := ex y hy
      have a := mono (le_max_left m n) hm
      have b := mono (le_max_right m n) h
      rw [val _ a, val _ b] at exy
      exact (s _).2.bij.injOn a b exy
    · intro w hw
      have w0 := out_ne hw
      have := (mem_out w0).mp hw
      rw [← e] at this
      obtain ⟨n, h⟩ := (small.eventually (gt_mem_nhds this)).exists
      obtain ⟨z, hz, ez⟩ := (s n).2.bij.surjOn ((mem_out w0).mpr h)
      exact ⟨z, inside n hz, by rw [val n hz, ez]⟩
    · intro z hz
      obtain ⟨n, h⟩ := ex z hz
      rw [val n h]; exact (s n).2.log z h
    · refine (s 0).2.asym.congr' ?_
      filter_upwards [bigV c (τ 0)] with z hz
      rw [val 0 hz]
    · intro z hz
      obtain ⟨n, h⟩ := ex z hz
      have h' : f c z ∈ V c (τ n) := by
        have h : τ n < G c z := h
        show τ n < G c (f c z)
        rw [double]; linarith [τ0 n]
      rw [val n h, val n h']; exact (s n).2.sq z h
  · -- the fourth step is applied `N` times
    obtain ⟨N, hN⟩ : ∃ N : ℕ, M < 2 ^ N * G c 0 := by
      have : Tendsto (fun N : ℕ => (2 : ℝ) ^ N * G c 0) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const pos
      exact (this.eventually_gt_atTop M).exists
    have down (n : ℕ) (h : n ≤ N) : ∃ φ, Stage c (2 ^ (N - n) * G c 0) φ := by
      induction n with
      | zero => exact ⟨_, start c hN⟩
      | succ n ih =>
        obtain ⟨φ, S⟩ := ih (by omega)
        have e : (2 : ℝ) ^ (N - n) = 2 ^ (N - (n + 1)) * 2 := by
          rw [← pow_succ]; congr 1; omega
        have one : (1 : ℝ) ≤ 2 ^ (N - (n + 1)) := one_le_pow₀ one_le_two
        obtain ⟨φ₁, S₁, -⟩ := back (by positivity) (by
          rw [valueAt, e]; nlinarith) S
        refine ⟨φ₁, ?_⟩
        have : (2 : ℝ) ^ (N - n) * G c 0 / 2 = 2 ^ (N - (n + 1)) * G c 0 := by rw [e]; ring
        rwa [this] at S₁
    simpa using down N le_rfl

/-- The two properties that determine Böttcher's coordinate on `U_c`. -/
structure IsCoordinate (c : ℂ) (φ : ℂ → ℂ) : Prop where
  hol : DifferentiableOn ℂ φ (V c (G c 0))
  sq : ∀ z ∈ V c (G c 0), φ (f c z) = φ z ^ 2
  asym : Tendsto (fun z => φ z / z) (cobounded ℂ) (𝓝 1)

/-- If all the powers of `x` with the exponents `2^n` are near `1`, then `x = 1`. -/
lemma powersNear {x : ℂ} (h : ∀ n : ℕ, ‖x ^ 2 ^ n - 1‖ ≤ 1 / 2) : x = 1 := by
  have g (n : ℕ) : (3 / 2 : ℝ) ^ n * ‖x - 1‖ ≤ ‖x ^ 2 ^ n - 1‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have e : x ^ 2 ^ (n + 1) - 1 = (x ^ 2 ^ n - 1) * (x ^ 2 ^ n + 1) := by
        rw [pow_succ 2 n, pow_mul]; ring
      have b : 3 / 2 ≤ ‖x ^ 2 ^ n + 1‖ := by
        have := norm_sub_norm_le (2 : ℂ) (1 - x ^ 2 ^ n)
        rw [show (2 : ℂ) - (1 - x ^ 2 ^ n) = x ^ 2 ^ n + 1 by ring, norm_sub_rev 1,
          Complex.norm_ofNat] at this
        linarith [h n]
      rw [e, norm_mul, pow_succ]
      nlinarith [norm_nonneg (x ^ 2 ^ n - 1), norm_nonneg (x - 1),
        mul_le_mul ih b (by norm_num) (norm_nonneg (x ^ 2 ^ n - 1))]
  by_contra ne
  have p : 0 < ‖x - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have t : Tendsto (fun n : ℕ => (3 / 2 : ℝ) ^ n * ‖x - 1‖) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const p
  obtain ⟨n, hn⟩ := (t.eventually_gt_atTop (1 / 2)).exists
  linarith [g n, h n]

/-- Step 5. Two solutions of the functional equation with `φ(z)/z → 1` agree far away. -/
lemma sameFar {α β : ℂ → ℂ} (a : ∀ᶠ z in cobounded ℂ, α (f c z) = α z ^ 2)
    (b : ∀ᶠ z in cobounded ℂ, β (f c z) = β z ^ 2)
    (aa : Tendsto (fun z => α z / z) (cobounded ℂ) (𝓝 1))
    (bb : Tendsto (fun z => β z / z) (cobounded ℂ) (𝓝 1)) : ∀ᶠ z in cobounded ℂ, α z = β z := by
  have q : Tendsto (fun z => α z / β z) (cobounded ℂ) (𝓝 1) := by
    have := aa.div bb one_ne_zero
    rw [div_one] at this
    refine this.congr' ?_
    filter_upwards [far 0] with z hz
    have : z ≠ 0 := norm_pos_iff.mp hz
    simp only [Pi.div_apply]
    rw [div_div_div_cancel_right₀ this]
  have b0 : ∀ᶠ z in cobounded ℂ, β z ≠ 0 := by
    filter_upwards [bb.eventually_ne one_ne_zero] with z hz e
    exact hz (by rw [e, zero_div])
  have close : ∀ᶠ z in cobounded ℂ, ‖α z / β z - 1‖ ≤ 1 / 2 := by
    filter_upwards [q.eventually (closedBall_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))]
      with z hz
    simpa [dist_eq_norm] using hz
  have all := a.and (b.and (b0.and close))
  obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.mp all
  filter_upwards [far R, farFar c] with z hz hF
  have big (n : ℕ) : R ≤ ‖(f c)^[n] z‖ := hz.le.trans (stays hF n).2
  have pw (n : ℕ) : α ((f c)^[n] z) / β ((f c)^[n] z) = (α z / β z) ^ 2 ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨x, y, -⟩ := hR (big n)
      rw [iterate_succ_apply', x, y, ← div_pow, ih, ← pow_mul, pow_succ]
  have := powersNear fun n => by rw [← pw n]; exact (hR (big n)).2.2.2
  exact (div_eq_one_iff_eq (hR (big 0)).2.2.1).mp this

/-- Step 5. The coordinate is unique. -/
lemma uniqueCoordinate {ψ : ℂ → ℂ} (S : Stage c (G c 0) φ) (H : IsCoordinate c ψ) :
    EqOn ψ φ (V c (G c 0)) := by
  have big := bigV c (G c 0)
  have e := sameFar (c := c) (big.mono H.sq) (big.mono S.sq) H.asym S.asym
  obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.mp (big.and e)
  have mem (z : ℂ) (h : |R| < ‖z‖) := hR (x := z) ((le_abs_self R).trans h.le)
  let z₀ : ℂ := ((|R| + 1 : ℝ) : ℂ)
  have h0 : |R| < ‖z₀‖ := by
    simp only [z₀, Complex.norm_real, Real.norm_eq_abs]
    exact (lt_add_one _).trans_le (le_abs_self _)
  have o : IsOpen {z : ℂ | |R| < ‖z‖} := isOpen_lt continuous_const continuous_norm
  exact (H.hol.analyticOnNhd (openV _ _)).eqOn_of_preconnected_of_eventuallyEq
    (S.hol.analyticOnNhd (openV _ _)) (stage_connected S).isPreconnected (mem z₀ h0).1
    (by filter_upwards [o.mem_nhds h0] with z hz using (mem z hz).2)

/-- Böttcher's coordinate `φ_c`. -/
def coordinate (c : ℂ) : ℂ → ℂ := (full c).choose

lemma isStage (c : ℂ) : Stage c (G c 0) (coordinate c) := (full c).choose_spec

lemma isCoordinate (c : ℂ) : IsCoordinate c (coordinate c) :=
  ⟨(isStage c).hol, (isStage c).sq, (isStage c).asym⟩

/-- Step 6. For `|z| > R` the coordinate is given by the product. -/
lemma isProduct {z : ℂ} (h : (c, z) ∈ Far) : coordinate c z = Escape.φ c z := by
  let O := {z : ℂ | (c, z) ∈ Far}
  have oO : IsOpen O := openFar.preimage (continuous_const.prodMk continuous_id)
  have cO : IsConnected O := by
    have := connectedOut (Real.log (2 + 2 * ‖c‖))
    rwa [Out, Real.exp_log (by positivity)] at this
  have sub : O ⊆ V c (G c 0) := fun z hz => above hz
  have e := sameFar (c := c) ((bigV c _).mono (isStage c).sq) ((farFar c).mono fun z => square)
    (isStage c).asym (asymφ c)
  obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.mp ((farFar c).and e)
  let z₀ : ℂ := ((|R| + 1 : ℝ) : ℂ)
  have h0 : |R| < ‖z₀‖ := by
    simp only [z₀, Complex.norm_real, Real.norm_eq_abs]
    exact (lt_add_one _).trans_le (le_abs_self _)
  have o : IsOpen {z : ℂ | |R| < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have mem (z : ℂ) (h : |R| < ‖z‖) := hR (x := z) ((le_abs_self R).trans h.le)
  exact (((isStage c).hol.mono sub).analyticOnNhd oO).eqOn_of_preconnected_of_eventuallyEq
    ((holφ oO (differentiableOn_const c) differentiableOn_id fun _ h => h).analyticOnNhd oO)
    cO.isPreconnected (mem z₀ h0).1
    (by filter_upwards [o.mem_nhds h0] with z hz using (mem z hz).2) h

end Arche.Lessons.SmallDivisors.Boettcher
