import Arche.Lessons.PlaneFlows.Shared
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Steps 1 and 2 of `ana.plane-flows.inside.proof`: along a simple closed curve with a continuous
derivative that is never zero the winding number on the left is one more than on the right, and
it has exactly two values. The certificate is in `Inside.lean`. -/

open Set Filter Topology Metric Complex
namespace Arche.Lessons.PlaneFlows.Jump
open Shared

/-- A simple closed curve `x` with period `P` and the continuous derivative `v`, which is never
zero. -/
structure Curve (x v : ℝ → ℂ) (P : ℝ) : Prop where
  pos : 0 < P
  per : ∀ t, x (t + P) = x t
  cont : Continuous v
  deriv : ∀ t, HasDerivAt x (v t) t
  simple : ∀ s t, x s = x t → ∃ n : ℤ, t - s = n * P
  ne : ∀ t, v t ≠ 0

/-- The winding number around `w`. -/
noncomputable def wind (x v : ℝ → ℂ) (P : ℝ) (w : ℂ) : ℂ := arcInt x v 0 P w / (2 * Real.pi * I)

variable {x v : ℝ → ℂ} {P : ℝ} (h : Curve x v P)
include h

lemma Curve.arc {a b : ℝ} (hab : a ≤ b) : Arc x v a b :=
  ⟨hab, h.cont.continuousOn, fun t _ => (h.deriv t).hasDerivWithinAt⟩

lemma Curve.cx : Continuous x := continuous_iff_continuousAt.2 fun t => (h.deriv t).continuousAt

lemma Curve.vper (t : ℝ) : v (t + P) = v t := by
  have a := (h.deriv (t + P)).comp_add_const t P
  rw [show (fun t => x (t + P)) = x from funext h.per] at a
  exact a.unique (h.deriv t)

lemma Curve.mem {a : ℝ} {w : ℂ} (hw : w ∈ range x) : w ∈ x '' Icc a (a + P) := by
  obtain ⟨t, rfl⟩ := hw
  obtain ⟨u, hu, e⟩ := Function.Periodic.exists_mem_Ico (f := x) h.per h.pos t a
  exact ⟨u, Ico_subset_Icc_self hu, e.symm⟩

lemma Curve.range_eq : range x = x '' Icc 0 P := by
  refine Subset.antisymm (fun w hw => ?_) (image_subset_range _ _)
  simpa using h.mem (a := 0) hw

lemma Curve.compact : IsCompact (range x) := by
  rw [h.range_eq]; exact isCompact_Icc.image h.cx

/-- The integral can be taken over each interval of the length of a period. -/
lemma Curve.shift (a : ℝ) (w : ℂ) : arcInt x v 0 P w = arcInt x v a (a + P) w := by
  have p : Function.Periodic (fun t => v t / (x t - w)) P := fun t => by
    simp only [h.vper, h.per]
  have := Function.Periodic.intervalIntegral_add_eq p 0 a
  rwa [zero_add] at this

lemma Curve.int {w : ℂ} (hw : w ∉ range x) : ∃ n : ℤ, wind x v P w = n := by
  rw [h.range_eq] at hw
  refine int_of_exp ?_
  have e : x P = x 0 := by rw [← h.per 0, zero_add]
  rw [(h.arc h.pos.le).exp hw, e]
  exact div_self fun e => hw ⟨0, ⟨le_rfl, h.pos.le⟩, sub_eq_zero.1 e⟩

lemma Curve.contAt {w : ℂ} (hw : w ∉ range x) : ContinuousAt (wind x v P) w := by
  rw [h.range_eq] at hw
  exact ((h.arc h.pos.le).continuousAt hw).div_const _

omit h in
/-- A function that is continuous at `p` and has integers as values near `p` is constant near
`p`. -/
lemma locally_const {N : ℂ → ℂ} {p : ℂ} (hN : ContinuousAt N p)
    (hi : ∀ᶠ w in 𝓝 p, ∃ n : ℤ, N w = n) : ∀ᶠ w in 𝓝 p, N w = N p := by
  obtain ⟨m, hm⟩ := hi.self_of_nhds
  filter_upwards [hi, Metric.continuousAt_iff'.1 hN 1 one_pos] with w ⟨n, hn⟩ hd
  rw [hn, hm] at hd ⊢
  rw [Complex.dist_eq, ← Int.cast_sub, Complex.norm_intCast] at hd
  have : |n - m| < 1 := by exact_mod_cast hd
  rw [Int.abs_lt_one_iff, sub_eq_zero] at this
  rw [this]

omit h in
lemma toward {O : Set ℂ} {p : ℂ} (hO : O ∈ 𝓝 p) (d : ℂ) (σ : ℝ) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, p + (σ * η : ℝ) * d ∈ O := by
  have c1 : Continuous fun η : ℝ => p + (σ * η : ℝ) * d := by fun_prop
  have := c1.continuousAt.tendsto (x := 0)
  simp only [mul_zero, ofReal_zero, zero_mul, add_zero] at this
  exact (this.mono_left nhdsWithin_le_nhds) hO

set_option maxHeartbeats 800000 in
/-- Step 1. At each point `x(t₀)` there is an integer `l` such that `n` is `l` or `l - 1` near
`x(t₀)` outside the curve, and for `t` near `t₀` it is `l` just to the left of `x(t)` and `l - 1`
just to the right. -/
theorem Curve.jump (t₀ : ℝ) : ∃ l : ℤ, ∃ W ∈ 𝓝 (x t₀),
    (∀ w ∈ W, w ∉ range x → wind x v P w = l ∨ wind x v P w = l - 1) ∧
    ∀ᶠ t in 𝓝 t₀, ∀ᶠ η : ℝ in 𝓝[>] 0,
      (x t + η * (I * v t) ∉ range x ∧ wind x v P (x t + η * (I * v t)) = l) ∧
      (x t - η * (I * v t) ∉ range x ∧ wind x v P (x t - η * (I * v t)) = l - 1) := by
  have hP := h.pos
  let c := v t₀
  have hc : c ≠ 0 := h.ne t₀
  -- after division by `c` the curve runs to the right near `t₀`
  have cq : ContinuousAt (fun t => v t / c - 1) t₀ := by
    have := h.cont; fun_prop
  have e0 : v t₀ / c - 1 = 0 := by simp only [c]; rw [div_self hc, sub_self]
  obtain ⟨δ', hδ', hq'⟩ := Metric.eventually_nhds_iff.1
    (cq.norm.eventually_lt_const (by rw [e0, norm_zero]; norm_num : ‖v t₀ / c - 1‖ < 1/2))
  let δ := min δ' P / 4
  have hδ : 0 < δ := by simp only [δ]; positivity
  have hδ1 : δ < δ' := by have := min_le_left δ' P; simp only [δ]; linarith
  have hδ2 : δ ≤ P / 4 := by have := min_le_right δ' P; simp only [δ]; linarith
  let a := t₀ - δ
  let b := t₀ + δ
  have hab : a ≤ b := by simp only [a, b]; linarith
  have hq (t) (ht : t ∈ Icc a b) : ‖v t / c - 1‖ < 1/2 := by
    refine hq' ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> simp only [a, b] at ht <;> linarith [ht.1, ht.2]
  have slope {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
      (t - s) / 2 ≤ ((x t - x s) / c).re ∧ |((x t - x s) / c).im| ≤ ((x t - x s) / c).re := by
    have d (u : ℝ) : HasDerivAt (fun u : ℝ => x u / c - (u:ℂ)) (v u / c - 1) u :=
      ((h.deriv u).div_const c).sub (hasDerivAt_id u).ofReal_comp
    have m := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu => (d u).hasDerivWithinAt) (fun u hu => (hq u hu).le) hs ht
    rw [Real.norm_of_nonneg (by linarith : 0 ≤ t - s),
      show x t / c - (t:ℂ) - (x s / c - s) = (x t - x s) / c - ((t - s : ℝ) : ℂ) by
        push_cast; ring] at m
    have r := abs_le.1 ((abs_re_le_norm _).trans m)
    have i := (abs_im_le_norm _).trans m
    rw [sub_re, ofReal_re] at r
    rw [sub_im, ofReal_im, sub_zero] at i
    constructor <;> linarith [r.1]
  have cx := h.cx
  -- the rest of the curve does not come near `x(t₀)`
  have hbP : b ≤ a + P := by simp only [a, b]; linarith
  have rest : x t₀ ∉ x '' Icc b (a + P) := by
    rintro ⟨t, ht, e⟩
    obtain ⟨n, hn⟩ := h.simple _ _ e.symm
    simp only [a, b] at ht
    have h1 : 0 < (n:ℝ) * P := by rw [← hn]; linarith [ht.1]
    have h2 : (n:ℝ) * P < 1 * P := by rw [← hn]; linarith [ht.2]
    have h3 : (0:ℝ) < n := pos_of_mul_pos_left h1 hP.le
    have h4 := lt_of_mul_lt_mul_right h2 hP.le
    have h5 : 0 < n := by exact_mod_cast h3
    have h6 : n < 1 := by exact_mod_cast h4
    omega
  have crest : IsClosed (x '' Icc b (a + P)) := (isCompact_Icc.image cx).isClosed
  have ma : x a ∈ x '' Icc b (a + P) := ⟨a + P, ⟨hbP, le_rfl⟩, h.per a⟩
  have mb : x b ∈ x '' Icc b (a + P) := ⟨b, ⟨le_rfl, hbP⟩, rfl⟩
  -- the two continuous branches
  let G := fun (k : ℂ) (w : ℂ) =>
    (log (k * (x b - w)) - log (k * (x a - w)) + arcInt x v b (a + P) w) / (2 * Real.pi * I)
  have Gint {k : ℂ} (hk : k ≠ 0) {w : ℂ} (hw : w ∉ x '' Icc b (a + P)) : ∃ n : ℤ, G k w = n := by
    have na : x a - w ≠ 0 := fun e => hw (by rw [← sub_eq_zero.1 e]; exact ma)
    have nb : x b - w ≠ 0 := fun e => hw (by rw [← sub_eq_zero.1 e]; exact mb)
    refine int_of_exp ?_
    rw [Complex.exp_add, Complex.exp_sub, exp_log (mul_ne_zero hk nb), exp_log (mul_ne_zero hk na),
      (h.arc hbP).exp hw, h.per]
    field_simp
  -- for points above and below the graph the winding number is given by a branch
  have windG {k : ℂ} (hk : k ≠ 0) {w : ℂ} (hw : w ∉ range x)
      (hs : ∀ t ∈ Icc a b, k * (x t - w) ∈ slitPlane) : wind x v P w = G k w := by
    have i1 := ((h.arc hab).integrand (w := w) fun hh => hw (image_subset_range _ _ hh)).intervalIntegrable_of_Icc
      (μ := MeasureTheory.volume) hab
    have i2 := ((h.arc hbP).integrand (w := w) fun hh => hw (image_subset_range _ _ hh)).intervalIntegrable_of_Icc
      (μ := MeasureTheory.volume) hbP
    simp only [wind, G]
    rw [h.shift a, ← (h.arc hab).primitive hk hs]
    congr 1
    exact (intervalIntegral.integral_add_adjacent_intervals i1 i2).symm
  let co := fun w : ℂ => w / c
  have cco : Continuous co := by simp only [co]; fun_prop
  -- `w` is above or below the graph
  let Above := fun w : ℂ => ∀ t ∈ Icc a b, ((x t - w) / c).re = 0 → ((x t - w) / c).im < 0
  let Below := fun w : ℂ => ∀ t ∈ Icc a b, ((x t - w) / c).re = 0 → 0 < ((x t - w) / c).im
  have m0 : t₀ ∈ Icc a b := ⟨by simp only [a]; linarith, by simp only [b]; linarith⟩
  have mA : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have mB : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have sl1 : 0 < ((x b - x t₀) / c).re := by
    have := (slope m0 mB m0.2).1; simp only [b] at this ⊢; linarith
  have sl2 : ((x a - x t₀) / c).re < 0 := by
    have h1 := (slope mA m0 m0.1).1
    rw [← neg_sub (x t₀) (x a), neg_div, neg_re]
    simp only [a] at h1 ⊢; linarith
  -- a neighbourhood of `x(t₀)`
  have E1 : ∀ᶠ w in 𝓝 (x t₀), 0 < ((x b - w) / c).re := by
    have : ContinuousAt (fun w => ((x b - w) / c).re) (x t₀) := by fun_prop
    exact this.eventually_const_lt sl1
  have E2 : ∀ᶠ w in 𝓝 (x t₀), ((x a - w) / c).re < 0 := by
    have : ContinuousAt (fun w => ((x a - w) / c).re) (x t₀) := by fun_prop
    exact this.eventually_lt_const sl2
  have E3 : ∀ᶠ w in 𝓝 (x t₀), w ∉ x '' Icc b (a + P) := crest.isOpen_compl.mem_nhds rest
  have kI : I / c ≠ 0 := div_ne_zero I_ne_zero hc
  have E4 : ∀ᶠ w in 𝓝 (x t₀), G (I / c) w = G (I / c) (x t₀) := by
    refine locally_const ?_ (E3.mono fun w hw => Gint kI hw)
    have q1 : ContinuousAt (fun w : ℂ => I / c * (x b - w)) (x t₀) := by fun_prop
    have q2 : ContinuousAt (fun w : ℂ => I / c * (x a - w)) (x t₀) := by fun_prop
    have s1 : I / c * (x b - x t₀) ∈ slitPlane := by
      rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mem_slit_up fun e => absurd e sl1.ne'
    have s2 : I / c * (x a - x t₀) ∈ slitPlane := by
      rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mem_slit_up fun e => absurd e sl2.ne
    exact (((q1.clog s1).sub (q2.clog s2)).add ((h.arc hbP).continuousAt rest)).div_const _
  obtain ⟨l, hl⟩ := Gint kI rest
  have E5 : ∀ᶠ w in 𝓝 (x t₀), G (-I / c) w = l - 1 := by
    filter_upwards [E1, E2, E4] with w h1 h2 h4
    rw [hl] at h4
    have r := log_right h1
    have l' := log_left h2
    have e1 (z : ℂ) : I / c * z = I * (z / c) := by ring
    have e2 (z : ℂ) : -I / c * z = -I * (z / c) := by ring
    rw [← h4, eq_sub_iff_add_eq]
    simp only [G, e1, e2]
    rw [div_add_one two_pi_I_ne_zero]
    congr 1
    linear_combination l' - r
  have offA {w : ℂ} (hw : w ∉ x '' Icc b (a + P)) (hs : ∀ t ∈ Icc a b, x t ≠ w) :
      w ∉ range x := fun hr => by
    obtain ⟨t, ht, e⟩ := h.mem (a := a) hr
    rcases le_total t b with hl | hl
    · exact hs t ⟨ht.1, hl⟩ e
    · exact hw ⟨t, ⟨hl, ht.2⟩, e⟩
  have offAb {w : ℂ} (hw : w ∉ x '' Icc b (a + P)) (hs : Above w) : w ∉ range x :=
    offA hw fun t ht e => by have := hs t ht (by simp [e]); simp [e] at this
  have offBe {w : ℂ} (hw : w ∉ x '' Icc b (a + P)) (hs : Below w) : w ∉ range x :=
    offA hw fun t ht e => by have := hs t ht (by simp [e]); simp [e] at this
  have valA {w : ℂ} (hw : w ∉ range x) (hs : Above w) (e : G (I / c) w = G (I / c) (x t₀)) :
      wind x v P w = l := by
    rw [windG kI hw fun t ht => ?_, e, hl]
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mem_slit_up (hs t ht)
  have valB {w : ℂ} (hw : w ∉ range x) (hs : Below w) (e : G (-I / c) w = l - 1) :
      wind x v P w = l - 1 := by
    rw [windG (div_ne_zero (neg_ne_zero.2 I_ne_zero) hc) hw fun t ht => ?_, e]
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mem_slit_down (hs t ht)
  let W := {w : ℂ | 0 < ((x b - w) / c).re ∧ ((x a - w) / c).re < 0 ∧ w ∉ x '' Icc b (a + P) ∧
    G (I / c) w = G (I / c) (x t₀) ∧ G (-I / c) w = l - 1}
  have hW : W ∈ 𝓝 (x t₀) := by
    filter_upwards [E1, E2, E3, E4, E5] with w h1 h2 h3 h4 h5 using ⟨h1, h2, h3, h4, h5⟩
  -- the real parts increase along the graph
  have uniq {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
      (e : ((x t - x s) / c).re = 0) : s = t := by
    rcases le_total s t with hh | hh
    · have := (slope hs ht hh).1; linarith
    · have := (slope ht hs hh).1
      rw [← neg_sub (x t) (x s), neg_div, neg_re, e] at this; linarith
  refine ⟨l, W, hW, fun w hw hr => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hw
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc hab
      (f := fun t => ((x t - w) / c).re) (by fun_prop) ⟨h2.le, h1.le⟩
    have key (s) (hs : s ∈ Icc a b) (e' : ((x s - w) / c).re = 0) : s = t := by
      refine uniq hs ht ?_
      rw [show (x t - x s) / c = (x t - w) / c - (x s - w) / c by ring, sub_re, e']
      simpa using e
    have ne : ((x t - w) / c).im ≠ 0 := fun e' => hr ⟨t, by
      have : (x t - w) / c = 0 := Complex.ext e e'
      rw [div_eq_zero_iff] at this
      exact sub_eq_zero.1 (this.resolve_right hc)⟩
    rcases lt_or_gt_of_ne ne with hh | hh
    · exact .inl (valA hr (fun s hs e' => by rw [key s hs e']; exact hh) h4)
    · exact .inr (valB hr (fun s hs e' => by rw [key s hs e']; exact hh) h5)
  · have T2 : ∀ᶠ t in 𝓝 t₀, W ∈ 𝓝 (x t) := cx.continuousAt.eventually (eventually_mem_nhds_iff.2 hW)
    have T1 : ∀ᶠ t in 𝓝 t₀, t ∈ Icc a b :=
      Icc_mem_nhds (by simp only [a]; linarith) (by simp only [b]; linarith)
    filter_upwards [T1, T2] with t ht htW
    have lim (σ : ℝ) : ∀ᶠ η : ℝ in 𝓝[>] 0, x t + (σ * η : ℝ) * (I * v t) ∈ W :=
      toward htW _ σ
    have qt := hq t ht
    have q1 := abs_lt.1 ((abs_re_le_norm _).trans_lt qt)
    have q2 := (abs_im_le_norm _).trans_lt qt
    rw [sub_re, one_re] at q1
    rw [sub_im, one_im, sub_zero] at q2
    -- the point on the side `σ` of the curve
    have side {σ η : ℝ} (s : ℝ) (hs : s ∈ Icc a b)
        (e : ((x s - (x t + (σ * η : ℝ) * (I * v t))) / c).re = 0) :
        |((x s - x t) / c).im| ≤ |σ * η| * |(v t / c).im| ∧
        ((x s - (x t + (σ * η : ℝ) * (I * v t))) / c).im =
          ((x s - x t) / c).im - σ * η * (v t / c).re := by
      have e1 : (x s - (x t + (σ * η : ℝ) * (I * v t))) / c =
          (x s - x t) / c - (σ * η : ℝ) * (I * (v t / c)) := by ring
      rw [e1, sub_re, re_ofReal_mul, I_mul_re] at e
      refine ⟨?_, by rw [e1, sub_im, im_ofReal_mul, I_mul_im]⟩
      have e2 : ((x s - x t) / c).re = -(σ * η * (v t / c).im) := by linarith
      rw [← abs_mul, ← abs_neg (σ * η * (v t / c).im), ← e2]
      rcases le_total t s with hh | hh
      · exact (slope ht hs hh).2.trans (le_abs_self _)
      · have := (slope hs ht hh).2
        rw [← neg_sub (x s) (x t), neg_div, neg_re, neg_im, abs_neg] at this
        exact this.trans (neg_le_abs _)
    filter_upwards [lim 1, lim (-1), self_mem_nhdsWithin] with η w1 w2 hη
    have hη' : (0:ℝ) < η := hη
    rw [one_mul] at w1
    rw [neg_one_mul, ofReal_neg, neg_mul, ← sub_eq_add_neg] at w2
    have A1 : Above (x t + η * (I * v t)) := fun s hs e => by
      have := side (σ := 1) (η := η) s hs (by rwa [one_mul])
      rw [one_mul, abs_of_pos hη'] at this
      rw [this.2]
      have h1 := (abs_le.1 this.1).2
      nlinarith [q1.1]
    have B1 : Below (x t - η * (I * v t)) := fun s hs e => by
      have := side (σ := -1) (η := η) s hs (by
        rw [neg_one_mul, ofReal_neg, neg_mul, ← sub_eq_add_neg]; exact e)
      rw [neg_one_mul, ofReal_neg, neg_mul, ← sub_eq_add_neg, abs_neg, abs_of_pos hη'] at this
      rw [this.2]
      have h1 := (abs_le.1 this.1).1
      nlinarith [q1.1]
    have o1 := offAb w1.2.2.1 A1
    have o2 := offBe w2.2.2.1 B1
    exact ⟨⟨o1, valA o1 A1 w1.2.2.2.1⟩, o2, valB o2 B1 w2.2.2.2.2⟩

/-- The winding number is zero far away. -/
lemma Curve.far : ∃ R : ℝ, ∀ w : ℂ, R ≤ ‖w‖ → w ∉ range x ∧ wind x v P w = 0 := by
  obtain ⟨M, hM⟩ := h.compact.isBounded.exists_norm_le
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (h.cont.continuousOn (s := Icc 0 P))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, h.pos.le⟩)
  have hP := h.pos
  let K := C * P + 1
  have hK : 0 < K := by positivity
  have hM' : ∀ t, ‖x t‖ ≤ M := fun t => hM _ (mem_range_self t)
  refine ⟨M + K, fun w hw => ?_⟩
  have dist_ (t : ℝ) : K ≤ ‖x t - w‖ := by
    have := norm_sub_norm_le w (x t)
    rw [norm_sub_rev] at this
    linarith [hM' t]
  have hr : w ∉ range x := by
    rintro ⟨t, e⟩
    have := dist_ t
    rw [e, sub_self, norm_zero] at this; linarith
  refine ⟨hr, ?_⟩
  obtain ⟨n, hn⟩ := h.int hr
  have b : ‖arcInt x v 0 P w‖ ≤ C / K * |P - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
      rw [norm_div]
      have := hC t (by rw [uIoc_of_le hP.le] at ht; exact Ioc_subset_Icc_self ht)
      gcongr
      exact dist_ t
  have b1 : ‖arcInt x v 0 P w‖ < 1 := by
    refine b.trans_lt ?_
    rw [sub_zero, abs_of_pos hP, div_mul_eq_mul_div, div_lt_one hK]
    simp only [K]; linarith
  have b2 : ‖wind x v P w‖ < 1 := by
    have h2 : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
      simp [abs_of_pos Real.pi_pos]
    have h3 : (1:ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
    rw [wind, norm_div, h2, div_lt_one (by linarith)]
    linarith
  rw [hn, Complex.norm_intCast] at b2
  have : |n| < 1 := by exact_mod_cast b2
  rw [hn, Int.abs_lt_one_iff.1 this, Int.cast_zero]

/-- Step 2: `n` has exactly the two values `0` and `ε`. -/
theorem Curve.values : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ wind x v P '' (range x)ᶜ = {0, (ε:ℂ)} := by
  -- the value on the left is locally constant along the curve
  choose l W hW hnear hside using h.jump
  have lc : IsLocallyConstant l := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t₀
    filter_upwards [hside t₀] with t ht
    obtain ⟨η, h1, h2⟩ := (ht.and (hside t).self_of_nhds).exists
    have := h2.1.2.symm.trans h1.1.2
    exact_mod_cast this
  have const (t : ℝ) : l t = l 0 := lc.apply_eq_of_preconnectedSpace t 0
  set k := l 0
  -- on the outside of the curve there is no third value
  have two (w : ℂ) (hw : w ∉ range x) : wind x v P w = k ∨ wind x v P w = k - 1 := by
    obtain ⟨p, ⟨t, rfl⟩, hp⟩ := h.compact.exists_infDist_eq_dist (range_nonempty x) w
    let q := fun s : ℝ => w + (s : ℂ) * (x t - w)
    have cq : Continuous q := by simp only [q]; fun_prop
    have hpos : 0 < dist w (x t) := dist_pos.2 fun e => hw ⟨t, e.symm⟩
    have off (s) (hs : s ∈ Ico (0:ℝ) 1) : q s ∉ range x := fun hr => by
      have h1 := infDist_le_dist_of_mem (x := w) hr
      have h2 : dist w (q s) = s * dist w (x t) := by
        rw [dist_eq_norm, dist_eq_norm, ← norm_neg (w - x t), neg_sub]
        simp only [q, sub_add_cancel_left, norm_neg, norm_mul, norm_real,
          Real.norm_of_nonneg hs.1]
      rw [hp, h2] at h1
      nlinarith [hs.2]
    have near : ∀ᶠ s in 𝓝[<] (1:ℝ), q s ∈ W t := by
      have := cq.continuousAt.tendsto (x := 1)
      simp only [q, ofReal_one, one_mul, add_sub_cancel] at this
      exact (this.mono_left nhdsWithin_le_nhds) (hW t)
    obtain ⟨s, h1, h2⟩ := (near.and (Ico_mem_nhdsLT (zero_lt_one' ℝ))).exists
    have e : wind x v P w = wind x v P (q s) := by
      have := const_of_int (N := fun s => wind x v P (q s)) (isPreconnected_Ico (a := (0:ℝ)) (b := 1))
        (fun s hs => (ContinuousAt.comp (g := wind x v P) (h.contAt (off s hs))
          cq.continuousAt).continuousWithinAt) (fun s hs => h.int (off s hs))
        (p := 0) (q := s) ⟨le_rfl, one_pos⟩ h2
      simpa [q] using this
    rw [e, ← const t]
    exact hnear t _ h1 (off s h2)
  obtain ⟨η, h1, h2⟩ := (hside 0).self_of_nhds.exists
  obtain ⟨R, hR⟩ := h.far
  obtain ⟨hr, h0⟩ := hR (|R| : ℝ) (by rw [norm_real, Real.norm_eq_abs, abs_abs]; exact le_abs_self R)
  have occ1 : (k:ℂ) ∈ wind x v P '' (range x)ᶜ := ⟨_, h1.1, h1.2⟩
  have occ2 : (k:ℂ) - 1 ∈ wind x v P '' (range x)ᶜ := ⟨_, h2.1, h2.2⟩
  rcases two _ hr with e | e
  · have k0 : k = 0 := by rw [h0] at e; exact_mod_cast e.symm
    refine ⟨-1, .inr rfl, Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      rcases two w hw with e | e
      · left; rw [e, k0, Int.cast_zero]
      · right; rw [e, k0]; simp
    · rintro _ (rfl | rfl)
      · simpa [k0] using occ1
      · simpa [k0] using occ2
  · have k1 : k = 1 := by
      rw [h0] at e
      have : (k:ℂ) = 1 := by linear_combination -e
      exact_mod_cast this
    refine ⟨1, .inl rfl, Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      rcases two w hw with e | e
      · right; rw [e, k1]; simp
      · left; rw [e, k1]; simp
    · rintro _ (rfl | rfl)
      · simpa [k1] using occ2
      · simpa [k1] using occ1

/-- The set with the winding number `m`. -/
def region (x v : ℝ → ℂ) (P : ℝ) (m : ℂ) : Set ℂ := {w | w ∉ range x ∧ wind x v P w = m}

lemma Curve.region_open (m : ℂ) : IsOpen (region x v P m) := by
  rw [isOpen_iff_mem_nhds]
  rintro w ⟨h1, h2⟩
  have o : ∀ᶠ z in 𝓝 w, z ∉ range x := h.compact.isClosed.isOpen_compl.mem_nhds h1
  filter_upwards [o, locally_const (h.contAt h1) (o.mono fun z hz => h.int hz)] with z h3 h4
  exact ⟨h3, h4.trans h2⟩

/-- Step 2: the inside is open, bounded and not empty, and together with the curve it is
compact. -/
theorem Curve.inside {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (he : wind x v P '' (range x)ᶜ = {0, (ε:ℂ)}) :
    IsOpen (region x v P ε) ∧ Bornology.IsBounded (region x v P ε) ∧ (region x v P ε).Nonempty ∧
      IsCompact (region x v P ε ∪ range x) := by
  have ne : (ε:ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> simp
  have bd : Bornology.IsBounded (region x v P ε) := by
    obtain ⟨R, hR⟩ := h.far
    refine isBounded_iff_forall_norm_le.2 ⟨R, fun w hw => ?_⟩
    by_contra! hl
    exact ne (hw.2.symm.trans (hR w hl.le).2)
  refine ⟨h.region_open _, bd, ?_, ?_⟩
  · obtain ⟨w, h1, h2⟩ := (he ▸ .inr rfl : (ε:ℂ) ∈ wind x v P '' (range x)ᶜ)
    exact ⟨w, h1, h2⟩
  · refine Metric.isCompact_of_isClosed_isBounded ?_ (bd.union h.compact.isBounded)
    have : region x v P ε ∪ range x = (region x v P 0)ᶜ := by
      ext w
      constructor
      · rintro (h1 | h1) h2
        · exact ne (h1.2.symm.trans h2.2)
        · exact h2.1 h1
      · intro h1
        by_cases hw : w ∈ range x
        · exact .inr hw
        · left
          have : wind x v P w ∈ ({0, (ε:ℂ)} : Set ℂ) := he ▸ mem_image_of_mem _ hw
          exact ⟨hw, this.resolve_left fun e => h1 ⟨hw, e⟩⟩
    rw [this]
    exact (h.region_open 0).isClosed_compl

end Arche.Lessons.PlaneFlows.Jump
