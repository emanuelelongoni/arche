import Mathlib

namespace Arche.Lessons.Astra.AnaRates1.Damped

open Real Filter Topology
open Complex (I)
noncomputable section

private lemma roots {c p : ℝ} (hc : 0 < c) (hp : 0 < p) :
    ∃ a b : ℂ, a.re < 0 ∧ b.re < 0 ∧ a + b = -(2*c) ∧ a*b = (p:ℂ)^2 := by
  obtain ⟨d, hd, hl⟩ : ∃ d : ℂ, d^2 = (c:ℂ)^2 - (p:ℂ)^2 ∧ |d.re| < c := by
    by_cases h : 0 ≤ c^2 - p^2
    · refine ⟨↑√(c^2-p^2), ?_, ?_⟩
      · exact_mod_cast sq_sqrt h
      · simp only [Complex.ofReal_re, abs_of_nonneg (sqrt_nonneg _)]
        exact (Real.sqrt_lt h hc.le).mpr (by nlinarith)
    · refine ⟨↑√(p^2-c^2) * I, ?_, by simpa⟩
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, sq_sqrt (by linarith : 0 ≤ p^2-c^2)]
      push_cast
      ring
  refine ⟨-c+d, -c-d, ?_, ?_, by ring, ?_⟩
  · simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re]
    linarith [(abs_lt.mp hl).2]
  · simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re]
    linarith [(abs_lt.mp hl).1]
  · linear_combination -hd

private def E (a : ℂ) (t : ℝ) := Complex.exp (a*t)

private lemma dE (a : ℂ) (t : ℝ) : HasDerivAt (E a) (a * E a t) t := by
  have h : HasDerivAt (fun z : ℂ => Complex.exp (a*z)) (a * E a t) (t:ℂ) := by
    convert ((hasDerivAt_id' (t:ℂ)).const_mul a).cexp using 1
    unfold E
    ring
  exact h.comp_ofReal

private lemma decay {a : ℂ} (ha : a.re < 0) : Tendsto (E a) atTop (𝓝 0) := by
  apply Complex.tendsto_exp_nhds_zero_iff.mpr
  rw [← tendsto_neg_atTop_iff]
  simpa [Complex.mul_re] using tendsto_id.const_mul_atTop (neg_pos.mpr ha)

private lemma polyDecay {a : ℂ} (ha : a.re < 0) :
    Tendsto (fun t : ℝ => (t:ℂ)*E a t) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.const_mul_atTop (neg_pos.mpr ha))).div_const (-a.re)
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simp [E, Complex.norm_exp, abs_of_nonneg ht]
  field_simp [ha.ne]

private lemma fixed (f : ℝ → ℂ) (h : ∀ t, HasDerivAt f 0 t) (t : ℝ) : f t = f 0 :=
  is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0

private lemma cancelE (a : ℂ) (t : ℝ) : E (-a) t * E a t = 1 := by
  rw [E, E, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]

-- Apply the first order factor D - b and integrate with the factor exp(-at).
private lemma mode (x v : ℝ → ℂ) (a b : ℂ)
    (h : ∀ t, HasDerivAt x (v t) t ∧ HasDerivAt v ((a+b)*v t - a*b*x t) t)
    (t : ℝ) : v t - b*x t = (v 0 - b*x 0)*E a t := by
  have e := fixed (fun s => E (-a) s * (v s - b*x s)) (fun s => by
    convert (dE (-a) s).mul ((h s).2.sub ((h s).1.const_mul b)) using 1
    simp only [Pi.sub_apply]
    ring) t
  rw [show E (-a) 0 = 1 by simp [E], one_mul] at e
  rw [← e, mul_right_comm, cancelE, one_mul]

private lemma homogeneous (x v : ℝ → ℂ) (a b : ℂ) (ha : a.re < 0) (hb : b.re < 0)
    (h : ∀ t, HasDerivAt x (v t) t ∧ HasDerivAt v ((a+b)*v t - a*b*x t) t) :
    Tendsto x atTop (𝓝 0) := by
  by_cases hab : a = b
  · subst b
    let B := v 0 - a*x 0
    have e := fixed (fun s : ℝ => E (-a) s * x s - B*s) (fun s => by
      convert ((dE (-a) s).mul (h s).1).sub ((hasDerivAt_id' s).ofReal_comp.const_mul B) using 1
      rw [Complex.ofReal_one]
      have m : v s - a*x s = B*E a s := mode x v a a h s
      linear_combination -E (-a) s * m - B * cancelE a s)
    have lim := ((decay ha).const_mul (x 0)).add ((polyDecay ha).const_mul B)
    rw [mul_zero, mul_zero, add_zero] at lim
    refine lim.congr fun t => ?_
    have et := e t
    rw [show E (-a) 0 = 1 by simp [E], one_mul, Complex.ofReal_zero, mul_zero, sub_zero] at et
    linear_combination -E a t * et + x t * cancelE a t
  · have h' : ∀ t, HasDerivAt x (v t) t ∧ HasDerivAt v ((b+a)*v t - b*a*x t) t := by
      simpa only [add_comm b a, mul_comm b a] using h
    have lim := (((decay ha).const_mul (v 0-b*x 0)).sub
      ((decay hb).const_mul (v 0-a*x 0))).div_const (a-b)
    rw [mul_zero, mul_zero, sub_zero, zero_div] at lim
    refine lim.congr fun t => ?_
    rw [← mode x v a b h t, ← mode x v b a h' t, div_eq_iff (sub_ne_zero.mpr hab)]
    ring

def R (c p w : ℝ) := 1 / √((p^2-w^2)^2 + 4*c^2*w^2)

def Sol (c p w : ℝ) (x : ℝ → ℝ) := ∃ v : ℝ → ℝ,
  ∀ t, HasDerivAt x (v t) t ∧ HasDerivAt v (cos (w*t) - 2*c*v t - p^2*x t) t

private lemma phase {c p w : ℝ} (hc : 0 < c) (hw : 0 < w) :
    ∃! d : ℝ, d ∈ Set.Ioo 0 π ∧ cos d = R c p w * (p^2-w^2) ∧ sin d = 2*c*w*R c p w := by
  let A := R c p w * (p^2-w^2)
  let B := 2*c*w*R c p w
  have hp : 0 < B := by unfold B R; positivity
  have h : A^2+B^2 = 1 := by
    unfold A B R
    rw [mul_pow, mul_pow (2*c*w), div_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have l : -1 < A := by nlinarith
  have r : A < 1 := by nlinarith
  have d : arccos A ∈ Set.Ioo 0 π := ⟨arccos_pos.mpr r, arccos_lt_pi.mpr l⟩
  have e := cos_arccos l.le r.le
  refine ⟨arccos A, ⟨d, e, ?_⟩, fun y hy => injOn_cos
    ⟨hy.1.1.le, hy.1.2.le⟩ ⟨d.1.le,d.2.le⟩ (hy.2.1.trans e.symm)⟩
  rw [sin_arccos, show 1 - A^2 = B^2 by linarith, sqrt_sq hp.le]

private lemma turn (k A : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (A * E k s).re) ((k*A)*E k t).re t := by
  have e : HasDerivAt (fun s : ℂ => A * Complex.exp (k*s)) ((k*A)*E k t) (t:ℂ) := by
    convert (((hasDerivAt_id' (t:ℂ)).const_mul k).cexp.const_mul A) using 1
    unfold E
    ring
  exact e.real_of_complex

private lemma forced {c p w d : ℝ} (hcos : cos d = R c p w * (p^2-w^2))
    (hsin : sin d = 2*c*w*R c p w) :
    Sol c p w (fun t => R c p w * cos (w*t-d)) := by
  let k := (w:ℂ)*I
  let A := (R c p w : ℂ) * Complex.exp (↑(-d)*I)
  have he : (k^2 + 2*c*k + (p:ℂ)^2)*A = 1 := by
    have e : ((p:ℂ)^2 - (w:ℂ)^2 + 2*c*w*I)*(R c p w:ℂ) = Complex.exp (d*I) := by
      rw [Complex.exp_ofReal_mul_I, hcos, hsin]
      push_cast
      ring
    have ek : k^2 + 2*c*k + (p:ℂ)^2 = (p:ℂ)^2 - (w:ℂ)^2 + 2*c*w*I := by
      unfold k
      rw [mul_pow, Complex.I_sq]
      ring
    rw [ek, show A = _ from rfl, ← mul_assoc, e, ← Complex.exp_add]
    simp
  have funEq : (fun t => R c p w * cos (w*t-d)) = (fun t : ℝ => (A*E k t).re) := by
    funext t
    unfold A E k
    rw [mul_assoc, ← Complex.exp_add, show (↑(-d):ℂ)*I + w*I*t = ↑(w*t-d)*I by push_cast; ring,
      Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  rw [funEq]
  refine ⟨fun t => ((k*A)*E k t).re, fun t => ⟨turn k A t, ?_⟩⟩
  have eq : k*(k*A)*E k t = E k t - (↑(2*c):ℂ)*(k*A*E k t) - (↑(p^2):ℂ)*(A*E k t) := by
    push_cast
    linear_combination E k t * he
  have et : (E k t).re = cos (w*t) := by
    unfold E k
    rw [show (w:ℂ)*I*t = ↑(w*t)*I by push_cast; ring, Complex.exp_ofReal_mul_I_re]
  have h := turn k (k*A) t
  rw [eq, Complex.sub_re, Complex.sub_re, et, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at h
  exact h

private lemma forget {c p w : ℝ} (hc : 0 < c) (hp : 0 < p) {x y : ℝ → ℝ}
    (hx : Sol c p w x) (hy : Sol c p w y) :
    Tendsto (fun t => x t - y t) atTop (𝓝 0) := by
  obtain ⟨v,hv⟩ := hx
  obtain ⟨z,hz⟩ := hy
  obtain ⟨a,b,ha,hb,hs,hm⟩ := roots hc hp
  have h := homogeneous (fun t => ↑(x t-y t)) (fun t => ↑(v t-z t)) a b ha hb (fun t => by
    refine ⟨((hv t).1.sub (hz t).1).ofReal_comp, ?_⟩
    convert ((hv t).2.sub (hz t).2).ofReal_comp using 1
    rw [hs, hm]
    push_cast
    ring)
  simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp h

private lemma smaller {c p x y : ℝ} (hc : 0 < c) (hx : 0 < x)
    (h : (x^2-(p^2-2*c^2))^2 < (y^2-(p^2-2*c^2))^2) :
    R c p y < R c p x := by
  unfold R
  apply one_div_lt_one_div_of_lt (by positivity)
  exact Real.sqrt_lt_sqrt (by positivity) (by linarith)

theorem certificate {c p w : ℝ} (hc : 0 < c) (hp : 0 < p) (hw : 0 < w) :
    (∃! d : ℝ, d ∈ Set.Ioo 0 π ∧ cos d = R c p w * (p^2-w^2) ∧ sin d = 2*c*w*R c p w) ∧
    (∀ d : ℝ, cos d = R c p w * (p^2-w^2) → sin d = 2*c*w*R c p w →
      Sol c p w (fun t => R c p w * cos (w*t-d)) ∧
      ∀ x, Sol c p w x → Tendsto (fun t => x t - R c p w * cos (w*t-d)) atTop (𝓝 0)) ∧
    (2*c^2 < p^2 →
      let q := √(p^2 - 2*c^2)
      0 < q ∧ R c p q = 1/(2*c*√(p^2-c^2)) ∧
        ∀ s : ℝ, 0 < s → s ≠ q → R c p s < R c p q) ∧
    (p^2 ≤ 2*c^2 → StrictAntiOn (R c p) (Set.Ioi 0)) := by
  refine ⟨phase hc hw, ?_, ?_, ?_⟩
  · intro d hd hs
    exact ⟨forced hd hs, fun _ hx => forget hc hp hx (forced hd hs)⟩
  · intro h q
    have hq : 0 < q := Real.sqrt_pos.mpr (by linarith)
    have hq2 : q^2 = p^2-2*c^2 := sq_sqrt (by linarith)
    refine ⟨hq, ?_, ?_⟩
    · unfold R
      rw [hq2, show (p^2-(p^2-2*c^2))^2+4*c^2*(p^2-2*c^2) = (2*c)^2*(p^2-c^2) by ring,
        Real.sqrt_mul (sq_nonneg _), sqrt_sq (by positivity)]
    · intro s hs hne
      apply smaller hc hq
      rw [hq2, sub_self, zero_pow (by decide : 2 ≠ 0)]
      exact sq_pos_of_ne_zero (by
        intro he
        apply hne
        nlinarith)
  · intro h x hx y _ hxy
    change 0 < x at hx
    apply smaller hc hx
    apply pow_lt_pow_left₀ (by nlinarith) (by nlinarith) (by decide)

end
end Arche.Lessons.Astra.AnaRates1.Damped
