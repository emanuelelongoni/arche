import Mathlib
open Set MeasureTheory intervalIntegral Real
noncomputable section
namespace Arche.Lessons.Variations.Chain

/-- A chain of length `l` from (0,0) to (b,h): positions `x`, `y` with the continuous
velocities `u`, `v`, where the parameter is the length. -/
structure Hangs (l b h : ℝ) (x y u v : ℝ → ℝ) : Prop where
  cu : ContinuousOn u (Icc 0 l)
  cv : ContinuousOn v (Icc 0 l)
  dx : ∀ s ∈ Icc 0 l, HasDerivWithinAt x (u s) (Icc 0 l) s
  dy : ∀ s ∈ Icc 0 l, HasDerivWithinAt y (v s) (Icc 0 l) s
  unit : ∀ s ∈ Icc 0 l, u s ^ 2 + v s ^ 2 = 1
  x0 : x 0 = 0
  y0 : y 0 = 0
  x1 : x l = b
  y1 : y l = h

def energy (l : ℝ) (y : ℝ → ℝ) := ∫ s in (0 : ℝ)..l, y s

variable {l b h lam mu : ℝ} {x y u v X Y U V : ℝ → ℝ}

lemma total {f g : ℝ → ℝ} (hl : 0 ≤ l) (cg : ContinuousOn g (Icc 0 l))
    (d : ∀ s ∈ Icc 0 l, HasDerivWithinAt f (g s) (Icc 0 l) s) :
    ∫ s in (0 : ℝ)..l, g s = f l - f 0 :=
  integral_eq_sub_of_hasDerivAt_of_le hl (fun s hs => (d s hs).continuousWithinAt)
    (fun s hs => (d s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
    (cg.intervalIntegrable_of_Icc hl)

/-- The idea: ∫ y = l h - ∫ s y'. -/
lemma parts (hl : 0 ≤ l) (H : Hangs l b h x y u v) :
    energy l y = l * h - ∫ s in (0 : ℝ)..l, s * v s := by
  have cy : ContinuousOn y (Icc 0 l) := fun s hs => (H.dy s hs).continuousWithinAt
  have c : ContinuousOn (fun s => s * v s) (Icc 0 l) := continuousOn_id.mul H.cv
  have t := total (f := fun s => s * y s) (g := fun s => y s + s * v s) hl (cy.add c)
    (fun s hs => by simpa using! (hasDerivWithinAt_id s _).mul (H.dy s hs))
  rw [intervalIntegral.integral_add (cy.intervalIntegrable_of_Icc hl)
    (c.intervalIntegrable_of_Icc hl), H.y1] at t
  unfold energy
  linarith

/-- With the multipliers for the two ends. -/
lemma multipliers (hl : 0 ≤ l) (H : Hangs l b h x y u v) (lam mu : ℝ) :
    (∫ s in (0 : ℝ)..l, s * v s) + lam * b + mu * h =
      ∫ s in (0 : ℝ)..l, (lam * u s + (s + mu) * v s) := by
  have iu := H.cu.intervalIntegrable_of_Icc (μ := volume) hl
  have iv := H.cv.intervalIntegrable_of_Icc (μ := volume) hl
  have iw : IntervalIntegrable (fun s => s * v s) volume 0 l :=
    (continuousOn_id.mul H.cv).intervalIntegrable_of_Icc hl
  have eu := total hl H.cu H.dx
  have ev := total hl H.cv H.dy
  rw [H.x1, H.x0, sub_zero] at eu
  rw [H.y1, H.y0, sub_zero] at ev
  have e : (fun s => lam * u s + (s + mu) * v s) =
      fun s => (lam * u s + mu * v s) + s * v s := by funext s; ring
  rw [e, intervalIntegral.integral_add ((iu.const_mul lam).add (iv.const_mul mu)) iw,
    intervalIntegral.integral_add (iu.const_mul lam) (iv.const_mul mu),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, eu, ev]
  ring

/-- Cauchy and Schwarz for a unit vector, with the case of equality. -/
lemma cauchySchwarz {p q u v : ℝ} (hp : 0 < p) (hu : u ^ 2 + v ^ 2 = 1) :
    p * u + q * v ≤ √(p ^ 2 + q ^ 2) ∧
    (p * u + q * v = √(p ^ 2 + q ^ 2) →
      u = p / √(p ^ 2 + q ^ 2) ∧ v = q / √(p ^ 2 + q ^ 2)) := by
  have lagrange : (p * u + q * v) ^ 2 + (p * v - q * u) ^ 2 = p ^ 2 + q ^ 2 := by
    linear_combination (p ^ 2 + q ^ 2) * hu
  have pos : 0 < √(p ^ 2 + q ^ 2) := sqrt_pos.mpr (by positivity)
  refine ⟨le_sqrt_of_sq_le (by nlinarith [sq_nonneg (p * v - q * u)]), fun e => ?_⟩
  have sq := sq_sqrt (show 0 ≤ p ^ 2 + q ^ 2 by positivity)
  rw [← e] at sq
  have par : p * v - q * u = 0 := by
    apply pow_eq_zero_iff two_ne_zero |>.mp
    linarith
  constructor
  · rw [eq_div_iff pos.ne', ← e]
    linear_combination p * hu - v * par
  · rw [eq_div_iff pos.ne', ← e]
    linear_combination q * hu + u * par

/-- Step 1. The curve whose links all have the direction of (λ, s+μ) has less energy than
every other permitted curve. -/
lemma best (hl : 0 < l) (hlam : 0 < lam) (H : Hangs l b h x y u v)
    (direction : ∀ s ∈ Icc 0 l, u s = lam / √(lam ^ 2 + (s + mu) ^ 2) ∧
      v s = (s + mu) / √(lam ^ 2 + (s + mu) ^ 2)) (K : Hangs l b h X Y U V) :
    energy l y ≤ energy l Y ∧
    (energy l Y ≤ energy l y → EqOn X x (Icc 0 l) ∧ EqOn Y y (Icc 0 l)) := by
  let R := fun s : ℝ => √(lam ^ 2 + (s + mu) ^ 2)
  have cR : Continuous R := by unfold R; fun_prop
  have bound {x y u v : ℝ → ℝ} (G : Hangs l b h x y u v) :
      ContinuousOn (fun s => lam * u s + (s + mu) * v s) (Icc 0 l) :=
    (continuousOn_const.mul G.cu).add ((by fun_prop : ContinuousOn (fun s => s + mu) _).mul G.cv)
  have attained : ∫ s in (0 : ℝ)..l, (lam * u s + (s + mu) * v s) = ∫ s in (0 : ℝ)..l, R s := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hl.le]
    intro s hs
    have pos : 0 < lam ^ 2 + (s + mu) ^ 2 := by positivity
    dsimp only [R]
    rw [(direction s hs).1, (direction s hs).2]
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff (sqrt_pos.mpr pos).ne',
      mul_self_sqrt pos.le]
    ring
  have m1 := multipliers hl.le H lam mu
  have m2 := multipliers hl.le K lam mu
  have p1 := parts hl.le H
  have p2 := parts hl.le K
  have pointwise (s) (hs : s ∈ Icc 0 l) : lam * U s + (s + mu) * V s ≤ R s :=
    (cauchySchwarz hlam (K.unit s hs)).1
  have le := integral_mono_on (μ := volume) hl.le ((bound K).intervalIntegrable_of_Icc hl.le)
    (cR.intervalIntegrable 0 l) pointwise
  refine ⟨by linarith, fun ge => ?_⟩
  have links (s) (hs : s ∈ Icc 0 l) : U s = u s ∧ V s = v s := by
    have e : lam * U s + (s + mu) * V s = R s := by
      by_contra ne
      have lt := integral_lt_integral_of_continuousOn_of_le_of_exists_lt hl (bound K)
        cR.continuousOn (fun s hs => pointwise s (Ioc_subset_Icc_self hs))
        ⟨s, hs, (pointwise s hs).lt_of_ne ne⟩
      linarith
    obtain ⟨e1, e2⟩ := (cauchySchwarz hlam (K.unit s hs)).2 e
    rw [e1, e2, (direction s hs).1, (direction s hs).2]
    exact ⟨rfl, rfl⟩
  have same {f g d e : ℝ → ℝ} (df : ∀ s ∈ Icc 0 l, HasDerivWithinAt f (d s) (Icc 0 l) s)
      (dg : ∀ s ∈ Icc 0 l, HasDerivWithinAt g (e s) (Icc 0 l) s)
      (de : ∀ s ∈ Icc 0 l, d s = e s) (h0 : f 0 = g 0) : EqOn f g (Icc 0 l) := by
    apply eq_of_has_deriv_right_eq (f' := e)
    · intro s hs
      rw [← de s (Ico_subset_Icc_self hs)]
      exact (df s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
    · exact fun s hs => (dg s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs)
    · exact fun s hs => (df s hs).continuousWithinAt
    · exact fun s hs => (dg s hs).continuousWithinAt
    · exact h0
  exact ⟨same K.dx H.dx (fun s hs => (links s hs).1) (by rw [K.x0, H.x0]),
    same K.dy H.dy (fun s hs => (links s hs).2) (by rw [K.y0, H.y0])⟩

/-- Step 2. The substitution s + μ = λ sinh w. -/
def angle (lam mu s : ℝ) := arsinh ((s + mu) / lam)
def curveX (lam mu s : ℝ) := lam * angle lam mu s - lam * angle lam mu 0
def curveY (lam mu s : ℝ) := lam * cosh (angle lam mu s) - lam * cosh (angle lam mu 0)

lemma root (hlam : 0 < lam) (s : ℝ) :
    lam * cosh (angle lam mu s) = √(lam ^ 2 + (s + mu) ^ 2) := by
  unfold angle
  rw [cosh_arsinh, show lam ^ 2 + (s + mu) ^ 2 = lam ^ 2 * (1 + ((s + mu) / lam) ^ 2) by
    field_simp, sqrt_mul (sq_nonneg _), sqrt_sq hlam.le]

lemma dangle (hlam : 0 < lam) (s : ℝ) :
    HasDerivAt (angle lam mu) (1 / √(lam ^ 2 + (s + mu) ^ 2)) s := by
  have d := (((hasDerivAt_id' s).add_const mu).div_const lam).arsinh
  refine d.congr_deriv ?_
  rw [← root hlam]
  unfold angle
  rw [cosh_arsinh, smul_eq_mul]
  field_simp

lemma slopes (hlam : 0 < lam) (s : ℝ) :
    HasDerivAt (curveX lam mu) (lam / √(lam ^ 2 + (s + mu) ^ 2)) s ∧
    HasDerivAt (curveY lam mu) ((s + mu) / √(lam ^ 2 + (s + mu) ^ 2)) s := by
  have d := dangle (mu := mu) hlam s
  constructor
  · exact ((d.const_mul lam).sub_const (lam * angle lam mu 0)).congr_deriv (by ring)
  · refine ((d.cosh.const_mul lam).sub_const (lam * cosh (angle lam mu 0))).congr_deriv ?_
    unfold angle
    rw [sinh_arsinh]
    field_simp

/-- Step 3. The function λ ↦ 2λ sinh(b/2λ) takes each value above b exactly once. -/
lemma sinhQuotient {s t : ℝ} (hs : 0 < s) (st : s < t) : sinh s / s < sinh t / t := by
  let f := fun r => r * cosh r - sinh r
  have df (r : ℝ) : HasDerivAt f (r * sinh r) r := by
    convert ((hasDerivAt_id' r).mul (hasDerivAt_cosh r)).sub (hasDerivAt_sinh r) using 1
    ring
  have mono : StrictMonoOn f (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun r _ => (df r).continuousAt.continuousWithinAt)
    intro r hr
    rw [interior_Ici] at hr
    rw [(df r).deriv]
    exact mul_pos hr (sinh_pos_iff.mpr hr)
  have dq (r : ℝ) (hr : 0 < r) : HasDerivAt (fun r => sinh r / r) (f r / r ^ 2) r := by
    convert (hasDerivAt_sinh r).div (hasDerivAt_id' r) hr.ne' using 1
    unfold f
    ring
  have inc : StrictMonoOn (fun r => sinh r / r) (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun r hr => (dq r hr).continuousAt.continuousWithinAt)
    intro r hr
    rw [interior_Ioi] at hr
    rw [(dq r hr).deriv]
    have p := mono self_mem_Ici (mem_Ici.mpr (le_of_lt hr)) hr
    simp only [f, zero_mul, sinh_zero, sub_zero] at p
    exact div_pos p (pow_pos hr 2)
  exact inc hs (hs.trans st) st

lemma parameter {c : ℝ} (hb : 0 < b) (hc : b < c) :
    ∃! lam : ℝ, 0 < lam ∧ 2 * lam * sinh (b / (2 * lam)) = c := by
  -- the values near ∞ and near 0
  have dq : Filter.Tendsto (fun r => sinh r / r) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    have := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_sinh 0)
    rw [cosh_zero] at this
    refine (this.mono_left (nhdsWithin_mono 0 (fun r hr => ne_of_gt hr))).congr ?_
    intro r
    simp [slope_def_field]
  obtain ⟨p, hp, p0⟩ := ((dq.eventually (gt_mem_nhds (show 1 < c / b from
    (one_lt_div hb).mpr hc))).and self_mem_nhdsWithin).exists
  have p0' : 0 < p := p0
  -- sinh t / t ≥ t/4 is large
  have big (t : ℝ) (ht : 0 < t) : t / 4 ≤ sinh t / t := by
    rw [div_le_div_iff₀ four_pos ht]
    have e : 1 + t + t ^ 2 / 2 ≤ exp t := quadratic_le_exp_of_nonneg ht.le
    have e' : exp (-t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    rw [sinh_eq]
    nlinarith
  let t := max p (4 * c / b)
  have t0 : 0 < t := lt_max_of_lt_left p0'
  have ivt := intermediate_value_Icc (f := fun r => sinh r / r) (show p ≤ t from le_max_left _ _)
    (fun r hr => ((continuous_sinh.continuousAt).div continuousAt_id
      (p0'.trans_le hr.1).ne').continuousWithinAt)
  obtain ⟨d, hd, ed⟩ := ivt (show c / b ∈ Icc _ _ from ⟨hp.le, by
    refine le_trans ?_ (big t t0)
    rw [le_div_iff₀ four_pos]
    exact le_trans (le_of_eq (by ring)) (le_max_right _ _)⟩)
  have d0 : 0 < d := p0'.trans_le hd.1
  have link (lam : ℝ) (hl : 0 < lam) : 2 * lam * sinh (b / (2 * lam)) =
      b * (sinh (b / (2 * lam)) / (b / (2 * lam))) := by field_simp
  refine ⟨b / (2 * d), ⟨by positivity, ?_⟩, ?_⟩
  · rw [link _ (by positivity), show b / (2 * (b / (2 * d))) = d by field_simp]
    dsimp only at ed
    rw [ed]
    field_simp
  · rintro m ⟨m0, hm⟩
    rw [link m m0, mul_comm, ← eq_div_iff hb.ne', ← ed] at hm
    have q0 : 0 < b / (2 * m) := by positivity
    have e : b / (2 * m) = d := by
      rcases lt_trichotomy (b / (2 * m)) d with a | a | a
      · exact absurd hm (sinhQuotient q0 a).ne
      · exact a
      · exact absurd hm (sinhQuotient d0 a).ne'
    rw [← e]
    field_simp

/-- The conditions for the length and the height: with λ as above and tanh c = h/l the
interval from c - d to c + d gives both ends. -/
lemma constants (hl : 0 < l) (hlam : 0 < lam) (short : h ^ 2 < l ^ 2)
    (e : 2 * lam * sinh (b / (2 * lam)) = √(l ^ 2 - h ^ 2)) :
    ∃ mu, angle lam mu l - angle lam mu 0 = b / lam ∧
      lam * cosh (angle lam mu l) - lam * cosh (angle lam mu 0) = h := by
  let r := √(l ^ 2 - h ^ 2)
  let d := b / (2 * lam)
  have r0 : 0 < r := sqrt_pos.mpr (by linarith)
  have r2 : r ^ 2 = l ^ 2 - h ^ 2 := sq_sqrt (by linarith)
  let c := arsinh (h / r)
  have sc : r * sinh c = h := by unfold c; rw [sinh_arsinh]; field_simp
  have cc : r * cosh c = l := by
    unfold c
    rw [cosh_arsinh, show 1 + (h / r) ^ 2 = (l / r) ^ 2 by field_simp; linarith,
      sqrt_sq (by positivity)]
    field_simp
  have er : 2 * lam * sinh d = r := e
  have w0 : angle lam (lam * sinh (c - d)) 0 = c - d := by
    unfold angle
    rw [zero_add, mul_div_cancel_left₀ _ hlam.ne', arsinh_sinh]
  have w1 : angle lam (lam * sinh (c - d)) l = c + d := by
    unfold angle
    rw [show (l + lam * sinh (c - d)) / lam = sinh (c + d) by
      rw [div_eq_iff hlam.ne', ← cc, ← er, sinh_sub, sinh_add]; ring, arsinh_sinh]
  refine ⟨lam * sinh (c - d), ?_, ?_⟩
  · rw [w0, w1]
    unfold d
    field_simp
    ring
  · rw [w0, w1, ← sc, ← er, cosh_sub, cosh_add]
    ring

/-- ana.variations.chain.proof. The number λ is unique, and with it one curve, an arc of the
hyperbolic cosine over [0,b], has less energy than every other permitted curve. -/
theorem chain (hb : 0 < b) (hl : 0 < l) (short : b ^ 2 + h ^ 2 < l ^ 2) :
    (∃! lam : ℝ, 0 < lam ∧ 2 * lam * sinh (b / (2 * lam)) = √(l ^ 2 - h ^ 2)) ∧
    ∀ lam : ℝ, 0 < lam → 2 * lam * sinh (b / (2 * lam)) = √(l ^ 2 - h ^ 2) →
    ∃ x y u v : ℝ → ℝ, Hangs l b h x y u v ∧
      (∃ x₀ y₀, ∀ s ∈ Icc 0 l, y s = lam * cosh ((x s - x₀) / lam) + y₀) ∧
      StrictMonoOn x (Icc 0 l) ∧ x '' Icc 0 l = Icc 0 b ∧
      (∀ X Y U V : ℝ → ℝ, Hangs l b h X Y U V → energy l y ≤ energy l Y) ∧
      ∀ X Y U V : ℝ → ℝ, Hangs l b h X Y U V →
        (∀ X' Y' U' V' : ℝ → ℝ, Hangs l b h X' Y' U' V' → energy l Y ≤ energy l Y') →
        EqOn X x (Icc 0 l) ∧ EqOn Y y (Icc 0 l) := by
  refine ⟨parameter hb (lt_sqrt_of_sq_lt (by linarith)), ?_⟩
  intro lam hlam e
  obtain ⟨mu, ex, ey⟩ := constants hl hlam (by nlinarith) e
  have pos (s : ℝ) : 0 < √(lam ^ 2 + (s + mu) ^ 2) := sqrt_pos.mpr (by positivity)
  have cr : Continuous fun s => √(lam ^ 2 + (s + mu) ^ 2) := by fun_prop
  have H : Hangs l b h (curveX lam mu) (curveY lam mu)
      (fun s => lam / √(lam ^ 2 + (s + mu) ^ 2))
      (fun s => (s + mu) / √(lam ^ 2 + (s + mu) ^ 2)) := by
    refine ⟨(continuous_const.div cr fun s => (pos s).ne').continuousOn,
      ((by fun_prop : Continuous fun s : ℝ => s + mu).div cr fun s => (pos s).ne').continuousOn,
      fun s _ => (slopes hlam s).1.hasDerivWithinAt, fun s _ => (slopes hlam s).2.hasDerivWithinAt,
      fun s _ => ?_, by simp [curveX], by simp [curveY], ?_, ey⟩
    · have q : (0 : ℝ) < lam ^ 2 + (s + mu) ^ 2 := by positivity
      rw [div_pow, div_pow, sq_sqrt q.le, ← add_div, div_self q.ne']
    · unfold curveX
      rw [← mul_sub, ex]
      field_simp
  have mono : StrictMono (curveX lam mu) := strictMono_of_deriv_pos fun s => by
    rw [(slopes hlam s).1.deriv]; exact div_pos hlam (pos s)
  have opt := fun {X Y U V : ℝ → ℝ} (K : Hangs l b h X Y U V) =>
    best hl hlam H (fun s _ => ⟨rfl, rfl⟩) K
  refine ⟨_, _, _, _, H, ⟨-(lam * angle lam mu 0), -(lam * cosh (angle lam mu 0)), ?_⟩,
    mono.strictMonoOn _, ?_, fun X Y U V K => (opt K).1, fun X Y U V K least =>
      (opt K).2 (least _ _ _ _ H)⟩
  · intro s _
    have w : (curveX lam mu s - -(lam * angle lam mu 0)) / lam = angle lam mu s := by
      unfold curveX; field_simp; ring
    rw [w]
    unfold curveY
    ring
  · have c : Continuous (curveX lam mu) :=
      continuous_iff_continuousAt.mpr fun s => (slopes hlam s).1.continuousAt
    rw [c.image_Icc_of_strictMono mono, H.x0, H.x1]

end Arche.Lessons.Variations.Chain
