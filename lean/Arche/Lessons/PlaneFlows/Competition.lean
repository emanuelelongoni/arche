import Arche.Lessons.PlaneFlows.Bendixson
import Arche.Lessons.PlaneFlows.PoincareBendixson
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-! Certificate of `x.ana.plane-flows.competition.solution`. The point `(x, y)` is `x + iy ∈ ℂ`. -/

open Set Filter Topology Metric Complex MeasureTheory
namespace Arche.Lessons.PlaneFlows.Competition
open Inside Bendixson

/-- The right side of the system. -/
noncomputable def f (a b : ℝ) (z : ℂ) : ℂ :=
  ⟨z.re * (1 - z.re - a * z.im), z.im * (1 - b * z.re - z.im)⟩

/-- The open quadrant. -/
def Q : Set ℂ := {z | 0 < z.re ∧ 0 < z.im}

variable {a b : ℝ}

lemma c_re : ContDiff ℝ 1 (fun z : ℂ => z.re) := reCLM.contDiff
lemma c_im : ContDiff ℝ 1 (fun z : ℂ => z.im) := imCLM.contDiff

lemma smooth : ContDiff ℝ 1 (f a b) := by
  have h1 := c_re
  have h2 := c_im
  have e : f a b = fun z => ((z.re * (1 - z.re - a * z.im) : ℝ) : ℂ) +
      ((z.im * (1 - b * z.re - z.im) : ℝ) : ℂ) * I := by
    funext z; exact mk_eq_add_mul_I _ _
  rw [e]
  have a' : ContDiff ℝ 1 fun z : ℂ => z.re * (1 - z.re - a * z.im) := by fun_prop
  have b' : ContDiff ℝ 1 fun z : ℂ => z.im * (1 - b * z.re - z.im) := by fun_prop
  exact (ofRealCLM.contDiff.comp a').add ((ofRealCLM.contDiff.comp b').mul contDiff_const)

lemma oQ : IsOpen Q :=
  ((isOpen_Ioi (a := (0:ℝ))).preimage continuous_re).inter
    ((isOpen_Ioi (a := (0:ℝ))).preimage continuous_im)

/-- The factor `1/(xy)`. -/
noncomputable def w (z : ℂ) : ℝ := 1 / (z.re * z.im)

lemma smooth_w : ContDiffOn ℝ 1 w Q := by
  have h1 := c_re
  have h2 := c_im
  exact contDiffOn_const.div (by fun_prop) fun z hz => (mul_pos hz.1 hz.2).ne'

/-- The divergence after multiplication with the factor. -/
lemma value {z : ℂ} (hz : z ∈ Q) : weighted w (f a b) z = -1 / z.im - 1 / z.re := by
  have dF := ((smooth_mul (smooth (a := a) (b := b)).contDiffOn smooth_w).contDiffAt
    (oQ.mem_nhds hz)).differentiableAt one_ne_zero
  have n1 := hz.1.ne'
  have n2 := hz.2.ne'
  have h1 : HasDerivAt (fun s : ℝ => (1 - (z.re + s) - a * z.im) / z.im) (-1 / z.im) 0 := by
    have := ((((hasDerivAt_id (0:ℝ)).const_add z.re).const_sub 1).sub_const (a * z.im)).div_const z.im
    exact this
  have h2 : HasDerivAt (fun s : ℝ => (1 - b * z.re - (z.im + s)) / z.re) (-1 / z.re) 0 := by
    have := (((hasDerivAt_id (0:ℝ)).const_add z.im).const_sub (1 - b * z.re)).div_const z.re
    exact this
  have e1 : ∀ᶠ s : ℝ in 𝓝 0, z.re + s ≠ 0 := by
    have : ContinuousAt (fun s : ℝ => z.re + s) 0 := by fun_prop
    exact this.eventually_ne (by simpa using n1)
  have e2 : ∀ᶠ s : ℝ in 𝓝 0, z.im + s ≠ 0 := by
    have : ContinuousAt (fun s : ℝ => z.im + s) 0 := by fun_prop
    exact this.eventually_ne (by simpa using n2)
  rw [weighted, divergence_eq dF (h1.congr_of_eventuallyEq ?_) (h2.congr_of_eventuallyEq ?_)]
  · ring
  · filter_upwards [e1] with s hs
    rw [re_ofReal_mul]
    simp only [w, f, add_re, add_im, ofReal_re, ofReal_im, add_zero]
    field_simp
  · filter_upwards [e2] with s hs
    rw [im_ofReal_mul]
    have r : (z + s * I).re = z.re := by simp
    have i : (z + s * I).im = z.im + s := by simp
    simp only [w, f, r, i]
    field_simp

/-- Step 1: there is no closed orbit in the open quadrant. -/
lemma no_orbit {γ : Set ℂ} (hγ : γ ⊆ Q) : ¬ ClosedOrbit (f a b) univ γ := by
  rintro ⟨x, hx, per, nc, rfl⟩
  have neg {z : ℂ} (hz : z ∈ Q) : weighted w (f a b) z < 0 := by
    rw [value hz, neg_div]
    have := one_div_pos.2 hz.1
    have := one_div_pos.2 hz.2
    linarith
  exact (bendixson.1 Q (f a b) w oQ smooth.contDiffOn smooth_w
    ⟨.inr fun z hz => (neg hz).le, fun O _ ⟨z, hz⟩ hO => ⟨z, hz, (neg (hO hz)).ne⟩⟩).2 examples.2.2 _
    ⟨x, hx.mono_set fun t _ => hγ (mem_range_self t), per, nc, rfl⟩

/-- A solution of the linear equation `g' = c g` is a positive multiple of its first value. -/
lemma linear {g c : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t) (hc : ContinuousOn c (Icc s t))
    (hg : ∀ u ∈ Icc s t, HasDerivWithinAt g (c u * g u) (Icc s t) u) :
    ∃ k > 0, g t = k * g s := by
  let G := IccExtend hst ((Icc s t).domRestrict c)
  have cG : Continuous G := (continuousOn_iff_continuous_domRestrict.1 hc).Icc_extend'
  have eG : EqOn G c (Icc s t) := fun u hu => IccExtend_of_mem _ _ hu
  let F := fun u => Real.exp (-∫ r in s..u, G r) * g u
  have dF (u) (hu : u ∈ Icc s t) : HasDerivWithinAt F 0 (Icc s t) u := by
    have i := (intervalIntegral.integral_hasDerivAt_right (cG.intervalIntegrable s u)
      (cG.stronglyMeasurableAtFilter _ _) cG.continuousAt).hasDerivWithinAt (s := Icc s t)
    refine (i.neg.exp.mul (hg u hu)).congr_deriv ?_
    rw [eG hu]; ring
  have h := constant_of_derivWithin_zero (fun u hu => (dF u hu).differentiableWithinAt)
    (fun u hu => (dF u (Ico_subset_Icc_self hu)).derivWithin
      (uniqueDiffOn_Icc (hu.1.trans_lt hu.2) u (Ico_subset_Icc_self hu))) t ⟨hst, le_rfl⟩
  simp only [F, intervalIntegral.integral_same, neg_zero, Real.exp_zero, one_mul] at h
  refine ⟨Real.exp (∫ r in s..t, G r), Real.exp_pos _, ?_⟩
  rw [← h, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

section Solution
variable {x : ℝ → ℂ} {J : Set ℝ}

lemma d_re (hx : IsSol (f a b) univ x J) {t : ℝ} (ht : t ∈ J) : HasDerivWithinAt (fun t => (x t).re)
    ((1 - (x t).re - a * (x t).im) * (x t).re) J t :=
  (reCLM.hasFDerivAt.comp_hasDerivWithinAt t (hx t ht).2).congr_deriv (by simp [f]; ring)

lemma d_im (hx : IsSol (f a b) univ x J) {t : ℝ} (ht : t ∈ J) : HasDerivWithinAt (fun t => (x t).im)
    ((1 - b * (x t).re - (x t).im) * (x t).im) J t :=
  (imCLM.hasFDerivAt.comp_hasDerivWithinAt t (hx t ht).2).congr_deriv (by simp [f]; ring)

/-- The axes are not reached and not left. -/
lemma axes {s t : ℝ} (hst : s ≤ t) (hx : IsSol (f a b) univ x (Icc s t)) :
    (∃ k > 0, (x t).re = k * (x s).re) ∧ ∃ k > 0, (x t).im = k * (x s).im := by
  have c1 : ContinuousOn (fun t => (x t).re) (Icc s t) := continuous_re.comp_continuousOn hx.continuousOn
  have c2 : ContinuousOn (fun t => (x t).im) (Icc s t) := continuous_im.comp_continuousOn hx.continuousOn
  exact ⟨linear (g := fun t => (x t).re) hst (by fun_prop) fun u hu => d_re hx hu,
    linear (g := fun t => (x t).im) hst (by fun_prop) fun u hu => d_im hx hu⟩

/-- The box that contains the solution. -/
def box (z : ℂ) : Set ℂ := Icc 0 (max 1 z.re) ×ℂ Icc 0 (max 1 z.im)

lemma box_compact (z : ℂ) : IsCompact (box z) := isCompact_Icc.reProdIm isCompact_Icc

/-- Step 2: the solution stays in the quadrant and in the box. -/
lemma stay (ha : 0 < a) (hb : 0 < b) {T : ℝ} (hx : IsSol (f a b) univ x (Icc 0 T))
    (h0 : x 0 ∈ Q) : ∀ t ∈ Icc 0 T, x t ∈ Q ∧ x t ∈ box (x 0) := by
  have pos : ∀ t ∈ Icc 0 T, x t ∈ Q := fun t ht => by
    obtain ⟨⟨k, hk, e⟩, l, hl, e'⟩ := axes ht.1 (hx.mono (Icc_subset_Icc le_rfl ht.2))
    exact ⟨by rw [e]; exact mul_pos hk h0.1, by rw [e']; exact mul_pos hl h0.2⟩
  intro t ht
  refine ⟨pos t ht, ⟨(pos t ht).1.le, ?_⟩, (pos t ht).2.le, ?_⟩
  · refine Shared.barrier (fun t ht => d_re hx ht) (le_max_right _ _) (fun t ht e => ?_) t ht
    have h1 : 1 ≤ (x t).re := by rw [e]; exact le_max_left _ _
    have := mul_pos ha (pos t ht).2
    exact mul_neg_of_neg_of_pos (by linarith) (pos t ht).1
  · refine Shared.barrier (fun t ht => d_im hx ht) (le_max_right _ _) (fun t ht e => ?_) t ht
    have h1 : 1 ≤ (x t).im := by rw [e]; exact le_max_left _ _
    have := mul_pos hb (pos t ht).1
    exact mul_neg_of_neg_of_pos (by linarith) (pos t ht).2

/-- A periodic solution that meets an axis stays on it, and it meets an equilibrium. -/
lemma on_axis (hx : IsSol (f a b) univ x univ) {P : ℝ} (hP : 0 < P) (per : ∀ t, x (t + P) = x t)
    {s : ℝ} (h : (x s).re = 0 ∨ (x s).im = 0) : ∃ t, f a b (x t) = 0 := by
  have later (t : ℝ) : ∃ u, s ≤ u ∧ x u = x t := by
    obtain ⟨u, hu, e⟩ := Function.Periodic.exists_mem_Ico (f := x) per hP t s
    exact ⟨u, hu.1, e.symm⟩
  have back : x P = x 0 := by rw [← per 0, zero_add]
  have dr (t : ℝ) := (d_re hx (mem_univ t)).hasDerivAt univ_mem
  have di (t : ℝ) := (d_im hx (mem_univ t)).hasDerivAt univ_mem
  rcases h with h | h
  · have all (t) : (x t).re = 0 := by
      obtain ⟨u, hu, e⟩ := later t
      obtain ⟨⟨k, -, e'⟩, -⟩ := axes hu (hx.mono (subset_univ _))
      rw [← e, e', h, mul_zero]
    -- on the axis the solution would be monotone
    obtain ⟨t, -, ht⟩ := exists_hasDerivAt_eq_zero hP
      (fun t _ => (di t).continuousAt.continuousWithinAt) (by simp only [back]) fun t _ => di t
    exact ⟨t, Complex.ext (by simp [f, all t]) (by simp only [f, zero_im]; linarith)⟩
  · have all (t) : (x t).im = 0 := by
      obtain ⟨u, hu, e⟩ := later t
      obtain ⟨-, k, -, e'⟩ := axes hu (hx.mono (subset_univ _))
      rw [← e, e', h, mul_zero]
    obtain ⟨t, -, ht⟩ := exists_hasDerivAt_eq_zero hP
      (fun t _ => (dr t).continuousAt.continuousWithinAt) (by simp only [back]) fun t _ => dr t
    exact ⟨t, Complex.ext (by simp only [f, zero_re]; linarith) (by simp [f, all t])⟩

end Solution

/-- `x.ana.plane-flows.competition.solution`: parts (a) and (b). -/
theorem competition {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∀ γ : Set ℂ, γ ⊆ {z : ℂ | 0 < z.re ∧ 0 < z.im} → ¬ ClosedOrbit (f a b) univ γ) ∧
    ((∀ y : ℂ, 0 < y.re → 0 < y.im → ∃ x, IsSol (f a b) univ x (Ici 0) ∧ x 0 = y) ∧
      ∀ x, IsSol (f a b) univ x (Ici 0) → 0 < (x 0).re → 0 < (x 0).im →
        (∀ t, 0 ≤ t → 0 < (x t).re ∧ 0 < (x t).im) ∧ ∃ p ∈ omega x, Equilibrium (f a b) univ p) := by
  refine ⟨fun γ hγ => no_orbit hγ, fun y h1 h2 => ?_, fun x hx h1 h2 => ?_⟩
  · obtain ⟨x, hx, h0, -⟩ := exists_forward isOpen_univ smooth.contDiffOn (box_compact y)
      (subset_univ _) (y := y) ⟨⟨h1.le, le_max_right _ _⟩, h2.le, le_max_right _ _⟩
      fun T _ x hx h0 t ht => by
        have := (stay ha hb hx (by rw [h0]; exact ⟨h1, h2⟩) t ht).2
        rwa [h0] at this
    exact ⟨x, hx, h0⟩
  · have st (t) (ht : 0 ≤ t) := stay ha hb (hx.mono Icc_subset_Ici_self) ⟨h1, h2⟩ t ⟨ht, le_rfl⟩
    refine ⟨fun t ht => (st t ht).1, ?_⟩
    -- Step 3
    by_contra! hn
    have co := (PoincareBendixson.poincareBendixson isOpen_univ smooth.contDiffOn).1 x _ hx
      (box_compact (x 0)) (subset_univ _) (fun t ht => (st t ht).2) hn
    have sub := LimitSets.subset (box_compact (x 0)).isClosed fun t ht => (st t ht).2
    refine no_orbit ?_ co
    obtain ⟨z, hz, ⟨P, hP, per⟩, -, e⟩ := co
    intro w hw
    have hwb := sub hw
    by_contra hq
    have h0 : w.re = 0 ∨ w.im = 0 := by
      by_contra! hne
      exact hq ⟨lt_of_le_of_ne hwb.1.1 (Ne.symm hne.1), lt_of_le_of_ne hwb.2.1 (Ne.symm hne.2)⟩
    rw [e] at hw
    obtain ⟨s, rfl⟩ := hw
    obtain ⟨t, ht⟩ := on_axis hz hP per h0
    exact hn (z t) (by rw [e]; exact mem_range_self t) ⟨trivial, ht⟩

end Arche.Lessons.PlaneFlows.Competition
