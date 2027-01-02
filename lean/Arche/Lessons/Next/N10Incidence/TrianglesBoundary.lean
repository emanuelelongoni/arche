import Arche.Lessons.Next.N10Incidence.SharedA
import Mathlib.Analysis.LocallyConvex.Separation

/-! The points of a finite set on the boundary of its convex hull, for `Triangles`: supporting
lines, and the next point on the boundary. -/

namespace Arche.Lessons.Next.N10Incidence.TrianglesBoundary

open Set Filter Topology SharedA

variable {S : Finset ℂ}

lemma exists_off (hS : ¬ Collinear ℝ (S : Set ℂ)) {a b : ℂ} (hab : a ≠ b) :
    ∃ x ∈ S, ori a b x ≠ 0 := by
  by_contra! h
  exact hS (collinear_of hab h)

/-- `S` contains a triangle. -/
lemma exists_tri (hS : ¬ Collinear ℝ (S : Set ℂ)) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, 0 < ori a b c := by
  have h2 : ∃ a ∈ S, ∃ b ∈ S, a ≠ b := by
    by_contra! h
    rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact hS (by simpa using collinear_empty ℝ ℂ)
    · exact hS ((collinear_singleton ℝ a).subset fun b hb => (h a ha b hb).symm)
  obtain ⟨a, ha, b, hb, hab⟩ := h2
  obtain ⟨c, hc, h⟩ := exists_off hS hab
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨b, hb, a, ha, c, hc, by rw [ori_swap]; linarith⟩
  · exact ⟨a, ha, b, hb, c, hc, h⟩

lemma int_nonempty (hS : ¬ Collinear ℝ (S : Set ℂ)) : (interior (hull S)).Nonempty := by
  obtain ⟨a, ha, b, hb, c, hc, h⟩ := exists_tri hS
  have h1 : ∀ x y : ℂ, ori x y ((1 / 3 : ℝ) • (a + b + c)) =
      (ori x y a + ori x y b + ori x y c) / 3 := by intro x y; coords; ring
  refine ⟨(1 / 3 : ℝ) • (a + b + c), interior_mono (convexHull_mono ?_)
    (mem_int (a := a) (b := b) (c := c) ?_ ?_ ?_)⟩
  · rintro x (rfl | rfl | rfl) <;> assumption
  · rw [h1]; simp; linarith
  · rw [h1]; simp [ori_cyc]; linarith
  · rw [h1]; simp [ori_cyc']; linarith

lemma closure_int (hS : ¬ Collinear ℝ (S : Set ℂ)) : closure (interior (hull S)) = hull S := by
  rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior (int_nonempty hS)]
  exact (hull_closed S).closure_eq

/-- A line through a point that is not an inner point, with `S` on one side. -/
lemma support (hS : ¬ Collinear ℝ (S : Set ℂ)) {M : ℂ} (hM : M ∉ interior (hull S)) :
    ∃ w : ℂ, w ≠ 0 ∧ ∀ x ∈ hull S, 0 ≤ cr w (x - M) := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point
    ((convex_convexHull ℝ (S : Set ℂ)).interior) isOpen_interior hM
  have hle : ∀ x ∈ hull S, f x ≤ f M := by
    intro x hx
    rw [← closure_int hS] at hx
    exact closure_minimal (t := {x | f x ≤ f M}) (fun y hy => (hf y hy).le)
      (isClosed_le f.continuous continuous_const) hx
  have hfz : ∀ z : ℂ, f z = z.re * f 1 + z.im * f Complex.I := by
    intro z
    have : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [this]
    rw [map_add, map_smul, map_smul]; simp
  refine ⟨⟨-f Complex.I, f 1⟩, ?_, ?_⟩
  · intro h0
    have h1 := congrArg Complex.re h0
    have h2 := congrArg Complex.im h0
    simp at h1 h2
    obtain ⟨y, hy⟩ := int_nonempty hS
    have := hf y hy
    rw [hfz y, hfz M, h1, h2] at this
    simp at this
  · intro x hx
    have := hle x hx
    rw [hfz x, hfz M] at this
    simp only [cr, Complex.sub_re, Complex.sub_im]
    linarith

/-- Turn a supporting ray until it meets `S`; `σ` is the sense of the turn. -/
lemma turn_ray (hS : ¬ Collinear ℝ (S : Set ℂ)) {p w : ℂ} (hw : w ≠ 0) {σ : ℝ} (hσ : σ ≠ 0)
    (h : ∀ x ∈ S, 0 ≤ σ * cr w (x - p)) :
    ∃ u ∈ S, u ≠ p ∧ ∀ x ∈ S, 0 ≤ σ * cr (u - p) (x - p) := by
  by_cases h0 : ∃ x ∈ S, ∃ t : ℝ, 0 < t ∧ x - p = t • w
  · obtain ⟨u, hu, t, ht, hut⟩ := h0
    refine ⟨u, hu, ?_, fun x hx => ?_⟩
    · rintro rfl
      rw [sub_self] at hut
      exact (smul_ne_zero ht.ne' hw) hut.symm
    · have : cr (u - p) (x - p) = t * cr w (x - p) := by rw [hut]; simp [cr]; ring
      rw [this]
      nlinarith [mul_nonneg ht.le (h x hx)]
  · push Not at h0
    set A := S.filter (fun x => cr w (x - p) ≠ 0) with hA
    have hAn : A.Nonempty := by
      obtain ⟨x, hx, hne⟩ := exists_off hS (a := p) (b := p + w) (by simpa using hw)
      exact ⟨x, by simp [hA, hx]; simpa [ori] using hne⟩
    let dt : ℂ → ℝ := fun x => w.re * (x - p).re + w.im * (x - p).im
    obtain ⟨u, huA, hmax⟩ := A.exists_max_image (fun x => dt x / (σ * cr w (x - p))) hAn
    obtain ⟨hu, hune⟩ := Finset.mem_filter.1 huA
    have hup : 0 < σ * cr w (u - p) := lt_of_le_of_ne (h u hu) (mul_ne_zero hσ hune).symm
    have hW : 0 < w.re ^ 2 + w.im ^ 2 := by
      have := cr_I_pos hw
      simp [cr] at this; nlinarith
    refine ⟨u, hu, ?_, fun x hx => ?_⟩
    · rintro rfl; simp [cr] at hune
    · have key : (σ * cr (u - p) (x - p)) * (w.re ^ 2 + w.im ^ 2) =
          dt u * (σ * cr w (x - p)) - dt x * (σ * cr w (u - p)) := by
        simp only [dt, cr]; ring
      by_cases hx0 : cr w (x - p) = 0
      · obtain ⟨t, ht⟩ := exists_smul hw hx0
        have ht0 : t ≤ 0 := not_lt.1 fun h => h0 x hx t h ht
        have : cr (u - p) (x - p) = -t * cr w (u - p) := by rw [ht]; simp [cr]; ring
        rw [this]
        nlinarith [mul_nonneg (neg_nonneg.2 ht0) hup.le]
      · have hxp : 0 < σ * cr w (x - p) := lt_of_le_of_ne (h x hx) (mul_ne_zero hσ hx0).symm
        have h1 := hmax x (by simp [hA, hx, hx0])
        rw [div_le_div_iff₀ hxp hup] at h1
        by_contra hneg
        nlinarith [mul_neg_of_neg_of_pos (not_le.1 hneg) hW]

/-- `q` follows `p` on the boundary: `S` lies to the left of `pq`, and no point of `S` lies
between them. -/
structure IsNext (S : Finset ℂ) (p q : ℂ) : Prop where
  fst : p ∈ S
  snd : q ∈ S
  ne : p ≠ q
  left : ∀ x ∈ S, 0 ≤ ori p q x
  gap : ∀ t : ℝ, 0 < t → t < 1 → p + t • (q - p) ∉ S

lemma notMem_int {p q : ℂ} (h : IsNext S p q) : p ∉ interior (hull S) := fun hp => by
  simpa using int_left h.ne (hull_left h.left) hp

lemma exists_next (hS : ¬ Collinear ℝ (S : Set ℂ)) {p : ℂ} (hp : p ∈ S)
    (hb : p ∉ interior (hull S)) : ∃ q, IsNext S p q := by
  obtain ⟨w, hw, h⟩ := support hS hb
  obtain ⟨u, hu, hup, h1⟩ := turn_ray hS hw one_ne_zero (p := p)
    (by intro x hx; rw [one_mul]; exact h x (mem_hull hx))
  simp only [one_mul] at h1
  obtain ⟨q, hq, hmin⟩ := (S.filter (fun x => x ≠ p ∧ ∀ y ∈ S, 0 ≤ ori p x y)).exists_min_image
    (fun x => ‖x - p‖) ⟨u, by simp only [Finset.mem_filter]; exact ⟨hu, hup, h1⟩⟩
  obtain ⟨hqS, hqp, hq2⟩ := Finset.mem_filter.1 hq
  refine ⟨q, hp, hqS, hqp.symm, hq2, fun t ht ht1 hmem => ?_⟩
  have hn : 0 < ‖q - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hqp)
  have := hmin _ (Finset.mem_filter.2 ⟨hmem, ?_, fun y hy => ?_⟩)
  · simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at this
    nlinarith
  · simpa using ⟨ht.ne', sub_ne_zero.2 hqp⟩
  · have e : ori p (p + t • (q - p)) y = t * ori p q y := by coords; ring
    rw [e]; exact mul_nonneg ht.le (hq2 y hy)

/-- Two boundary segments that meet inside both are equal. -/
lemma next_eq (hS : ¬ Collinear ℝ (S : Set ℂ)) {p q p' q' : ℂ} (h : IsNext S p q)
    (h' : IsNext S p' q') {r r' : ℝ} (hr : 0 < r) (hr1 : r < 1) (hr' : 0 < r') (hr1' : r' < 1)
    (e : p + r • (q - p) = p' + r' • (q' - p')) : p' = p ∧ q' = q := by
  have hz : (1 - r') * ori p q p' + r' * ori p q q' = 0 := by
    have h1 : ori p q (p + r • (q - p)) = 0 := by coords; ring
    rw [e] at h1
    rw [← h1]; coords; ring
  have a1 := h.left _ h'.fst
  have a2 := h.left _ h'.snd
  have b1 : ori p q p' = 0 := by nlinarith [mul_nonneg hr'.le a2]
  have b2 : ori p q q' = 0 := by nlinarith [mul_nonneg (sub_nonneg.2 hr1'.le) a1]
  have hU := sub_ne_zero.2 h.ne.symm
  obtain ⟨α, hα⟩ := exists_smul hU b1
  obtain ⟨β, hβ⟩ := exists_smul hU b2
  have hα' : p' = p + α • (q - p) := by rw [← hα]; ring
  have hβ' : q' = p + β • (q - p) := by rw [← hβ]; ring
  obtain ⟨x, hx, hx0⟩ := exists_off hS h.ne
  have hxp : 0 < ori p q x := lt_of_le_of_ne (h.left x hx) hx0.symm
  have hx' : ori p' q' x = (β - α) * ori p q x := by rw [hα', hβ']; coords; ring
  have h3 := h'.left x hx
  rw [hx'] at h3
  have hαβ : α ≤ β := by
    by_contra hc
    nlinarith [mul_pos (sub_pos.2 (not_le.1 hc)) hxp]
  have hne : α ≠ β := by rintro rfl; exact h'.ne (hα'.trans hβ'.symm)
  have hlt := lt_of_le_of_ne hαβ hne
  have hrr : r = (1 - r') * α + r' * β := by
    rw [hα', hβ'] at e
    have : (r - ((1 - r') * α + r' * β)) • (q - p) = 0 := by
      have e' := sub_eq_zero.2 e
      rw [← e']; module
    rcases smul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hU
  exact seg_eq (r := r) h.fst h.snd h'.fst h'.snd hα' hβ' hr hr1 (by rw [hrr]; nlinarith)
    (by rw [hrr]; nlinarith) h.gap h'.gap

/-- There is one next point. -/
lemma next_unique (hS : ¬ Collinear ℝ (S : Set ℂ)) {p q q' : ℂ} (h : IsNext S p q)
    (h' : IsNext S p q') : q = q' := by
  have h0 : ori p q q' = 0 := by
    have h1 := h.left _ h'.snd
    have h2 := h'.left _ h.snd
    have : ori p q' q = - ori p q q' := by coords; ring
    linarith
  obtain ⟨t, ht⟩ := exists_smul (sub_ne_zero.2 h.ne.symm) h0
  have e : ∀ s : ℝ, p + s • (q' - p) = p + (s * t) • (q - p) := by
    intro s; rw [ht, smul_smul]
  obtain ⟨x, hx, hx0⟩ := exists_off hS h.ne
  have hxp : 0 < ori p q x := lt_of_le_of_ne (h.left x hx) hx0.symm
  have hx' : ori p q' x = t * ori p q x := by
    change cr (q' - p) _ = _
    rw [ht]; coords; ring
  have h3 := h'.left x hx
  rw [hx'] at h3
  have ht0 : 0 ≤ t := by by_contra hc; nlinarith
  have ht0' : t ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ht
    exact h'.ne (sub_eq_zero.1 ht).symm
  have htp : 0 < t := lt_of_le_of_ne ht0 ht0'.symm
  -- a common inner point of both segments
  set s := min 1 (1 / t) / 2
  have hs : 0 < s := by positivity
  have hs1 : s < 1 := by have := min_le_left 1 (1 / t); simp only [s]; linarith
  have hs2 : s * t < 1 := by
    have := min_le_right 1 (1 / t)
    have h4 : s < 1 / t := by have : 0 < 1 / t := by positivity
                              simp only [s]; linarith
    rwa [lt_div_iff₀ htp] at h4
  exact (next_eq hS h h' (mul_pos hs htp) hs2 hs hs1 (e s).symm).2.symm

private lemma l1 (M w : ℂ) (P Q : ℝ) (x : ℂ) :
    ori (M + P • w) (M + Q • w) x = (Q - P) * cr w (x - M) := by coords; ring

private lemma l2 (M w : ℂ) {P Q r : ℝ} (h : P + r * (Q - P) = 0) :
    M = (M + P • w) + r • ((M + Q • w) - (M + P • w)) := by
  have : (M + P • w) + r • ((M + Q • w) - (M + P • w)) = M + (P + r * (Q - P)) • w := by module
  rw [this, h]; simp

/-- Each boundary point of the hull lies on a segment between neighbours. -/
lemma cover (hS : ¬ Collinear ℝ (S : Set ℂ)) {M : ℂ} (hM : M ∈ hull S)
    (hb : M ∉ interior (hull S)) :
    ∃ p q, IsNext S p q ∧ ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ M = p + r • (q - p) := by
  by_cases hMS : M ∈ S
  · obtain ⟨q, hq⟩ := exists_next hS hMS hb
    exact ⟨M, q, hq, 0, le_rfl, zero_le_one, by simp⟩
  obtain ⟨w, hw, h⟩ := support hS hb
  have hW : 0 < w.re ^ 2 + w.im ^ 2 := by
    have := cr_I_pos hw
    simp [cr] at this; nlinarith
  let dt : ℂ → ℝ := fun x => w.re * (x - M).re + w.im * (x - M).im
  -- there are points of `S` on the line on both sides
  have side : ∀ σ : ℝ, σ ≠ 0 → ∃ x ∈ S, cr w (x - M) = 0 ∧ σ * dt x ≤ 0 := by
    intro σ hσ
    by_contra! hc
    have ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x ∈ S, 0 < cr w (x - M) + ε * (σ * dt x) := by
      rw [Filter.eventually_all_finset]
      intro x hx
      by_cases h0 : cr w (x - M) = 0
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        have : (0 : ℝ) < ε := hε
        rw [h0, zero_add]; exact mul_pos this (hc x hx h0)
      · have hp : 0 < cr w (x - M) := lt_of_le_of_ne (h x (mem_hull hx)) (Ne.symm h0)
        have hcn : Tendsto (fun ε : ℝ => cr w (x - M) + ε * (σ * dt x)) (𝓝 0)
            (𝓝 (cr w (x - M) + 0 * (σ * dt x))) :=
          (by fun_prop : Continuous fun ε : ℝ => cr w (x - M) + ε * (σ * dt x)).tendsto 0
        rw [zero_mul, add_zero] at hcn
        exact nhdsWithin_le_nhds (hcn.eventually (lt_mem_nhds hp))
    obtain ⟨ε, hε⟩ := ev.exists
    have hcv : Convex ℝ {x : ℂ | 0 < cr w (x - M) + ε * (σ * dt x)} := by
      intro x hx y hy s t hs ht hst
      simp only [mem_ofPred_eq] at *
      obtain rfl : s = 1 - t := by linarith
      have : cr w ((1 - t) • x + t • y - M) + ε * (σ * dt ((1 - t) • x + t • y)) =
          (1 - t) * (cr w (x - M) + ε * (σ * dt x)) + t * (cr w (y - M) + ε * (σ * dt y)) := by
        simp only [dt]; coords; ring
      rw [this]
      rcases hs.eq_or_lt with h | h
      · rw [← h, show t = 1 by linarith]; linarith
      · have := mul_pos h hx
        have := mul_nonneg ht hy.le
        linarith
    have := convexHull_min (s := (S : Set ℂ)) (fun x hx => hε x hx) hcv hM
    simp [cr, dt] at this
  have hline : ∀ x, cr w (x - M) = 0 → x = M + (dt x / (w.re ^ 2 + w.im ^ 2)) • w := by
    intro x hx
    obtain ⟨t, ht⟩ := exists_smul hw hx
    have : dt x = t * (w.re ^ 2 + w.im ^ 2) := by simp only [dt]; rw [ht]; simp; ring
    rw [this, mul_div_cancel_right₀ _ hW.ne', ← ht]; ring
  obtain ⟨x1, hx1, h11, h12⟩ := side 1 one_ne_zero
  obtain ⟨x2, hx2, h21, h22⟩ := side (-1) (by norm_num)
  obtain ⟨p, hp, hpm⟩ := (S.filter fun x => cr w (x - M) = 0 ∧ dt x ≤ 0).exists_max_image dt
    ⟨x1, by simp only [Finset.mem_filter]; exact ⟨hx1, h11, by linarith⟩⟩
  obtain ⟨q, hq, hqm⟩ := (S.filter fun x => cr w (x - M) = 0 ∧ 0 ≤ dt x).exists_min_image dt
    ⟨x2, by simp only [Finset.mem_filter]; exact ⟨hx2, h21, by linarith⟩⟩
  obtain ⟨hpS, hp0, hpd⟩ := Finset.mem_filter.1 hp
  obtain ⟨hqS, hq0, hqd⟩ := Finset.mem_filter.1 hq
  have hz : ∀ x ∈ S, cr w (x - M) = 0 → dt x ≠ 0 := by
    intro x hx h0 hd
    have := hline x h0
    rw [hd] at this
    rw [zero_div, zero_smul, add_zero] at this
    exact hMS (this ▸ hx)
  have hpd' := lt_of_le_of_ne hpd (hz p hpS hp0)
  have hqd' := lt_of_le_of_ne hqd (hz q hqS hq0).symm
  have hpe := hline p hp0
  have hqe := hline q hq0
  set W := w.re ^ 2 + w.im ^ 2
  have hdt : ∀ t : ℝ, dt (p + t • (q - p)) = (1 - t) * dt p + t * dt q := by
    intro t; simp only [dt]; coords; ring
  refine ⟨p, q, ⟨hpS, hqS, ?_, fun x hx => ?_, fun t ht ht1 hmem => ?_⟩,
    -dt p / (dt q - dt p), ?_, ?_, ?_⟩
  · rintro rfl; linarith
  · have : ori p q x = (dt q - dt p) / W * cr w (x - M) := by
      have := l1 M w (dt p / W) (dt q / W) x
      rw [← hpe, ← hqe] at this
      rw [this]; ring
    rw [this]
    exact mul_nonneg (div_nonneg (by linarith) hW.le) (h x (mem_hull hx))
  · have h0 : cr w (p + t • (q - p) - M) = 0 := by
      have : cr w (p + t • (q - p) - M) = (1 - t) * cr w (p - M) + t * cr w (q - M) := by
        coords; ring
      rw [this, hp0, hq0]; ring
    rcases le_total (dt (p + t • (q - p))) 0 with h1 | h1
    · have := hpm _ (Finset.mem_filter.2 ⟨hmem, h0, h1⟩)
      rw [hdt] at this; nlinarith
    · have := hqm _ (Finset.mem_filter.2 ⟨hmem, h0, h1⟩)
      rw [hdt] at this; nlinarith
  · exact div_nonneg (by linarith) (by linarith)
  · rw [div_le_one (by linarith)]; linarith
  · have hd : dt q - dt p ≠ 0 := by linarith
    have := l2 M w (P := dt p / W) (Q := dt q / W) (r := -dt p / (dt q - dt p))
      (by field_simp; ring)
    rw [← hpe, ← hqe] at this
    exact this

/-- Some point of `S` lies on the boundary. -/
lemma exists_bdry (hS : ¬ Collinear ℝ (S : Set ℂ)) : ∃ p ∈ S, p ∉ interior (hull S) := by
  obtain ⟨a, ha, -⟩ := exists_tri hS
  obtain ⟨p, hp, hmin⟩ := S.exists_min_image (fun x => x.re) ⟨a, ha⟩
  refine ⟨p, hp, fun h => ?_⟩
  have h1 : ∀ x ∈ S, 0 ≤ ori p (p - Complex.I) x := by
    intro x hx
    have := hmin x hx
    simp [ori, cr]; linarith
  have := int_left (a := p) (b := p - Complex.I) (by
    intro h; have := congrArg Complex.im h; simp at this; linarith) (hull_left h1) h
  simp at this

end Arche.Lessons.Next.N10Incidence.TrianglesBoundary
