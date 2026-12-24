import Arche.Lessons.PlaneFlows.Shared

/-! Steps 2 to 4 of `ana.plane-flows.transversal.proof` for a curve in the plane `ℂ` whose section
lies on the real axis. The certificate is in `Transversal.lean`. -/

open Set Filter Topology Metric Complex
namespace Arche.Lessons.PlaneFlows.Crossing
open Shared
set_option linter.unusedSectionVars false

/-! ### Steps 2 to 4 for a curve whose section lies on the real axis -/
section Core

variable (y v : ℝ → ℂ) (t₁ t₂ : ℝ) (a b : ℝ)

/-- The winding number of the arc closed by the segment from `b` to `a`, as in Step 2. -/
noncomputable def N (w : ℂ) : ℂ :=
  (arcInt y v t₁ t₂ w + log ((a - w) / (b - w))) / (2 * Real.pi * I)

/-- The same formula with a branch of the logarithm that is continuous across the segment. For
`c = i` it is the continuation of `N` from above, for `c = -i` from below. -/
noncomputable def G (c : ℂ) (w : ℂ) : ℂ :=
  (arcInt y v t₁ t₂ w + (log (c * (a - w)) - log (c * (b - w)))) / (2 * Real.pi * I)

variable {y v t₁ t₂ a b}

lemma quot_slit (hab : a < b) {w : ℂ} (hw : ∀ s ∈ Icc a b, w ≠ (s:ℂ)) :
    ((a:ℂ) - w) / (b - w) ∈ slitPlane := by
  have hb : (b:ℂ) - w ≠ 0 := fun e => hw b ⟨hab.le, le_rfl⟩ (sub_eq_zero.1 e).symm
  rw [mem_slitPlane_iff_not_le_zero]
  intro hle
  obtain ⟨h1, h2⟩ := Complex.le_def.1 hle
  set k := ((a:ℂ) - w) / (b - w) with hk
  have hkr : k = (k.re : ℂ) := by
    apply Complex.ext <;> simp; simpa using h2
  have h1' : k.re ≤ 0 := by simpa using h1
  have e : (a:ℂ) - w = k.re * (b - w) := by rw [← hkr, hk, div_mul_cancel₀ _ hb]
  have p : (0:ℝ) < 1 - k.re := by linarith
  have pc : (1:ℂ) - k.re ≠ 0 := by exact_mod_cast p.ne'
  refine hw ((a - k.re * b) / (1 - k.re)) ⟨?_, ?_⟩ ?_
  · rw [le_div_iff₀ p]; nlinarith
  · rw [div_le_iff₀ p]; nlinarith
  · push_cast
    rw [eq_div_iff pc]
    linear_combination -e

variable (h : Arc y v t₁ t₂) (ea : y t₁ = a) (eb : y t₂ = b) (hab : a < b)
include h ea eb

lemma ne_a {w : ℂ} (hw : w ∉ y '' Icc t₁ t₂) : (a:ℂ) - w ≠ 0 :=
  fun e => hw ⟨t₁, ⟨le_rfl, h.le⟩, by rw [ea]; exact sub_eq_zero.1 e⟩

lemma ne_b {w : ℂ} (hw : w ∉ y '' Icc t₁ t₂) : (b:ℂ) - w ≠ 0 :=
  fun e => hw ⟨t₂, ⟨h.le, le_rfl⟩, by rw [eb]; exact sub_eq_zero.1 e⟩

lemma N_int {w : ℂ} (hw : w ∉ y '' Icc t₁ t₂) : ∃ n : ℤ, N y v t₁ t₂ a b w = n := by
  have ha := ne_a h ea eb hw
  have hb := ne_b h ea eb hw
  refine int_of_exp ?_
  rw [Complex.exp_add, h.exp hw, exp_log (div_ne_zero ha hb), ea, eb]
  field_simp

lemma G_int {c : ℂ} (hc : c ≠ 0) {w : ℂ} (hw : w ∉ y '' Icc t₁ t₂) :
    ∃ n : ℤ, G y v t₁ t₂ a b c w = n := by
  have ha := ne_a h ea eb hw
  have hb := ne_b h ea eb hw
  refine int_of_exp ?_
  rw [Complex.exp_add, h.exp hw, Complex.exp_sub, exp_log (mul_ne_zero hc ha),
    exp_log (mul_ne_zero hc hb), ea, eb]
  field_simp

include hab in
lemma N_cont {w : ℂ} (hw : w ∉ y '' Icc t₁ t₂) (hs : ∀ s ∈ Icc a b, w ≠ (s:ℂ)) :
    ContinuousAt (N y v t₁ t₂ a b) w := by
  have hb := ne_b h ea eb hw
  have q : ContinuousAt (fun w : ℂ => ((a:ℂ) - w) / (b - w)) w := by fun_prop (disch := assumption)
  exact ((h.continuousAt hw).add (q.clog (quot_slit hab hs))).div_const _

lemma G_cont {c w : ℂ} (hw : w ∉ y '' Icc t₁ t₂) (ha : c * (a - w) ∈ slitPlane)
    (hb : c * (b - w) ∈ slitPlane) : ContinuousAt (G y v t₁ t₂ a b c) w := by
  have qa : ContinuousAt (fun w : ℂ => c * ((a:ℂ) - w)) w := by fun_prop
  have qb : ContinuousAt (fun w : ℂ => c * ((b:ℂ) - w)) w := by fun_prop
  exact ((h.continuousAt hw).add ((qa.clog ha).sub (qb.clog hb))).div_const _

omit h ea eb in
/-- Above the real axis `N` is given by the branch `c = i`. -/
lemma N_above {w : ℂ} (hw : 0 < w.im) : N y v t₁ t₂ a b w = G y v t₁ t₂ a b I w := by
  unfold N G
  rw [← log_div_of_re (by simpa using hw) (by simpa using hw), mul_div_mul_left _ _ I_ne_zero]

omit h ea eb in
/-- Below the real axis `N` is given by the branch `c = -i`. -/
lemma N_below {w : ℂ} (hw : w.im < 0) : N y v t₁ t₂ a b w = G y v t₁ t₂ a b (-I) w := by
  unfold N G
  rw [← log_div_of_re (by simpa using hw) (by simpa using hw),
    mul_div_mul_left _ _ (neg_ne_zero.2 I_ne_zero)]

omit h ea eb in
/-- Over the segment the value from below exceeds the value from above by one. -/
lemma jump {w : ℂ} (ha : a < w.re) (hb : w.re < b) :
    G y v t₁ t₂ a b (-I) w = G y v t₁ t₂ a b I w + 1 := by
  have l := log_left (z := (a:ℂ) - w) (by simpa using ha)
  have r := log_right (z := (b:ℂ) - w) (by simpa using hb)
  unfold G
  rw [div_add_one two_pi_I_ne_zero]
  congr 1
  linear_combination r - l

end Core

/-- A half disc without its centre is connected. -/
lemma half_connected (p : ℝ) {r σ : ℝ} (hσ : σ ≠ 0) :
    IsPreconnected {w : ℂ | w ∈ ball (p:ℂ) r ∧ 0 ≤ σ * w.im ∧ w ≠ p} := by
  have o : Convex ℝ {w : ℂ | 0 < σ * w.im} := by
    have : {w : ℂ | 0 < σ * w.im} = (σ • imLm : ℂ →ₗ[ℝ] ℝ) ⁻¹' Ioi 0 := by ext; simp
    rw [this]
    exact (convex_Ioi _).linear_preimage _
  refine ((convex_ball (p:ℂ) r).inter o).isPreconnected.subset_closure ?_ ?_
  · rintro w ⟨h1, h2⟩
    exact ⟨h1, le_of_lt h2, by rintro rfl; simp at h2⟩
  · rintro w ⟨h1, h2, -⟩
    have c : Continuous fun η : ℝ => w + (σ * η : ℝ) * I := by fun_prop
    have t : Tendsto (fun η : ℝ => w + (σ * η : ℝ) * I) (𝓝[>] 0) (𝓝 w) := by
      have := c.continuousAt.tendsto (x := 0)
      simp only [mul_zero, ofReal_zero, zero_mul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto t ?_
    filter_upwards [t (isOpen_ball.mem_nhds h1), self_mem_nhdsWithin] with η h3 h4
    refine ⟨h3, ?_⟩
    have : 0 < σ * σ * η := mul_pos (mul_self_pos.2 hσ) h4
    simp
    nlinarith

/-- Near an end `p` of the arc the half disc on the other side does not meet the arc. -/
lemma avoid_end {y : ℝ → ℂ} {t₁ t₂ t₀ σ : ℝ} (cy : ContinuousOn y (Icc t₁ t₂))
    (hne : ∀ t ∈ Icc t₁ t₂, t ≠ t₀ → y t ≠ y t₀)
    (hs : ∀ᶠ t in 𝓝[Icc t₁ t₂ \ {t₀}] t₀, σ * (y t).im < 0) :
    ∃ r > 0, ∀ w ∈ ball (y t₀) r, 0 ≤ σ * w.im → w ≠ y t₀ → w ∉ y '' Icc t₁ t₂ := by
  obtain ⟨W, hW, h0, hsub⟩ := mem_nhdsWithin.1 hs
  have hK : IsCompact (y '' (Icc t₁ t₂ \ W)) :=
    (isCompact_Icc.diff hW).image_of_continuousOn (cy.mono sdiff_subset)
  have hn : y t₀ ∉ y '' (Icc t₁ t₂ \ W) := by
    rintro ⟨t, ht, e⟩
    exact hne t ht.1 (by rintro rfl; exact ht.2 h0) e
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl _ hn
  refine ⟨r, hr, ?_⟩
  rintro w hw h1 h2 ⟨t, ht, rfl⟩
  by_cases hWt : t ∈ W
  · have : t ≠ t₀ := by rintro rfl; exact h2 rfl
    have : σ * (y t).im < 0 := hsub ⟨hWt, ht, this⟩
    linarith
  · exact hb hw ⟨t, ⟨ht, hWt⟩, rfl⟩

/-- Steps 2 to 4 for `a < b`: the section is the real interval `[α, β]`, the curve crosses it
upwards at the times `t₁ < t₂ < t₃` and does not meet it in between. -/
theorem crossing {y v : ℝ → ℂ} {t₁ t₂ t₃ α β a b q : ℝ} (h : Arc y v t₁ t₂) (h12 : t₁ < t₂)
    (h23 : t₂ < t₃) (cy : ContinuousOn y (Icc t₂ t₃)) (ea : y t₁ = a) (eb : y t₂ = b)
    (eq : y t₃ = q) (ha : a ∈ Icc α β) (hb : b ∈ Icc α β) (hq : q ∈ Icc α β) (hab : a < b)
    (off : ∀ t ∈ Ioo t₁ t₂, ∀ s ∈ Icc α β, y t ≠ (s:ℂ))
    (off' : ∀ t ∈ Ioo t₂ t₃, ∀ s ∈ Icc α β, y t ≠ (s:ℂ))
    (up₁ : ∀ᶠ t in 𝓝[>] t₁, 0 < (y t).im) (dn₂ : ∀ᶠ t in 𝓝[<] t₂, (y t).im < 0)
    (up₂ : ∀ᶠ t in 𝓝[>] t₂, 0 < (y t).im) (dn₃ : ∀ᶠ t in 𝓝[<] t₃, (y t).im < 0)
    (simple : ∀ t ∈ Ioo t₂ t₃, y t ∉ y '' Icc t₁ t₂) (hqb : q ≠ b) : b < q := by
  have arc_real {s : ℝ} (hs : s ∈ Icc α β) (hsa : s ≠ a) (hsb : s ≠ b) :
      (s:ℂ) ∉ y '' Icc t₁ t₂ := by
    rintro ⟨t, ht, e⟩
    rcases ht.1.eq_or_lt with rfl | l1
    · rw [ea] at e; exact hsa (by exact_mod_cast e.symm)
    rcases ht.2.eq_or_lt with rfl | l2
    · rw [eb] at e; exact hsb (by exact_mod_cast e.symm)
    exact off t ⟨l1, l2⟩ s hs e
  -- Step 3: the half discs at the two ends
  obtain ⟨r, hr, Hb⟩ := avoid_end (σ := 1) (t₀ := t₂) h.continuousOn (by
      rintro t ht hne e
      rcases ht.1.eq_or_lt with rfl | l1
      · rw [ea, eb] at e; exact hab.ne (by exact_mod_cast e)
      · exact off t ⟨l1, lt_of_le_of_ne ht.2 hne⟩ b hb (e.trans eb))
    (by
      simp only [one_mul]
      exact dn₂.filter_mono (nhdsWithin_mono _ fun t (ht : t ∈ Icc t₁ t₂ \ {t₂}) => lt_of_le_of_ne ht.1.2 ht.2))
  obtain ⟨r', hr', Ha⟩ := avoid_end (σ := -1) (t₀ := t₁) h.continuousOn (by
      rintro t ht hne e
      rcases ht.2.eq_or_lt with rfl | l1
      · rw [ea, eb] at e; exact hab.ne (by exact_mod_cast e.symm)
      · exact off t ⟨lt_of_le_of_ne ht.1 (Ne.symm hne), l1⟩ a ha (e.trans ea))
    (by
      simp only [neg_one_mul, neg_lt_zero]
      exact up₁.filter_mono (nhdsWithin_mono _
        fun t (ht : t ∈ Icc t₁ t₂ \ {t₁}) => lt_of_le_of_ne ht.1.1 (Ne.symm ht.2)))
  rw [eb] at Hb
  rw [ea] at Ha
  let R := min r (b - a)
  let R' := min r' (b - a)
  have hR : 0 < R := lt_min hr (by linarith)
  have hR' : 0 < R' := lt_min hr' (by linarith)
  let Sb := {w : ℂ | w ∈ ball (b:ℂ) R ∧ 0 ≤ 1 * w.im ∧ w ≠ b}
  let Sa := {w : ℂ | w ∈ ball (a:ℂ) R' ∧ 0 ≤ -1 * w.im ∧ w ≠ a}
  have re_ball {p ρ : ℝ} {w : ℂ} (hw : w ∈ ball (p:ℂ) ρ) : |w.re - p| < ρ := by
    rw [mem_ball_iff_norm] at hw
    have := (abs_re_le_norm (w - p)).trans_lt hw
    simpa using this
  let Gp := G y v t₁ t₂ a b I
  let Gm := G y v t₁ t₂ a b (-I)
  have offb : ∀ w ∈ Sb, w ∉ y '' Icc t₁ t₂ := fun w hw =>
    Hb w (ball_subset_ball (min_le_left _ _) hw.1) hw.2.1 hw.2.2
  have offa : ∀ w ∈ Sa, w ∉ y '' Icc t₁ t₂ := fun w hw =>
    Ha w (ball_subset_ball (min_le_left _ _) hw.1) hw.2.1 hw.2.2
  have contp {w : ℂ} (hw : w ∉ y '' Icc t₁ t₂) (h1 : w.re = a → 0 < w.im)
      (h2 : w.re = b → 0 < w.im) : ContinuousAt Gp w := by
    refine G_cont h ea eb hw (mem_slit_up fun e => ?_) (mem_slit_up fun e => ?_)
    · simp only [sub_re, ofReal_re, sub_im, ofReal_im] at e ⊢
      linarith [h1 (by linarith)]
    · simp only [sub_re, ofReal_re, sub_im, ofReal_im] at e ⊢
      linarith [h2 (by linarith)]
  have contm {w : ℂ} (hw : w ∉ y '' Icc t₁ t₂) (h1 : w.re = a → w.im < 0)
      (h2 : w.re = b → w.im < 0) : ContinuousAt Gm w := by
    refine G_cont h ea eb hw (mem_slit_down fun e => ?_) (mem_slit_down fun e => ?_)
    · simp only [sub_re, ofReal_re, sub_im, ofReal_im] at e ⊢
      linarith [h1 (by linarith)]
    · simp only [sub_re, ofReal_re, sub_im, ofReal_im] at e ⊢
      linarith [h2 (by linarith)]
  have constb : ∀ w ∈ Sb, ∀ w' ∈ Sb, Gp w = Gp w' := fun w hw w' hw' =>
    const_of_int (half_connected b one_ne_zero) (fun z hz => by
      have p : z.re = b → 0 < z.im := fun e => by
        have h1 := hz.2.1
        rw [one_mul] at h1
        exact lt_of_le_of_ne h1 fun e' => hz.2.2 (by apply Complex.ext <;> simp [e, ← e'])
      refine (contp (offb z hz) (fun e => ?_) p).continuousWithinAt
      have := re_ball hz.1
      rw [e, abs_sub_comm, abs_of_pos (by linarith)] at this
      exact absurd (min_le_right r (b - a)) (not_le.2 this))
      (fun z hz => G_int h ea eb I_ne_zero (offb z hz)) hw hw'
  have consta : ∀ w ∈ Sa, ∀ w' ∈ Sa, Gm w = Gm w' := fun w hw w' hw' =>
    const_of_int (half_connected a (neg_ne_zero.2 one_ne_zero)) (fun z hz => by
      have p : z.re = a → z.im < 0 := fun e => by
        have h1 := hz.2.1
        rw [neg_one_mul, neg_nonneg] at h1
        exact lt_of_le_of_ne h1 fun e' => hz.2.2 (by apply Complex.ext <;> simp [e, e'])
      refine (contm (offa z hz) p (fun e => ?_)).continuousWithinAt
      have := re_ball hz.1
      rw [e, abs_of_pos (by linarith)] at this
      exact absurd (min_le_right r' (b - a)) (not_le.2 this))
      (fun z hz => G_int h ea eb (neg_ne_zero.2 I_ne_zero) (offa z hz)) hw hw'
  -- the values just above and just below the open segment
  have constm : ∀ s ∈ Ioo a b, ∀ s' ∈ Ioo a b, Gp (s:ℂ) = Gp (s':ℂ) := fun s hs s' hs' =>
    const_of_int (N := fun s : ℝ => Gp (s:ℂ)) isPreconnected_Ioo (fun z hz => by
      refine ContinuousAt.continuousWithinAt ?_
      refine ContinuousAt.comp (g := Gp) (f := fun s : ℝ => (s:ℂ)) ?_ (by fun_prop)
      exact contp (arc_real ⟨ha.1.trans hz.1.le, hz.2.le.trans hb.2⟩ hz.1.ne' hz.2.ne)
        (fun e => absurd e (by simpa using hz.1.ne')) (fun e => absurd e (by simpa using hz.2.ne)))
      (fun z hz => G_int h ea eb I_ne_zero
        (arc_real ⟨ha.1.trans hz.1.le, hz.2.le.trans hb.2⟩ hz.1.ne' hz.2.ne)) hs hs'
  have jmp (s : ℝ) (hs : s ∈ Ioo a b) : Gm (s:ℂ) = Gp (s:ℂ) + 1 :=
    jump (by simpa using hs.1) (by simpa using hs.2)
  let m := (a + b) / 2
  have hm : m ∈ Ioo a b := ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
  have mem_real {p s ρ : ℝ} (hs : |s - p| < ρ) : (s:ℂ) ∈ ball (p:ℂ) ρ := by
    rw [mem_ball_iff_norm, ← ofReal_sub, norm_real]; exact hs
  have valb : ∀ w ∈ Sb, Gp w = Gp (m:ℂ) := fun w hw => by
    have l : R ≤ b - a := min_le_right _ _
    rw [constb w hw ((b - R/2 : ℝ):ℂ) ⟨mem_real (by rw [abs_lt]; constructor <;> linarith),
      by simp, by simp [hR.ne']⟩]
    exact constm _ ⟨by linarith, by linarith⟩ _ hm
  have l' : R' ≤ b - a := min_le_right _ _
  have ina : ((a + R'/2 : ℝ):ℂ) ∈ Sa := ⟨mem_real (by rw [abs_lt]; constructor <;> linarith),
      by simp, by simp [hR'.ne']⟩
  have vala : ∀ w ∈ Sa, Gm w = Gp (m:ℂ) + 1 := fun w hw => by
    rw [consta w hw _ ina, jmp _ ⟨by linarith, by linarith⟩, constm _ ⟨by linarith, by linarith⟩ _ hm]
  -- Step 4: the value along the solution between `t₂` and `t₃`
  have offy (t) (ht : t ∈ Ioo t₂ t₃) : ∀ s ∈ Icc a b, y t ≠ (s:ℂ) := fun s hs =>
    off' t ht s ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩
  have along : ∀ t ∈ Ioo t₂ t₃, N y v t₁ t₂ a b (y t) = Gp (m:ℂ) := by
    have start : ∀ᶠ t in 𝓝[>] t₂, y t ∈ Sb := by
      have cb : Tendsto y (𝓝[>] t₂) (𝓝 (b:ℂ)) := by
        rw [← eb]
        exact (cy t₂ ⟨le_rfl, h23.le⟩).mono_left
          (nhdsWithin_le_of_mem (Icc_mem_nhdsGT h23))
      filter_upwards [up₂, cb (ball_mem_nhds _ hR)] with t h1 h2
      exact ⟨h2, by linarith, by intro e; rw [e] at h1; simp at h1⟩
    obtain ⟨t', h1, h2, h3⟩ := (start.and (up₂.and (Ioo_mem_nhdsGT h23))).exists
    intro t ht
    rw [const_of_int (N := fun t => N y v t₁ t₂ a b (y t)) isPreconnected_Ioo (fun u hu =>
      ContinuousAt.comp_continuousWithinAt (g := N y v t₁ t₂ a b)
        (N_cont h ea eb hab (simple u hu) (offy u hu))
        ((cy u (Ioo_subset_Icc_self hu)).mono Ioo_subset_Icc_self))
      (fun u hu => N_int h ea eb (simple u hu)) ht h3]
    exact (N_above h2).trans (valb _ h1)
  -- just before `t₃` the solution is below the axis
  have late : ∀ᶠ t in 𝓝[<] t₃, Gm (y t) = Gp (m:ℂ) := by
    filter_upwards [dn₃, Ioo_mem_nhdsLT h23] with t h1 h2
    exact (N_below h1).symm.trans (along t h2)
  have cq : Tendsto y (𝓝[<] t₃) (𝓝 (q:ℂ)) := by
    rw [← eq]
    exact (cy t₃ ⟨h23.le, le_rfl⟩).mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT h23))
  by_contra hle
  have hqb' : q < b := lt_of_le_of_ne (not_lt.1 hle) hqb
  have contra : Gp (m:ℂ) ≠ Gp (m:ℂ) + 1 := by simp
  by_cases hqa : q = a
  · subst hqa
    obtain ⟨t, h1, h2, h3⟩ := (late.and (dn₃.and (cq (ball_mem_nhds _ hR')))).exists
    exact contra (h1.symm.trans (vala _ ⟨h3, by linarith, by
      intro e; rw [e] at h2; simp at h2⟩))
  · have nq := arc_real hq hqa hqb
    have c := (contm nq (fun e => absurd e (by simpa using hqa))
      (fun e => absurd e (by simpa using hqb))).tendsto.comp cq
    have e1 : Gm (q:ℂ) = Gp (m:ℂ) :=
      tendsto_nhds_unique c (tendsto_const_nhds.congr' (late.mono fun t h => h.symm))
    rcases lt_or_gt_of_ne hqa with hl | hg
    · -- `q` is to the left of `a`
      have e2 : Gm (q:ℂ) = Gm ((max q (a - R'/2) : ℝ):ℂ) := by
        refine const_of_int (N := fun s : ℝ => Gm (s:ℂ)) (isPreconnected_Ico (a := q) (b := a))
          (fun z hz => ?_) (fun z hz => G_int h ea eb (neg_ne_zero.2 I_ne_zero)
            (arc_real ⟨hq.1.trans hz.1, hz.2.le.trans ha.2⟩ hz.2.ne (hz.2.trans hab).ne))
          ⟨le_rfl, hl⟩ ⟨le_max_left _ _, max_lt hl (by linarith)⟩
        refine ContinuousAt.continuousWithinAt ?_
        refine ContinuousAt.comp (g := Gm) (f := fun s : ℝ => (s:ℂ)) ?_ (by fun_prop)
        exact contm (arc_real ⟨hq.1.trans hz.1, hz.2.le.trans ha.2⟩ hz.2.ne (hz.2.trans hab).ne)
          (fun e => absurd e (by simpa using hz.2.ne))
          (fun e => absurd e (by simpa using (hz.2.trans hab).ne))
      have m1 : a - R'/2 ≤ max q (a - R'/2) := le_max_right _ _
      have m2 : max q (a - R'/2) < a := max_lt hl (by linarith)
      have e3 := vala ((max q (a - R'/2) : ℝ):ℂ)
        ⟨mem_real (by rw [abs_lt]; constructor <;> linarith), by simp, fun e =>
          m2.ne (Complex.ofReal_injective e)⟩
      exact contra (e1.symm.trans (e2.trans e3))
    · have := jmp q ⟨hg, hqb'⟩
      rw [constm q ⟨hg, hqb'⟩ m hm] at this
      exact contra (e1.symm.trans this)

end Arche.Lessons.PlaneFlows.Crossing
