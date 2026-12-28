import Arche.Lessons.Next.N14Fixed.Shared
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! On the real line an attracting fixed point of a continuous map is stable. -/

namespace Arche.Lessons.Next.N14Fixed.LineAttracts

open Filter Topology Set Function Arche.Lessons.Next.N14Fixed.Shared

/-- The assumptions of Step 1: `g` is continuous, `g 0 = 0`, and `gⁿ(x) → 0` for `|x| < δ`. -/
structure Pulls (g : ℝ → ℝ) (δ : ℝ) : Prop where
  cont : Continuous g
  zero : g 0 = 0
  tends : ∀ x, |x| < δ → Tendsto (fun n : ℕ => g^[n] x) atTop (𝓝 0)

/-- The reflected function `-g(-x)`. -/
def refl (g : ℝ → ℝ) (x : ℝ) : ℝ := -g (-x)

lemma refl_iterate (g : ℝ → ℝ) (n : ℕ) (x : ℝ) : (refl g)^[n] x = -g^[n] (-x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply', ih, iterate_succ_apply', refl, neg_neg]

lemma Pulls.refl {g : ℝ → ℝ} {δ : ℝ} (h : Pulls g δ) : Pulls (refl g) δ where
  cont := (h.cont.comp continuous_neg).neg
  zero := by simp [LineAttracts.refl, h.zero]
  tends x hx := by
    simp only [refl_iterate]
    simpa using (h.tends (-x) (by rwa [abs_neg])).neg

/-- `f ∘ f` satisfies the assumptions of Step 1 as well. -/
lemma Pulls.comp_self {f : ℝ → ℝ} {δ : ℝ} (h : Pulls f δ) : Pulls (f ∘ f) δ where
  cont := h.cont.comp h.cont
  zero := by simp [h.zero]
  tends x hx := by
    have h2 : ∀ n : ℕ, (f ∘ f)^[n] x = f^[2 * n] x := fun n => by
      rw [iterate_mul]
      rfl
    simp only [h2]
    exact (h.tends x hx).comp (tendsto_id.const_mul_atTop' two_pos)

/-- Step 1, for `x > 0`. -/
lemma step_one_pos {g : ℝ → ℝ} {δ : ℝ} (h : Pulls g δ) {x : ℝ} (hx : 0 < x) (hxδ : x < δ) :
    g x < x := by
  -- a point other than `0` whose orbit tends to `0` is not fixed
  have hnofix : ∀ y, 0 < y → y < δ → g y ≠ y := fun y hy hyδ hfix => by
    have h1 := h.tends y (by rwa [abs_of_pos hy])
    simp only [iterate_fixed hfix] at h1
    exact hy.ne' (tendsto_nhds_unique tendsto_const_nhds h1)
  by_contra hcon
  have hxx : x < g x := lt_of_le_of_ne (not_lt.1 hcon) (hnofix x hx hxδ).symm
  -- `g(y) - y` keeps its sign as long as no positive fixed point is met
  have hsign : ∀ y, x ≤ y → (∀ z, 0 < z → z ≤ y → g z ≠ z) → y < g y := fun y hxy hno => by
    by_contra hy
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hxy
      (f := fun z => g z - z) (h.cont.sub continuous_id).continuousOn
      (show (0 : ℝ) ∈ Icc (g y - y) (g x - x) from ⟨by linarith, by linarith⟩)
    exact hno z (hx.trans_le hz.1) hz.2 (sub_eq_zero.1 hz0)
  -- the orbit of `a = x` cannot stay above `a`
  have hnot : ¬ ∀ n : ℕ, x ≤ g^[n] x := fun hall =>
    absurd (ge_of_tendsto' (h.tends x (by rwa [abs_of_pos hx])) hall) (not_le.2 hx)
  by_cases hq : ∃ q, 0 < q ∧ g q = q
  · -- the least positive fixed point `q`
    have hclosed : IsClosed {q | δ ≤ q ∧ g q = q} :=
      isClosed_Ici.inter (isClosed_eq h.cont continuous_id)
    have hne : {q | δ ≤ q ∧ g q = q}.Nonempty := by
      obtain ⟨q, hq0, hq⟩ := hq
      exact ⟨q, not_lt.1 fun hlt => hnofix q hq0 hlt hq, hq⟩
    have hbdd : BddBelow {q | δ ≤ q ∧ g q = q} := ⟨δ, fun _ hq => hq.1⟩
    obtain ⟨hqδ, hqfix⟩ := hclosed.csInf_mem hne hbdd
    have hleast : ∀ z, 0 < z → g z = z → sInf {q | δ ≤ q ∧ g q = q} ≤ z := fun z hz hfix =>
      csInf_le hbdd ⟨not_lt.1 fun hlt => hnofix z hz hlt hfix, hfix⟩
    generalize sInf {q | δ ≤ q ∧ g q = q} = q at hqδ hqfix hleast
    -- at some time the orbit of `a` has passed `q`
    have hpass : ∃ n : ℕ, q ≤ g^[n] x := by
      by_contra hno
      push Not at hno
      refine hnot fun n => ?_
      induction n with
      | zero => exact le_rfl
      | succ n ih =>
        rw [iterate_succ_apply']
        exact ih.trans (hsign _ ih fun z hz hzn hfix =>
          absurd (hleast z hz hfix) (not_le.2 (hzn.trans_lt (hno n)))).le
    obtain ⟨n, hn⟩ := hpass
    have hq0 : 0 < q := (hx.trans hxδ).trans_le hqδ
    -- so a point `y` nearer to `0` is caught at `q`
    obtain ⟨y, hy, hyq⟩ := intermediate_value_Icc hx.le (h.cont.iterate n).continuousOn
      (show q ∈ Icc (g^[n] 0) (g^[n] x) from ⟨by rw [iterate_fixed h.zero]; exact hq0.le, hn⟩)
    have hy' : |y| < δ := by rw [abs_of_nonneg hy.1]; exact hy.2.trans_lt hxδ
    have hstay : ∀ k : ℕ, g^[k + n] y = q := fun k => by
      rw [iterate_add_apply, hyq, iterate_fixed hqfix]
    have h1 := (h.tends y hy').comp (tendsto_add_atTop_nat n)
    simp only [comp_def, hstay] at h1
    exact hq0.ne' (tendsto_nhds_unique tendsto_const_nhds h1)
  · push Not at hq
    refine hnot fun n => ?_
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [iterate_succ_apply']
      exact ih.trans (hsign _ ih fun z hz _ => hq z hz).le

/-- Step 1, for `x < 0`, with the function `-g(-x)`. -/
lemma step_one_neg {g : ℝ → ℝ} {δ : ℝ} (h : Pulls g δ) {x : ℝ} (hx : x < 0) (hxδ : -δ < x) :
    x < g x := by
  have := step_one_pos h.refl (x := -x) (by linarith) (by linarith)
  simp only [refl, neg_neg] at this
  linarith

/-- Step 3, the interval `I = [-u, e]`. Step 2 enters as Step 1 for `f` and for `f ∘ f`. -/
lemma step_three_half {f : ℝ → ℝ} {δ ε e : ℝ} (h : Pulls f δ) (hεδ : ε ≤ δ) (he : 0 < e)
    (heε : e < ε) (hf : ∀ x, |x| ≤ e → |f x| < ε) :
    ∃ u, 0 ≤ u ∧ u < ε ∧ MapsTo f (Icc (-u) e) (Icc (-u) e) := by
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 he.le) h.cont.continuousOn
  have hmin : ∀ x ∈ Icc 0 e, f m ≤ f x := fun x hx => hmin hx
  have hm0 : f m ≤ 0 := by simpa [h.zero] using hmin 0 ⟨le_rfl, he.le⟩
  have hmε : -ε < f m := (abs_lt.1 (hf m (by rw [abs_of_nonneg hm.1]; exact hm.2))).1
  refine ⟨-f m, by linarith, by linarith, ?_⟩
  rw [neg_neg]
  intro y hy
  rcases le_or_gt 0 y with hy0 | hy0
  · refine ⟨hmin y ⟨hy0, hy.2⟩, ?_⟩
    rcases hy0.eq_or_lt with rfl | hy0
    · rw [h.zero]; exact he.le
    · exact (step_one_pos h hy0 (by linarith [hy.2])).le.trans hy.2
  · refine ⟨hy.1.trans (step_one_neg h hy0 (by linarith [hy.1])).le, ?_⟩
    obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc' hm.1 h.cont.continuousOn
      (show y ∈ Icc (f m) (f 0) from ⟨hy.1, by rw [h.zero]; exact hy0.le⟩)
    have hx0 : 0 < x := lt_of_le_of_ne hx.1 fun h0 => by
      rw [← h0, h.zero] at hxy
      exact hy0.ne hxy.symm
    have hxe : x ≤ e := hx.2.trans hm.2
    have h2 : f (f x) < x := step_one_pos h.comp_self hx0 (by linarith)
    rw [← hxy]
    exact h2.le.trans hxe

/-- Step 3: an interval `[-a, b]` around `0` that is mapped into itself. -/
lemma step_three {f : ℝ → ℝ} {δ ε : ℝ} (h : Pulls f δ) (hε : 0 < ε) (hεδ : ε ≤ δ) :
    ∃ a b, 0 < a ∧ a < ε ∧ 0 < b ∧ b < ε ∧ MapsTo f (Icc (-a) b) (Icc (-a) b) := by
  obtain ⟨d, hd, hfd⟩ := Metric.continuous_iff.1 h.cont 0 ε hε
  obtain ⟨e, he, hemin⟩ := exists_between (lt_min hd hε)
  have hed : e < d := hemin.trans_le (min_le_left _ _)
  have heε : e < ε := hemin.trans_le (min_le_right _ _)
  have hf : ∀ x, |x| ≤ e → |f x| < ε := fun x hx => by
    simpa [Real.dist_eq, h.zero] using hfd x (by simpa [Real.dist_eq] using hx.trans_lt hed)
  obtain ⟨u, hu0, huε, hu⟩ := step_three_half h hεδ he heε hf
  obtain ⟨v, hv0, hvε, hv⟩ := step_three_half h.refl hεδ he heε fun x hx => by
    simpa [refl] using hf (-x) (by rwa [abs_neg])
  have hv' : MapsTo f (Icc (-e) v) (Icc (-e) v) := fun x hx => by
    have := hv (x := -x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    simp only [refl, neg_neg, mem_Icc] at this
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  refine ⟨max u e, max e v, lt_max_of_lt_right he, max_lt huε heε, lt_max_of_lt_left he,
    max_lt heε hvε, fun x hx => ?_⟩
  have hu1 := le_max_left u e
  have hu2 := le_max_right u e
  have hv1 := le_max_left e v
  have hv2 := le_max_right e v
  -- the interval is the union of `I` and `I'`
  have hcases : x ∈ Icc (-u) e ∨ x ∈ Icc (-e) v := by
    rcases le_total 0 x with h0 | h0
    · rcases le_max_iff.1 hx.2 with h1 | h1
      · exact .inl ⟨by linarith, h1⟩
      · exact .inr ⟨by linarith, h1⟩
    · have hx1 : -x ≤ max u e := by linarith [hx.1]
      rcases le_max_iff.1 hx1 with h1 | h1
      · exact .inl ⟨by linarith, by linarith⟩
      · exact .inr ⟨by linarith, by linarith⟩
  rcases hcases with hI | hI
  · have := hu hI
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · have := hv' hI
    exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- Step 4: `0` is stable. -/
lemma step_four {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (h : Pulls f δ) : Stable f 0 := by
  intro ε hε
  obtain ⟨a, b, ha, haε, hb, hbε, hmaps⟩ := step_three h (lt_min hε hδ) (min_le_right ε δ)
  refine ⟨min a b, lt_min ha hb, fun x hx n => ?_⟩
  rw [Real.dist_eq, sub_zero] at hx ⊢
  have hx' := abs_lt.1 hx
  have hmem := hmaps.iterate n (x := x)
    ⟨by linarith [min_le_left a b], by linarith [min_le_right a b]⟩
  have hεm := min_le_left ε δ
  exact abs_lt.2 ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-- The reduction to `p = 0`: the map `x ↦ f(x + p) - p`. -/
lemma shift_iterate (f : ℝ → ℝ) (p : ℝ) (n : ℕ) (x : ℝ) :
    (fun x => f (x + p) - p)^[n] x = f^[n] (x + p) - p := by
  induction n with
  | zero => simp
  | succ n ih => simp only [iterate_succ_apply', ih, sub_add_cancel]

/-- Certifies `top.fixed.line-attracts.proof`: an attracting fixed point `p` of a continuous map of
the real line is stable; and if `δ > 0` is such that the orbits of all `x` with `|x - p| < δ` tend to
`p`, then `f(x) < x` for `p < x < p + δ` and `f(x) > x` for `p - δ < x < p`. -/
theorem line_attracts {f : ℝ → ℝ} (hf : Continuous f) {p : ℝ} (hp : f p = p) :
    (Attracting f p → Stable f p) ∧
    ∀ δ > 0, (∀ x, |x - p| < δ → Tendsto (fun n : ℕ => f^[n] x) atTop (𝓝 p)) →
      (∀ x, p < x → x < p + δ → f x < x) ∧ (∀ x, p - δ < x → x < p → x < f x) := by
  have hpull : ∀ δ, (∀ x, |x - p| < δ → Tendsto (fun n : ℕ => f^[n] x) atTop (𝓝 p)) →
      Pulls (fun x => f (x + p) - p) δ := fun δ h =>
    { cont := by fun_prop
      zero := by simp [hp]
      tends := fun x hx => by
        simp only [shift_iterate]
        simpa using (h (x + p) (by simpa using hx)).sub_const p }
  constructor
  · rintro ⟨δ, hδ, h⟩ ε hε
    obtain ⟨d, hd, hst⟩ := step_four hδ (hpull δ h) ε hε
    refine ⟨d, hd, fun x hx n => ?_⟩
    have := hst (x - p) (by simpa [Real.dist_eq] using hx) n
    rw [shift_iterate, sub_add_cancel] at this
    simpa [Real.dist_eq] using this
  · intro δ _ h
    constructor
    · intro x h1 h2
      have := step_one_pos (hpull δ h) (x := x - p) (by linarith) (by linarith)
      simp only [sub_add_cancel] at this
      linarith
    · intro x h1 h2
      have := step_one_neg (hpull δ h) (x := x - p) (by linarith) (by linarith)
      simp only [sub_add_cancel] at this
      linarith

end Arche.Lessons.Next.N14Fixed.LineAttracts
