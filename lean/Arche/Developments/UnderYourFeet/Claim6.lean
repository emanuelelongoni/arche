import Arche.Lessons.Derivatives.MeanValue

set_option autoImplicit false

open Set Filter Topology

namespace Arche.Developments.UnderYourFeet.Claim6

/-!
Certificate for the claim `m6` of `dev.ana.deriv.sign.under-your-feet`, stated in the section
"One point alone" (turn the chord).

`d t` is the slope of `f` at `t`. At the ends `a` and `b` only the slope from inside is asked for.
-/

/-- The slope of the chord from `a` to `x`, with the slope `d a` of the tangent at `x = a`. -/
noncomputable def fromLeft (f d : ℝ → ℝ) (a x : ℝ) : ℝ :=
  if x = a then d a else (f x - f a) / (x - a)

/-- The slope of the chord from `x` to `b`, with the slope `d b` of the tangent at `x = b`. -/
noncomputable def toRight (f d : ℝ → ℝ) (b x : ℝ) : ℝ :=
  if x = b then d b else (f b - f x) / (b - x)

/-- The slope of the chord with one end held fast at `t` is continuous in the other end. -/
theorem cont {a b t : ℝ} {f d : ℝ → ℝ} (h : ∀ x ∈ Icc a b, HasDerivWithinAt f (d x) (Icc a b) x)
    (ht : t ∈ Icc a b) : ContinuousOn (fromLeft f d t) (Icc a b) := by
  have e : fromLeft f d t = Function.update (fun x => (f x - f t) / (x - t)) t (d t) := by
    funext x
    simp [fromLeft, Function.update_apply]
  rw [e]
  intro x hx
  by_cases xt : x = t
  · subst xt
    refine continuousWithinAt_update_same.mpr ?_
    rw [show (fun y => (f y - f x) / (y - x)) = slope f x from (funext (slope_def_field f x)).symm]
    exact hasDerivWithinAt_iff_tendsto_slope.mp (h x ht)
  refine (continuousWithinAt_update_of_ne xt).mpr ?_
  exact ((h x hx).continuousWithinAt.sub continuousWithinAt_const).div
    (continuousWithinAt_id.sub continuousWithinAt_const) (sub_ne_zero.mpr xt)

/-- It does not matter from which end one reads a chord. -/
theorem swap (f d : ℝ → ℝ) (b : ℝ) : toRight f d b = fromLeft f d b := by
  funext x
  unfold toRight fromLeft
  rw [← neg_sub (f x), ← neg_sub x, neg_div_neg_eq]

/-- The slope of a chord is a slope of `f` between its ends. -/
theorem chord {a b u v : ℝ} {f d : ℝ → ℝ} (h : ∀ x ∈ Icc a b, HasDerivWithinAt f (d x) (Icc a b) x)
    (hu : a ≤ u) (hv : v ≤ b) (uv : u < v) : ∃ t ∈ Ioo u v, d t = (f v - f u) / (v - u) := by
  have sub := Icc_subset_Icc hu hv
  exact exists_hasDerivAt_eq_slope f d uv
    (fun t ht => (h t (sub ht)).continuousWithinAt.mono sub)
    (fun t ht => (h t (sub (Ioo_subset_Icc_self ht))).hasDerivAt
      (Icc_mem_nhds (hu.trans_lt ht.1) (ht.2.trans_le hv)))

/-- The claim `m6`. -/
theorem certificate (a b : ℝ) (ab : a < b) (f d : ℝ → ℝ)
    (h : ∀ x ∈ Icc a b, HasDerivWithinAt f (d x) (Icc a b) x) :
    -- both slopes of chords are continuous
    ContinuousOn (fromLeft f d a) (Icc a b) ∧ ContinuousOn (toRight f d b) (Icc a b) ∧
    -- they begin and end with the tangents, and they agree at the chord from `a` to `b`
    fromLeft f d a a = d a ∧ toRight f d b b = d b ∧ fromLeft f d a b = toRight f d b a ∧
    -- every `c` between the slopes at the ends is a value of one of the two
    (∀ c ∈ uIcc (d a) (d b),
      (∃ x ∈ Icc a b, fromLeft f d a x = c) ∨ ∃ x ∈ Icc a b, toRight f d b x = c) ∧
    -- each value is a slope of `f`, at a point between the ends of the chord
    (∀ x ∈ Ioc a b, ∃ t ∈ Ioo a x, d t = fromLeft f d a x) ∧
    (∀ x ∈ Ico a b, ∃ t ∈ Ioo x b, d t = toRight f d b x) ∧
    -- so every such `c` is a slope of `f` at some point from `a` to `b`
    (∀ c ∈ uIcc (d a) (d b), ∃ t ∈ Icc a b, d t = c) := by
  have la := left_mem_Icc.2 ab.le
  have rb := right_mem_Icc.2 ab.le
  have c1 := cont h la
  have c2 : ContinuousOn (toRight f d b) (Icc a b) := swap f d b ▸ cont h rb
  have e1 : fromLeft f d a a = d a := by simp [fromLeft]
  have e2 : toRight f d b b = d b := by simp [toRight]
  have mid : fromLeft f d a b = toRight f d b a := by simp [fromLeft, toRight, ab.ne, ab.ne']
  have s1 : ∀ x ∈ Ioc a b, ∃ t ∈ Ioo a x, d t = fromLeft f d a x := by
    intro x hx
    simpa [fromLeft, hx.1.ne'] using chord h le_rfl hx.2 hx.1
  have s2 : ∀ x ∈ Ico a b, ∃ t ∈ Ioo x b, d t = toRight f d b x := by
    intro x hx
    simpa [toRight, hx.2.ne] using chord h hx.1 le_rfl hx.2
  have val : ∀ c ∈ uIcc (d a) (d b),
      (∃ x ∈ Icc a b, fromLeft f d a x = c) ∨ ∃ x ∈ Icc a b, toRight f d b x = c := by
    intro c hc
    rw [← e1, ← e2] at hc
    have I := uIcc_of_le ab.le
    rcases uIcc_subset_uIcc_union_uIcc (b := fromLeft f d a b) hc with H | H
    · obtain ⟨x, hx, e⟩ := intermediate_value_uIcc (I.symm ▸ c1) H
      exact .inl ⟨x, I ▸ hx, e⟩
    · rw [mid] at H
      obtain ⟨x, hx, e⟩ := intermediate_value_uIcc (I.symm ▸ c2) H
      exact .inr ⟨x, I ▸ hx, e⟩
  refine ⟨c1, c2, e1, e2, mid, val, s1, s2, fun c hc => ?_⟩
  rcases val c hc with ⟨x, hx, e⟩ | ⟨x, hx, e⟩
  · rcases hx.1.eq_or_lt with rfl | l
    · exact ⟨a, la, e1.symm.trans e⟩
    obtain ⟨t, ht, et⟩ := s1 x ⟨l, hx.2⟩
    exact ⟨t, ⟨ht.1.le, ht.2.le.trans hx.2⟩, et.trans e⟩
  · rcases hx.2.eq_or_lt with rfl | l
    · exact ⟨x, rb, e2.symm.trans e⟩
    obtain ⟨t, ht, et⟩ := s2 x ⟨hx.1, l⟩
    exact ⟨t, ⟨hx.1.trans ht.1.le, ht.2.le⟩, et.trans e⟩

end Arche.Developments.UnderYourFeet.Claim6
