import Arche.Lessons.Derivatives.MeanValue

set_option autoImplicit false

open Set Filter Topology

namespace Arche.Developments.UnderYourFeet.Claim7

/-!
Certificate for the claim `m7` of `dev.ana.deriv.sign.under-your-feet`, stated in the section
"One point alone" (tilt the ground).

`d t` is the slope of `f` at `t`. At the ends `a` and `b` only the slope from inside is asked for.
-/

/-- If the slope at the left end is negative, the values just right of it are smaller. -/
theorem startsDown {a b e : ℝ} {g : ℝ → ℝ} (ab : a < b) (h : HasDerivWithinAt g e (Icc a b) a)
    (he : e < 0) : ∃ δ : ℝ, 0 < δ ∧ a + δ ≤ b ∧ ∀ x ∈ Ioo a (a + δ), g x < g a := by
  have near := (hasDerivWithinAt_iff_tendsto_slope.mp h).eventually (gt_mem_nhds he)
  obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 near)
  refine ⟨min r (b - a), lt_min hr (sub_pos.2 ab), by linarith [min_le_right r (b - a)], ?_⟩
  intro x hx
  have h1 := min_le_left r (b - a)
  have h2 := min_le_right r (b - a)
  have pos : 0 < x - a := sub_pos.2 hx.1
  have s := H (y := x) (by rw [Real.dist_eq, abs_of_pos pos]; linarith [hx.2])
    ⟨⟨hx.1.le, by linarith [hx.2]⟩, hx.1.ne'⟩
  rw [slope_def_field, div_lt_iff₀ pos, zero_mul] at s
  exact sub_neg.1 s

/-- If the slope at the right end is positive, the values just left of it are smaller. -/
theorem endsUp {a b e : ℝ} {g : ℝ → ℝ} (ab : a < b) (h : HasDerivWithinAt g e (Icc a b) b)
    (he : 0 < e) : ∃ δ : ℝ, 0 < δ ∧ a ≤ b - δ ∧ ∀ x ∈ Ioo (b - δ) b, g x < g b := by
  have near := (hasDerivWithinAt_iff_tendsto_slope.mp h).eventually (lt_mem_nhds he)
  obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 near)
  refine ⟨min r (b - a), lt_min hr (sub_pos.2 ab), by linarith [min_le_right r (b - a)], ?_⟩
  intro x hx
  have h1 := min_le_left r (b - a)
  have h2 := min_le_right r (b - a)
  have neg : x - b < 0 := sub_neg.2 hx.2
  have s := H (y := x) (by rw [Real.dist_eq, abs_of_neg neg]; linarith [hx.1])
    ⟨⟨by linarith [hx.1], hx.2.le⟩, hx.2.ne⟩
  rw [slope_def_field, lt_div_iff_of_neg neg, zero_mul] at s
  exact sub_neg.1 s

/-- The claim `m7`. -/
theorem certificate (a b c : ℝ) (ab : a < b) (f d : ℝ → ℝ)
    (h : ∀ x ∈ Icc a b, HasDerivWithinAt f (d x) (Icc a b) x) (ha : d a < c) (hb : c < d b) :
    let g := fun x => f x - c * x
    -- just right of `a` the values are smaller than `g a`
    (∃ δ : ℝ, 0 < δ ∧ a + δ ≤ b ∧ ∀ x ∈ Ioo a (a + δ), g x < g a) ∧
    -- just left of `b` the values are smaller than `g b`
    (∃ δ : ℝ, 0 < δ ∧ a ≤ b - δ ∧ ∀ x ∈ Ioo (b - δ) b, g x < g b) ∧
    -- there is a least value
    (∃ m ∈ Icc a b, IsMinOn g (Icc a b) m) ∧
    -- wherever it is taken, this is inside, and there the slope of `f` is `c`
    (∀ m ∈ Icc a b, IsMinOn g (Icc a b) m → m ∈ Ioo a b ∧ d m = c) := by
  intro g
  have dg (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt g (d t - c) (Icc a b) t := by
    simpa [g] using! (h t ht).sub ((hasDerivWithinAt_id t _).const_mul c)
  have L := startsDown ab (dg a (left_mem_Icc.2 ab.le)) (sub_neg.2 ha)
  have R := endsUp ab (dg b (right_mem_Icc.2 ab.le)) (sub_pos.2 hb)
  refine ⟨L, R, isCompact_Icc.exists_isMinOn (nonempty_Icc.2 ab.le)
    (fun t ht => (dg t ht).continuousWithinAt), fun m hm low => ?_⟩
  have am : a ≠ m := by
    rintro rfl
    obtain ⟨δ, hδ, le, H⟩ := L
    have := H (a + δ / 2) ⟨by linarith, by linarith⟩
    exact this.not_ge (low ⟨by linarith, by linarith⟩)
  have mb : m ≠ b := by
    rintro rfl
    obtain ⟨δ, hδ, le, H⟩ := R
    have := H (m - δ / 2) ⟨by linarith, by linarith⟩
    exact this.not_ge (low ⟨by linarith, by linarith⟩)
  have inside : m ∈ Ioo a b := ⟨hm.1.lt_of_ne am, hm.2.lt_of_ne mb⟩
  exact ⟨inside, sub_eq_zero.1 (Arche.Lessons.Derivatives.MeanValue.extreme inside
    ((dg m hm).hasDerivAt (Icc_mem_nhds inside.1 inside.2)) (.inl low))⟩

end Arche.Developments.UnderYourFeet.Claim7
