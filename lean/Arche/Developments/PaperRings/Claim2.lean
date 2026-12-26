import Arche.Developments.AroundTheLamp.Claim4

set_option autoImplicit false

namespace Arche.Developments.PaperRings.Claim2

open Arche.Developments.AroundTheLamp.Claim4

/-!
Certificate for the claim `m2` of `dev.top.choices.classes.paper-rings`, stated in the section
"Which corrections are allowed?". The plane without `0` (`Plane`), the point `polar r t` with the
distance `r` and the angle `t` in degrees, and the three sectors `S 0`, `S 1`, `S 2` are those of
the certificate for the lamp. The sets `U_i` are `S i ∩ Y`, where `Y` is the whole plane without `0`
or the unit circle. In the second case they are open arcs of the circle.
-/

/-- The unit circle, as a set of points of the plane without `0`. -/
def circle : Set Plane := {z | ‖z.1‖ = 1}

/-- The functions `b 0, b 1, b 2` are continuous and without zeros on the sets `S i ∩ Y`, and they
make all three factors equal to 1: `c_ij b_j / b_i = 1` on the common part of the sets `i` and
`j`. -/
def Removes (Y : Set Plane) (c₀₁ c₁₂ c₀₂ : ℝ) (b : Fin 3 → Plane → ℝ) : Prop :=
  (∀ i, ContinuousOn (b i) (S i ∩ Y) ∧ ∀ z ∈ (S i ∩ Y : Set Plane), b i z ≠ 0) ∧
  (∀ z ∈ Y, z ∈ S 0 → z ∈ S 1 → c₀₁ * b 1 z / b 0 z = 1) ∧
  (∀ z ∈ Y, z ∈ S 1 → z ∈ S 2 → c₁₂ * b 2 z / b 1 z = 1) ∧
  ∀ z ∈ Y, z ∈ S 0 → z ∈ S 2 → c₀₂ * b 2 z / b 0 z = 1

/-- The part of the way from angle 195 to angle 285 that is done at the angle `t`. -/
noncomputable def part (t : ℝ) : ℝ := max 0 (min 1 ((t - 195) / 90))

theorem part_continuous : Continuous part := by unfold part; fun_prop

theorem part_mem (t : ℝ) : 0 ≤ part t ∧ part t ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- For two numbers with the same sign there is a continuous function without zeros on the third
sector that is the first number where it meets the second sector, and the second number where it
meets the first sector. -/
theorem exists_slow {p q : ℝ} (h : 0 < p * q) : ∃ b : Plane → ℝ, ContinuousOn b (S 2) ∧
    (∀ z ∈ S 2, b z ≠ 0) ∧ (∀ z ∈ S 1, z ∈ S 2 → b z = p) ∧ ∀ z ∈ S 0, z ∈ S 2 → b z = q := by
  classical
  obtain ⟨g, ⟨hc, hg⟩, hJ⟩ := exists_angle (a := 165) (b := 315) (by norm_num)
  have hc' : Continuous fun z : S 2 => p + (q - p) * part (g z) :=
    continuous_const.add (continuous_const.mul (part_continuous.comp hc))
  let b : Plane → ℝ := fun z => if hz : z ∈ S 2 then p + (q - p) * part (g ⟨z, hz⟩) else 0
  have hb (z) (hz : z ∈ S 2) : b z = p + (q - p) * part (g ⟨z, hz⟩) := dite_eq_left hz
  have same {z : Plane} (hz : z ∈ S 2) {t : ℝ} (ht : t ∈ Set.Ioo 165 315)
      (e : z.1 = polar ‖z.1‖ t) : g ⟨z, hz⟩ = t :=
    angle_unique (a := 165) (b := 315) (by norm_num) (hg ⟨z, hz⟩) e (hJ _) ht
  refine ⟨b, ?_, fun z hz => ?_, fun z h1 h2 => ?_, fun z h0 h2 => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact hc'.congr fun z => (hb z.1 z.2).symm
  · rw [hb z hz]
    obtain ⟨l0, l1⟩ := part_mem (g ⟨z, hz⟩)
    generalize part (g ⟨z, hz⟩) = l at l0 l1
    rcases mul_pos_iff.1 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · rcases l0.eq_or_lt with rfl | l0
      · simpa using hp.ne'
      · have := mul_pos l0 hq
        have := mul_nonneg (sub_nonneg.2 l1) hp.le
        exact ne_of_gt (by nlinarith)
    · rcases l0.eq_or_lt with rfl | l0
      · simpa using hp.ne
      · have := mul_neg_of_pos_of_neg l0 hq
        have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 l1) hp.le
        exact ne_of_lt (by nlinarith)
  · obtain ⟨t, ht, e⟩ := mem_sector.1 (inter12.le (⟨h1, h2⟩ : z ∈ S 1 ⊓ S 2))
    have h0 : part t = 0 := max_eq_left ((min_le_right _ _).trans (by linarith [ht.2]))
    rw [hb z h2, same h2 ⟨ht.1, by linarith [ht.2]⟩ e, h0, mul_zero, add_zero]
  · obtain ⟨t, ht, e⟩ := mem_sector.1 (inter02.le (⟨h0, h2⟩ : z ∈ S 0 ⊓ S 2))
    have h0 : part t = 1 := by
      rw [part, min_eq_left (by linarith [ht.1]), max_eq_right zero_le_one]
    rw [hb z h2, same h2 ⟨by linarith [ht.1], ht.2⟩ e, h0]
    ring

/-- If the product of the three factors is positive, they can be made 1, with constant functions on
the first two sets. -/
theorem exists_removes (Y : Set Plane) {c₀₁ c₁₂ c₀₂ : ℝ} (h : 0 < c₀₁ * c₁₂ * c₀₂) :
    ∃ b, Removes Y c₀₁ c₁₂ c₀₂ b ∧ (∀ z, b 0 z = 1) ∧ (∀ z, b 1 z = 1 / c₀₁) ∧
      (∀ z ∈ S 1, z ∈ S 2 → b 2 z = 1 / (c₀₁ * c₁₂)) ∧ ∀ z ∈ S 0, z ∈ S 2 → b 2 z = 1 / c₀₂ := by
  have h1 : c₀₁ ≠ 0 := by rintro rfl; simp at h
  have h2 : c₁₂ ≠ 0 := by rintro rfl; simp at h
  have h3 : c₀₂ ≠ 0 := by rintro rfl; simp at h
  obtain ⟨b, hc, hb, hp, hq⟩ := exists_slow (p := 1 / (c₀₁ * c₁₂)) (q := 1 / c₀₂)
    (by rw [div_mul_div_comm, one_mul]; positivity)
  refine ⟨![fun _ => 1, fun _ => 1 / c₀₁, b], ⟨fun i => ?_, fun z _ _ _ => ?_, fun z _ z1 z2 => ?_,
    fun z _ z0 z2 => ?_⟩, fun _ => rfl, fun _ => rfl, hp, hq⟩
  · fin_cases i
    · exact ⟨continuousOn_const, fun _ _ => one_ne_zero⟩
    · exact ⟨continuousOn_const, fun _ _ => one_div_ne_zero h1⟩
    · exact ⟨hc.mono Set.inter_subset_left, fun z hz => hb z hz.1⟩
  · change c₀₁ * (1 / c₀₁) / 1 = 1
    field_simp
  · change c₁₂ * b z / (1 / c₀₁) = 1
    rw [hp z z1 z2]
    field_simp
  · change c₀₂ * b z / 1 = 1
    rw [hq z z0 z2]
    field_simp

theorem pt_continuous : Continuous pt :=
  Continuous.subtype_mk (by unfold polar; fun_prop) _

/-- A continuous function without zeros has the same sign at any two points of an arc. -/
theorem same_sign {Y : Set Plane} (hY : ∀ t, pt t ∈ Y) {a b : ℝ} {f : Plane → ℝ}
    (hf : ContinuousOn f (sector a b ∩ Y)) (h0 : ∀ z ∈ (sector a b ∩ Y : Set Plane), f z ≠ 0)
    {s t : ℝ} (hs : s ∈ Set.Ioo a b) (ht : t ∈ Set.Ioo a b) : 0 < f (pt s) * f (pt t) := by
  have maps : Set.MapsTo pt (Set.Ioo a b) (sector a b ∩ Y) := fun t ht => ⟨pt_mem ht, hY t⟩
  have hc : ContinuousOn (fun t => f (pt t)) (Set.Ioo a b) :=
    hf.comp pt_continuous.continuousOn maps
  have hi := isPreconnected_Ioo.image _ hc
  by_contra hn
  have hz : (0 : ℝ) ∈ (fun t => f (pt t)) '' Set.Ioo a b := by
    rcases mul_nonpos_iff.1 (not_lt.1 hn) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hi.ordConnected.out ⟨t, ht, rfl⟩ ⟨s, hs, rfl⟩ ⟨h2, h1⟩
    · exact hi.ordConnected.out ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩ ⟨h1, h2⟩
  obtain ⟨r, hr, e⟩ := hz
  exact h0 _ (maps hr) e

theorem pt_300 : pt 300 = pt (-60) :=
  Subtype.ext ((polar_eq_polar_iff one_pos).2 ⟨1, by norm_num⟩)

/-- If the factors can be made 1, their product is positive. -/
theorem Removes.pos {Y : Set Plane} (hY : ∀ t, pt t ∈ Y) {c₀₁ c₁₂ c₀₂ : ℝ} {b : Fin 3 → Plane → ℝ}
    (h : Removes Y c₀₁ c₁₂ c₀₂ b) : 0 < c₀₁ * c₁₂ * c₀₂ := by
  obtain ⟨hb, h01, h12, h02⟩ := h
  obtain ⟨p1, p2, p3⟩ := overlap_points
  have s0 := same_sign hY (a := -75) (b := 75) (hb 0).1 (hb 0).2 (s := 60) (t := -60)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have s1 := same_sign hY (a := 45) (b := 195) (hb 1).1 (hb 1).2 (s := 60) (t := 180)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have s2 := same_sign hY (a := 165) (b := 315) (hb 2).1 (hb 2).2 (s := 180) (t := 300)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have e1 := h01 _ (hY 60) p1.1 p1.2
  have e2 := h12 _ (hY 180) p2.1 p2.2
  have e3 := h02 _ (hY 300) p3.1 p3.2
  rw [← pt_300] at s0
  have e1 := eq_of_div_eq_one e1
  have e2 := eq_of_div_eq_one e2
  have e3 := eq_of_div_eq_one e3
  have key : c₀₁ * c₁₂ * c₀₂ * ((b 1 (pt 60) * b 1 (pt 180)) * (b 2 (pt 180) * b 2 (pt 300))) =
      (b 0 (pt 60) * b 0 (pt 300)) * (b 1 (pt 180) * b 1 (pt 180)) := by
    rw [← e1, ← e3]
    linear_combination c₀₁ * b 1 (pt 60) * (c₀₂ * b 2 (pt 300)) * b 1 (pt 180) * e2
  have hr : 0 < (b 0 (pt 60) * b 0 (pt 300)) * (b 1 (pt 180) * b 1 (pt 180)) :=
    mul_pos s0 (mul_self_pos.2 fun h => by simp [h] at s1)
  rw [← key] at hr
  exact pos_of_mul_pos_left hr (mul_pos s1 s2).le

/-- The claim `m2`. -/
theorem certificate :
    -- (a) constant corrections do not change `c₀₁ c₁₂ / c₀₂`, and they cannot make 1, 1, 2 all 1
    ((∀ c₀₁ c₁₂ c₀₂ b₀ b₁ b₂ : ℝ, c₀₁ ≠ 0 → c₁₂ ≠ 0 → c₀₂ ≠ 0 → b₀ ≠ 0 → b₁ ≠ 0 → b₂ ≠ 0 →
        (c₀₁ * b₁ / b₀) * (c₁₂ * b₂ / b₁) / (c₀₂ * b₂ / b₀) = c₀₁ * c₁₂ / c₀₂) ∧
      ¬∃ b₀ b₁ b₂ : ℝ, b₀ ≠ 0 ∧ b₁ ≠ 0 ∧ b₂ ≠ 0 ∧
        1 * b₁ / b₀ = 1 ∧ 1 * b₂ / b₁ = 1 ∧ 2 * b₂ / b₀ = 1) ∧
    -- the sectors `S i` consist of the points with an angle between the given bounds, and on the
    -- circle they leave the arcs with these bounds
    ((∀ z, z ∈ S 0 ↔ ∃ r > 0, ∃ t ∈ Set.Ioo (-75 : ℝ) 75, z.1 = polar r t) ∧
      (∀ z, z ∈ S 1 ↔ ∃ r > 0, ∃ t ∈ Set.Ioo (45 : ℝ) 195, z.1 = polar r t) ∧
      (∀ z, z ∈ S 2 ↔ ∃ r > 0, ∃ t ∈ Set.Ioo (165 : ℝ) 315, z.1 = polar r t) ∧
      (S 0 ∩ circle : Set Plane) = pt '' Set.Ioo (-75) 75 ∧
      (S 1 ∩ circle : Set Plane) = pt '' Set.Ioo 45 195 ∧
      (S 2 ∩ circle : Set Plane) = pt '' Set.Ioo 165 315) ∧
    -- for the sectors of the plane without 0 and for the arcs of the circle:
    ∀ Y : Set Plane, Y = Set.univ ∨ Y = circle →
      -- (b) for 1, 1, 2 there are continuous corrections without zeros, with these values
      (∃ b, Removes Y 1 1 2 b ∧ (∀ z ∈ (S 0 ∩ Y : Set Plane), b 0 z = 1) ∧
        (∀ z ∈ (S 1 ∩ Y : Set Plane), b 1 z = 1) ∧
        (∀ z ∈ Y, z ∈ S 1 → z ∈ S 2 → b 2 z = 1) ∧
        ∀ z ∈ Y, z ∈ S 0 → z ∈ S 2 → b 2 z = 1 / 2) ∧
      -- (c) in general there are such corrections exactly if the product is positive
      (∀ c₀₁ c₁₂ c₀₂ : ℝ, c₀₁ ≠ 0 → c₁₂ ≠ 0 → c₀₂ ≠ 0 →
        ((∃ b, Removes Y c₀₁ c₁₂ c₀₂ b) ↔ 0 < c₀₁ * c₁₂ * c₀₂)) ∧
      -- a single factor -1 cannot be removed
      (¬∃ b, Removes Y (-1) 1 1 b) ∧ (¬∃ b, Removes Y 1 (-1) 1 b) ∧ ¬∃ b, Removes Y 1 1 (-1) b := by
  have arc (a b : ℝ) : (sector a b ∩ circle : Set Plane) = pt '' Set.Ioo a b := by
    ext z
    constructor
    · rintro ⟨hz, h1⟩
      obtain ⟨t, ht, e⟩ := mem_sector.1 hz
      rw [show ‖z.1‖ = 1 from h1] at e
      exact ⟨t, ht, Subtype.ext e.symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨pt_mem ht, norm_polar one_pos t⟩
  refine ⟨⟨fun c₀₁ c₁₂ c₀₂ b₀ b₁ b₂ h1 h2 h3 h4 h5 h6 => by field_simp, ?_⟩,
    ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, arc _ _, arc _ _, arc _ _⟩,
    fun Y hY' => ?_⟩
  · rintro ⟨b₀, b₁, b₂, h0, h1, h2, e1, e2, e3⟩
    have e1 := eq_of_div_eq_one e1
    have e2 := eq_of_div_eq_one e2
    have e3 := eq_of_div_eq_one e3
    exact h2 (by linarith)
  have hY (t : ℝ) : pt t ∈ Y := by
    rcases hY' with rfl | rfl
    · trivial
    · exact norm_polar one_pos t
  refine ⟨?_, fun c₀₁ c₁₂ c₀₂ _ _ _ => ⟨fun ⟨b, hb⟩ => hb.pos hY, fun h =>
    (exists_removes Y h).imp fun _ h => h.1⟩, ?_, ?_, ?_⟩
  · obtain ⟨b, hb, h0, h1, h12, h02⟩ := exists_removes Y (c₀₁ := 1) (c₁₂ := 1) (c₀₂ := 2)
      (by norm_num)
    exact ⟨b, hb, fun z _ => h0 z, fun z _ => (h1 z).trans (by norm_num),
      fun z _ z1 z2 => (h12 z z1 z2).trans (by norm_num), fun z _ => h02 z⟩
  all_goals
    rintro ⟨b, hb⟩
    have := hb.pos hY
    norm_num at this

end Arche.Developments.PaperRings.Claim2
