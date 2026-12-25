import Arche.Developments.TwoClimbers.Claim4

set_option autoImplicit false

namespace Arche.Developments.TwoClimbers.Claim3

/-!
Certificate for the claim `m3` of `dev.top.limits.pushout.factor.two-climbers`, stated in the section
"Two discs" and its pause.

`GluedCircle.S1` is the unit circle in the plane `ℝ × ℝ`. The disc, the circle and the sphere have the
topology of a part of the plane or of the space `ℝ × ℝ × ℝ`.
-/

open Set Function Topology
open Arche.Lessons.First.W4Topology
open Arche.Lessons.First.W4Topology.GluedCircle (I S1 glued quotient_of_compact)
open Arche.Developments.TwoClimbers.Claim4 (seam Glued left right recognise ker_of_injective)

/-- The disc of all `(x, y)` with `x² + y² ≤ 1`. -/
abbrev D : Type := {p : ℝ × ℝ // p.1 ^ 2 + p.2 ^ 2 ≤ 1}

/-- The unit sphere, all `(x, y, z)` with `x² + y² + z² = 1`. -/
abbrev Sphere : Type := {p : ℝ × ℝ × ℝ // p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1}

/-- The circle as the rim of the disc. -/
def rim (z : S1) : D := ⟨z.1, le_of_eq z.2⟩

/-- A point of the disc lies on the rim. -/
def OnRim (p : D) : Prop := p.1.1 ^ 2 + p.1.2 ^ 2 = 1

theorem continuous_rim : Continuous rim := continuous_subtypeVal.subtype_mk _

theorem onRim_rim (z : S1) : OnRim (rim z) := z.2

theorem onRim_iff (p : D) : OnRim p ↔ ∃ z, rim z = p :=
  ⟨fun h => ⟨⟨p.1, h⟩, rfl⟩, by rintro ⟨z, rfl⟩; exact onRim_rim z⟩

/-- The point `r z` of the disc, for `0 ≤ r ≤ 1` and `z` on the circle. -/
def scale (q : I × S1) : D :=
  ⟨((q.1 : ℝ) * q.2.1.1, (q.1 : ℝ) * q.2.1.2), by
    have h : q.2.1.1 ^ 2 + q.2.1.2 ^ 2 = 1 := q.2.2
    have h0 := q.1.2.1
    have h1 := q.1.2.2
    calc ((q.1 : ℝ) * q.2.1.1) ^ 2 + ((q.1 : ℝ) * q.2.1.2) ^ 2
        = (q.1 : ℝ) ^ 2 * (q.2.1.1 ^ 2 + q.2.1.2 ^ 2) := by ring
      _ ≤ 1 := by rw [h]; nlinarith⟩

theorem continuous_scale : Continuous scale := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

theorem scale_sq (q : I × S1) : (scale q).1.1 ^ 2 + (scale q).1.2 ^ 2 = (q.1 : ℝ) ^ 2 := by
  have h : q.2.1.1 ^ 2 + q.2.1.2 ^ 2 = 1 := q.2.2
  calc ((q.1 : ℝ) * q.2.1.1) ^ 2 + ((q.1 : ℝ) * q.2.1.2) ^ 2
      = (q.1 : ℝ) ^ 2 * (q.2.1.1 ^ 2 + q.2.1.2 ^ 2) := by ring
    _ = _ := by rw [h, mul_one]

theorem surjective_scale : Surjective scale := by
  intro p
  have hn : 0 ≤ p.1.1 ^ 2 + p.1.2 ^ 2 := by positivity
  have hs := Real.sq_sqrt hn
  by_cases h : √(p.1.1 ^ 2 + p.1.2 ^ 2) = 0
  · have h0 : p.1.1 ^ 2 + p.1.2 ^ 2 = 0 := by rw [← hs, h]; norm_num
    have hx : p.1.1 = 0 := by nlinarith [sq_nonneg p.1.1, sq_nonneg p.1.2]
    have hy : p.1.2 = 0 := by nlinarith [sq_nonneg p.1.1, sq_nonneg p.1.2]
    refine ⟨(0, ⟨(1, 0), by simp [S1]⟩), Subtype.ext (Prod.ext ?_ ?_)⟩ <;> simp [scale, hx, hy]
  · refine ⟨(⟨√(p.1.1 ^ 2 + p.1.2 ^ 2), Real.sqrt_nonneg _, Real.sqrt_le_one.2 p.2⟩,
      ⟨(p.1.1 / √(p.1.1 ^ 2 + p.1.2 ^ 2), p.1.2 / √(p.1.1 ^ 2 + p.1.2 ^ 2)), ?_⟩),
      Subtype.ext (Prod.ext (mul_div_cancel₀ _ h) (mul_div_cancel₀ _ h))⟩
    change (p.1.1 / _) ^ 2 + (p.1.2 / _) ^ 2 = 1
    rw [div_pow, div_pow, ← add_div, hs, div_self]
    exact fun h' => h (by rw [h', Real.sqrt_zero])

instance : CompactSpace S1 := GluedCircle.surjective_e₀.compactSpace GluedCircle.continuous_e₀
instance : CompactSpace D := surjective_scale.compactSpace continuous_scale

/-- The first disc goes to the upper half of the sphere. -/
noncomputable def upper (p : D) : Sphere :=
  ⟨(p.1.1, p.1.2, √(1 - p.1.1 ^ 2 - p.1.2 ^ 2)), by
    have := Real.sq_sqrt (show 0 ≤ 1 - p.1.1 ^ 2 - p.1.2 ^ 2 by linarith [p.2])
    dsimp only
    linarith⟩

/-- The second disc goes to the lower half. -/
noncomputable def lower (p : D) : Sphere :=
  ⟨(p.1.1, p.1.2, -√(1 - p.1.1 ^ 2 - p.1.2 ^ 2)), by
    have := Real.sq_sqrt (show 0 ≤ 1 - p.1.1 ^ 2 - p.1.2 ^ 2 by linarith [p.2])
    dsimp only
    rw [neg_sq]
    linarith⟩

theorem continuous_upper : Continuous upper := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

theorem continuous_lower : Continuous lower := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

theorem injective_upper : Injective upper := fun p q h => by
  have h1 := congrArg (fun s : Sphere => s.1.1) h
  have h2 := congrArg (fun s : Sphere => s.1.2.1) h
  exact Subtype.ext (Prod.ext h1 h2)

theorem injective_lower : Injective lower := fun p q h => by
  have h1 := congrArg (fun s : Sphere => s.1.1) h
  have h2 := congrArg (fun s : Sphere => s.1.2.1) h
  exact Subtype.ext (Prod.ext h1 h2)

/-- A point of the first disc and one of the second have the same image only if they are the same rim
point. -/
theorem upper_eq_lower (p q : D) : upper p = lower q ↔ p = q ∧ OnRim p := by
  constructor
  · intro h
    have h1 : p.1.1 = q.1.1 := congrArg (fun s : Sphere => s.1.1) h
    have h2 : p.1.2 = q.1.2 := congrArg (fun s : Sphere => s.1.2.1) h
    have h3 : √(1 - p.1.1 ^ 2 - p.1.2 ^ 2) = -√(1 - q.1.1 ^ 2 - q.1.2 ^ 2) :=
      congrArg (fun s : Sphere => s.1.2.2) h
    refine ⟨Subtype.ext (Prod.ext h1 h2), ?_⟩
    rw [← h1, ← h2] at h3
    have h4 : √(1 - p.1.1 ^ 2 - p.1.2 ^ 2) = 0 := by linarith
    have h5 := (Real.sqrt_eq_zero (by linarith [p.2])).1 h4
    change p.1.1 ^ 2 + p.1.2 ^ 2 = 1
    linarith
  · rintro ⟨rfl, h⟩
    have h : p.1.1 ^ 2 + p.1.2 ^ 2 = 1 := h
    have h0 : 1 - p.1.1 ^ 2 - p.1.2 ^ 2 = 0 := by linarith
    apply Subtype.ext
    simp only [upper, lower, h0, Real.sqrt_zero, neg_zero]

theorem halves_cover (s : Sphere) : (∃ p, upper p = s) ∨ ∃ p, lower p = s := by
  obtain ⟨⟨x, y, z⟩, h⟩ := s
  have h : x ^ 2 + y ^ 2 + z ^ 2 = 1 := h
  have e : 1 - x ^ 2 - y ^ 2 = z ^ 2 := by linarith
  have hd : x ^ 2 + y ^ 2 ≤ 1 := by nlinarith [sq_nonneg z]
  rcases le_total 0 z with hz | hz
  · refine Or.inl ⟨⟨(x, y), hd⟩, Subtype.ext ?_⟩
    simp only [upper, e, Real.sqrt_sq hz]
  · refine Or.inr ⟨⟨(x, y), hd⟩, Subtype.ext ?_⟩
    simp only [lower, e, Real.sqrt_sq_eq_abs, abs_of_nonpos hz, neg_neg]

/-! ### The purse -/

/-- The map `(x, y) ↦ (2x√(1 - r²), 2y√(1 - r²), 2r² - 1)` with `r² = x² + y²`. -/
noncomputable def purse (p : D) : Sphere :=
  ⟨(2 * p.1.1 * √(1 - (p.1.1 ^ 2 + p.1.2 ^ 2)), 2 * p.1.2 * √(1 - (p.1.1 ^ 2 + p.1.2 ^ 2)),
    2 * (p.1.1 ^ 2 + p.1.2 ^ 2) - 1), by
    have h := Real.sq_sqrt (show 0 ≤ 1 - (p.1.1 ^ 2 + p.1.2 ^ 2) by linarith [p.2])
    dsimp only
    linear_combination 4 * (p.1.1 ^ 2 + p.1.2 ^ 2) * h⟩

theorem continuous_purse : Continuous purse := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

theorem purse_rim {p : D} (h : OnRim p) : purse p = ⟨(0, 0, 1), by norm_num⟩ := by
  have h : p.1.1 ^ 2 + p.1.2 ^ 2 = 1 := h
  apply Subtype.ext
  simp only [purse, h, sub_self, Real.sqrt_zero, mul_zero]
  norm_num

theorem purse_eq_iff (p q : D) : purse p = purse q ↔ p = q ∨ (OnRim p ∧ OnRim q) := by
  constructor
  · intro h
    have h1 : 2 * p.1.1 * √(1 - (p.1.1 ^ 2 + p.1.2 ^ 2)) =
        2 * q.1.1 * √(1 - (q.1.1 ^ 2 + q.1.2 ^ 2)) := congrArg (fun s : Sphere => s.1.1) h
    have h2 : 2 * p.1.2 * √(1 - (p.1.1 ^ 2 + p.1.2 ^ 2)) =
        2 * q.1.2 * √(1 - (q.1.1 ^ 2 + q.1.2 ^ 2)) := congrArg (fun s : Sphere => s.1.2.1) h
    have h3 : 2 * (p.1.1 ^ 2 + p.1.2 ^ 2) - 1 = 2 * (q.1.1 ^ 2 + q.1.2 ^ 2) - 1 :=
      congrArg (fun s : Sphere => s.1.2.2) h
    have h4 : q.1.1 ^ 2 + q.1.2 ^ 2 = p.1.1 ^ 2 + p.1.2 ^ 2 := by linarith
    by_cases hp : OnRim p
    · exact Or.inr ⟨hp, h4.trans hp⟩
    · left
      have hlt : p.1.1 ^ 2 + p.1.2 ^ 2 < 1 := lt_of_le_of_ne p.2 hp
      have hs : √(1 - (p.1.1 ^ 2 + p.1.2 ^ 2)) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
      rw [h4] at h1 h2
      have h5 := mul_right_cancel₀ hs h1
      have h6 := mul_right_cancel₀ hs h2
      exact Subtype.ext (Prod.ext (by linarith) (by linarith))
  · rintro (rfl | ⟨hp, hq⟩)
    · rfl
    · rw [purse_rim hp, purse_rim hq]

theorem surjective_purse : Surjective purse := by
  rintro ⟨⟨a, b, c⟩, h⟩
  have h : a ^ 2 + b ^ 2 + c ^ 2 = 1 := h
  by_cases hc : c = 1
  · subst hc
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    subst ha hb
    exact ⟨⟨(1, 0), by norm_num⟩, purse_rim (show (1 : ℝ) ^ 2 + 0 ^ 2 = 1 by norm_num)⟩
  · have hc1 : c < 1 := lt_of_le_of_ne (by nlinarith [sq_nonneg a, sq_nonneg b]) hc
    have hm : 0 < (1 - c) / 2 := by linarith
    have hs := Real.sq_sqrt hm.le
    have h0 : √((1 - c) / 2) ≠ 0 := (Real.sqrt_pos.2 hm).ne'
    have hr : (a / (2 * √((1 - c) / 2))) ^ 2 + (b / (2 * √((1 - c) / 2))) ^ 2 = (1 + c) / 2 := by
      rw [div_pow, div_pow, ← add_div, mul_pow, hs, div_eq_iff (by linarith)]
      linarith
    have he : 1 - (1 + c) / 2 = (1 - c) / 2 := by ring
    refine ⟨⟨(a / (2 * √((1 - c) / 2)), b / (2 * √((1 - c) / 2))), ?_⟩, Subtype.ext ?_⟩
    · dsimp only
      rw [hr]
      linarith
    · simp only [purse, hr, he]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · dsimp only; field_simp
      · dsimp only; field_simp
      · dsimp only; ring

/-- The smallest equivalence relation on the disc for which any two rim points are equivalent. -/
def closed : Setoid D := Relation.EqvGen.setoid fun p q => OnRim p ∧ OnRim q

theorem closed_iff (p q : D) : closed p q ↔ purse p = purse q := by
  constructor
  · intro h
    induction h with
    | rel _ _ h => exact (purse_eq_iff _ _).2 (Or.inr h)
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  · rw [purse_eq_iff]
    rintro (rfl | h)
    exacts [closed.refl _, .rel _ _ h]

/-- `m3`. The gluing of two discs is `Claim4.Glued rim rim`, the disjoint union of the two modulo the
smallest equivalence relation that relates each rim point of the first disc to the same rim point of
the second. -/
theorem certificate :
    -- two discs glued along their rims
    ((∀ p : D, (upper p : ℝ × ℝ × ℝ) = (p.1.1, p.1.2, √(1 - p.1.1 ^ 2 - p.1.2 ^ 2))) ∧
      (∀ p : D, (lower p : ℝ × ℝ × ℝ) = (p.1.1, p.1.2, -√(1 - p.1.1 ^ 2 - p.1.2 ^ 2))) ∧
      Continuous upper ∧ Continuous lower ∧
      (∀ s : Sphere, (∃ p, upper p = s) ∨ ∃ p, lower p = s) ∧
      Injective upper ∧ Injective lower ∧ (∀ p q, upper p = lower q ↔ p = q ∧ OnRim p) ∧
      CompactSpace (D ⊕ D) ∧
      ∃ k : Glued rim rim ≃ₜ Sphere, (∀ p, k (left rim rim p) = upper p) ∧
        ∀ p, k (right rim rim p) = lower p) ∧
    -- one disc whose rim is glued to one point
    ((∀ p : D, (purse p : ℝ × ℝ × ℝ) =
        (2 * p.1.1 * √(1 - (p.1.1 ^ 2 + p.1.2 ^ 2)), 2 * p.1.2 * √(1 - (p.1.1 ^ 2 + p.1.2 ^ 2)),
          2 * (p.1.1 ^ 2 + p.1.2 ^ 2) - 1)) ∧
      Continuous purse ∧ Surjective purse ∧
      (∀ p, OnRim p → (purse p : ℝ × ℝ × ℝ) = (0, 0, 1)) ∧
      (∀ p q, p ≠ q → (purse p = purse q ↔ OnRim p ∧ OnRim q)) ∧
      ∃ k : Quotient closed ≃ₜ Sphere, ∀ p, k (Quotient.mk closed p) = purse p) ∧
    -- the same as a gluing of one point and the disc along the circle
    ∃ k : Glued (fun _ : S1 => PUnit.unit.{1}) rim ≃ₜ Sphere, ∀ p, k (right _ rim p) = purse p := by
  refine ⟨⟨fun _ => rfl, fun _ => rfl, continuous_upper, continuous_lower, halves_cover,
    injective_upper, injective_lower, upper_eq_lower, inferInstance, ?_⟩, ⟨fun _ => rfl,
    continuous_purse, surjective_purse, fun p hp => by rw [purse_rim hp],
    fun p q hne => (purse_eq_iff p q).trans (or_iff_right hne),
    glued (quotient_of_compact continuous_purse surjective_purse) closed closed_iff⟩, ?_⟩
  · refine recognise continuous_upper continuous_lower
      (fun z => (upper_eq_lower _ _).2 ⟨rfl, onRim_rim z⟩) halves_cover
      (ker_of_injective injective_upper injective_lower fun p q h => ?_)
    obtain ⟨rfl, hp⟩ := (upper_eq_lower p q).1 h
    obtain ⟨z, hz⟩ := (onRim_iff p).1 hp
    exact ⟨z, hz, hz⟩
  · let top : Sphere := ⟨(0, 0, 1), by norm_num⟩
    -- on the rim the map has the value `top`, and nowhere else
    have ht (p : D) (h : top = purse p) : ∃ z, rim z = p := by
      have h1 : purse (rim ⟨(1, 0), by simp [S1]⟩) = purse p := (purse_rim (onRim_rim _)).trans h
      rcases (purse_eq_iff _ _).1 h1 with h | h
      exacts [⟨_, h⟩, (onRim_iff p).1 h.2]
    have hker (p q : PUnit.{1} ⊕ D) (h : Sum.elim (fun _ => top) purse p =
        Sum.elim (fun _ => top) purse q) : seam (fun _ : S1 => PUnit.unit.{1}) rim p q := by
      let sm := seam (fun _ : S1 => PUnit.unit.{1}) rim
      have key (z : S1) := Claim4.seam_rel (fun _ : S1 => PUnit.unit.{1}) rim z
      rcases p with _ | p <;> rcases q with _ | q
      · exact sm.refl _
      · obtain ⟨z, rfl⟩ := ht q h
        exact key z
      · obtain ⟨z, rfl⟩ := ht p h.symm
        exact sm.symm (key z)
      · rcases (purse_eq_iff p q).1 h with rfl | ⟨hp, hq⟩
        · exact sm.refl _
        · obtain ⟨z, rfl⟩ := (onRim_iff p).1 hp
          obtain ⟨z', rfl⟩ := (onRim_iff q).1 hq
          exact sm.trans (sm.symm (key z)) (key z')
    obtain ⟨k, -, hk⟩ := recognise (f := fun _ : S1 => PUnit.unit.{1}) (g := rim)
      (a := fun _ => top) (b := purse) continuous_const continuous_purse
      (fun z => (purse_rim (onRim_rim z)).symm) (fun w => Or.inr (surjective_purse w)) hker
    exact ⟨k, hk⟩

end Arche.Developments.TwoClimbers.Claim3
