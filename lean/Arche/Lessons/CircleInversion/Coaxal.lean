import Arche.Lessons.CircleInversion.Touching

/-! geo.inversion.coaxal.proof: pencils of circles by the form on a plane. -/

noncomputable section
namespace Arche.Lessons.CircleInversion.Coaxal

open Complex OnePoint Shared Touching
open scoped ComplexConjugate

/-! ### Step 1, part (a) -/

/-- The inversion in the unit circle around `x`. -/
abbrev unitAt (x : ℂ) : E := vec x 1

lemma unitAt_oriented (x : ℂ) : Oriented (unitAt x) := vec_oriented x one_ne_zero

lemma invVec_unitAt (x : ℂ) : invVec (unitAt x) = inv x 1 := by simp [invVec, unitAt, vec]

/-- A point of the first circle that is finite and not on the second one. -/
lemma exists_off {v₁ v₂ : E} (h1 : Oriented v₁) (h2 : Oriented v₂) (hK : K v₁ ≠ K v₂) :
    ∃ x : ℂ, (x : Plane) ∈ K v₁ ∧ (x : Plane) ∉ K v₂ := by
  by_contra h
  push Not at h
  exact hK ((K_eq_iff h1 h2).mpr (eq_or_neg_of_subset h1 h2 h))

/-- A line and a circle: the common points are counted by the distance over the radius. -/
lemma count_line_circle {v₁ v₂ : E} (h1 : Oriented v₁) (h2 : Oriented v₂) (k1 : v₁.1 = 0)
    (k2 : v₂.1 ≠ 0) :
    (|form v₁ v₂| < 1 → (K v₁ ∩ K v₂).encard = 2) ∧ (|form v₁ v₂| = 1 → (K v₁ ∩ K v₂).encard = 1) ∧
      (1 < |form v₁ v₂| → (K v₁ ∩ K v₂).encard = 0) := by
  obtain ⟨a, s, hs, e⟩ : ∃ (a : ℂ) (s : ℝ), s ≠ 0 ∧ v₂ = vec a s :=
    ⟨_, _, by simpa using k2, (vec_of_pos h2 k2).symm⟩
  subst e
  rw [oriented_iff, k1] at h1
  set w := v₁.2.1 with hw
  set m := v₁.2.2 with hm
  -- the signed distance of the centre from the line
  set d := w.re * a.re + w.im * a.im - m / 2 with hd
  have hg : form v₁ (vec a s) = d / s := by
    rw [form_eq, k1]; simp [vec, ← hw, ← hm]; rw [hd]; field_simp
  -- the points of the line, counted from the foot of the perpendicular through the centre
  let pt : ℝ → ℂ := fun t => ⟨a.re - d * w.re - t * w.im, a.im - d * w.im + t * w.re⟩
  have hpt : Function.Injective pt := by
    intro t t' ht
    have e1 := congrArg re ht
    have e2 := congrArg im ht
    simp only [pt] at e1 e2
    linear_combination w.re * e2 - w.im * e1 - (t - t') * h1
  have param (z : Plane) : z ∈ K v₁ ∩ K (vec a s) ↔ ∃ t : ℝ, t ^ 2 = s ^ 2 - d ^ 2 ∧ z = pt t := by
    constructor
    · rintro ⟨z1, z2⟩
      induction z using OnePoint.rec with
      | infty => rw [mem_K, form_p_infty] at z2; simp [vec, hs] at z2
      | coe x =>
        rw [mem_K, form_p_coe, k1, ← hw, ← hm] at z1
        rw [mem_K, form_vec_p _ _ hs, div_eq_zero_iff, or_iff_left (by positivity),
          ← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im] at z2
        refine ⟨w.re * (x.im - a.im) - w.im * (x.re - a.re), ?_, ?_⟩
        · have q : w.re * (x.re - a.re) + w.im * (x.im - a.im) = -d := by rw [hd]; linarith
          linear_combination ((x.re - a.re) ^ 2 + (x.im - a.im) ^ 2) * h1 - z2 -
            ((w.re * (x.re - a.re) + w.im * (x.im - a.im)) - d) * q
        · rw [OnePoint.coe_eq_coe]
          have q : w.re * (x.re - a.re) + w.im * (x.im - a.im) + d = 0 := by rw [hd]; linarith
          apply Complex.ext <;> simp only [pt]
          · linear_combination w.re * q - (x.re - a.re) * h1
          · linear_combination w.im * q - (x.im - a.im) * h1
    · rintro ⟨t, ht, rfl⟩
      rw [Set.mem_inter_iff, mem_K, mem_K, form_p_coe, form_vec_p _ _ hs, k1, ← hw, ← hm,
        ← normSq_eq_norm_sq, normSq_apply]
      simp only [pt, sub_re, sub_im]
      constructor
      · have : w.re * (a.re - d * w.re - t * w.im) + w.im * (a.im - d * w.im + t * w.re) =
            m / 2 := by linear_combination -d * h1 + hd
        linarith
      · rw [div_eq_zero_iff]; left
        linear_combination -(d ^ 2 + t ^ 2) * h1 - ht
  have s2 : 0 < s ^ 2 := by positivity
  have habs : |form v₁ (vec a s)| ^ 2 = d ^ 2 / s ^ 2 := by rw [hg, sq_abs, div_pow]
  have cpt : Function.Injective (fun t => (pt t : Plane)) :=
    OnePoint.coe_injective.comp hpt
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have : d ^ 2 / s ^ 2 < 1 := by rw [← habs]; exact pow_lt_one₀ (abs_nonneg _) h two_ne_zero
    rw [div_lt_one s2] at this
    have pos : 0 < Real.sqrt (s ^ 2 - d ^ 2) := Real.sqrt_pos.mpr (by linarith)
    have : K v₁ ∩ K (vec a s) =
        {(pt (Real.sqrt (s ^ 2 - d ^ 2)) : Plane), (pt (-Real.sqrt (s ^ 2 - d ^ 2)) : Plane)} := by
      ext z
      have sq := Real.sq_sqrt (by linarith : 0 ≤ s ^ 2 - d ^ 2)
      rw [param, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨t, ht, rfl⟩
        rw [← sq, sq_eq_sq_iff_eq_or_eq_neg] at ht
        rcases ht with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨_, sq, rfl⟩
        · exact ⟨_, by rw [neg_sq, sq], rfl⟩
    rw [this, Set.encard_pair]
    exact cpt.ne (by linarith)
  · have : d ^ 2 / s ^ 2 = 1 := by rw [← habs, h, one_pow]
    rw [div_eq_one_iff_eq s2.ne'] at this
    have : K v₁ ∩ K (vec a s) = {(pt 0 : Plane)} := by
      ext z
      rw [param, this, sub_self, Set.mem_singleton_iff]
      constructor
      · rintro ⟨t, ht, rfl⟩; rw [pow_eq_zero_iff two_ne_zero] at ht; rw [ht]
      · rintro rfl; exact ⟨0, by norm_num, rfl⟩
    rw [this, Set.encard_singleton]
  · have : 1 < d ^ 2 / s ^ 2 := by rw [← habs]; exact one_lt_pow₀ h two_ne_zero
    rw [one_lt_div s2] at this
    rw [Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
    intro z hz
    obtain ⟨t, ht, -⟩ := (param z).mp hz
    nlinarith [sq_nonneg t]

lemma count {v₁ v₂ : E} (h1 : Oriented v₁) (h2 : Oriented v₂) (hK : K v₁ ≠ K v₂) :
    (|form v₁ v₂| < 1 → (K v₁ ∩ K v₂).encard = 2) ∧ (|form v₁ v₂| = 1 → (K v₁ ∩ K v₂).encard = 1) ∧
      (1 < |form v₁ v₂| → (K v₁ ∩ K v₂).encard = 0) := by
  obtain ⟨x, x1, x2⟩ := exists_off h1 h2 hK
  have hn := unitAt_oriented x
  have hx : invVec (unitAt x) x = ∞ := by rw [invVec_unitAt, inv_centre]
  have hb := (invVec_invol hn).bijective
  have key := count_line_circle (sigma_oriented hn h1) (sigma_oriented hn h2)
    (by
      have : invVec (unitAt x) x ∈ K (sigma (unitAt x) v₁) := by
        rw [← image_K hn]; exact Set.mem_image_of_mem _ x1
      rw [hx, mem_K, form_p_infty] at this
      linarith)
    (by
      intro h0
      have : (∞ : Plane) ∈ K (sigma (unitAt x) v₂) := by rw [mem_K, form_p_infty, h0]; norm_num
      rw [← hx, ← image_K hn, hb.1.mem_set_image] at this
      exact x2 this)
  rwa [form_sigma hn, ← image_K hn, ← image_K hn, ← Set.image_inter hb.1, hb.1.encard_image] at key

/-! ### Step 2 -/

/-- A vector orthogonal to the vector of a point has a nonnegative square, and it is isotropic only
if it is a multiple of this vector. -/
lemma orthogonal_point (u : E) (z : Plane) (h : form u (p z) = 0) :
    0 ≤ form u u ∧ (form u u = 0 → ∃ t : ℝ, u = t • p z) := by
  induction z using OnePoint.rec with
  | infty =>
    rw [form_p_infty] at h
    have hk : u.1 = 0 := by linarith
    have e : form u u = u.2.1.re ^ 2 + u.2.1.im ^ 2 := by rw [form_eq, hk]; ring
    refine ⟨by rw [e]; positivity, fun h0 => ⟨u.2.2, ?_⟩⟩
    rw [e] at h0
    have r : u.2.1.re = 0 := by nlinarith [sq_nonneg u.2.1.re, sq_nonneg u.2.1.im]
    have i : u.2.1.im = 0 := by nlinarith [sq_nonneg u.2.1.re, sq_nonneg u.2.1.im]
    coords <;> simp [hk, r, i]
  | coe x =>
    rw [form_p_coe] at h
    have hm : u.2.2 = 2 * (u.2.1.re * x.re + u.2.1.im * x.im) - u.1 * (x.re ^ 2 + x.im ^ 2) := by
      linarith
    have e : form u u = (u.2.1.re - u.1 * x.re) ^ 2 + (u.2.1.im - u.1 * x.im) ^ 2 := by
      rw [form_eq, hm]; ring
    refine ⟨by rw [e]; positivity, fun h0 => ⟨u.1, ?_⟩⟩
    rw [e] at h0
    have r : u.2.1.re = u.1 * x.re := by
      nlinarith [sq_nonneg (u.2.1.re - u.1 * x.re), sq_nonneg (u.2.1.im - u.1 * x.im)]
    have i : u.2.1.im = u.1 * x.im := by
      nlinarith [sq_nonneg (u.2.1.re - u.1 * x.re), sq_nonneg (u.2.1.im - u.1 * x.im)]
    coords
    · ring
    · exact r
    · exact i
    · rw [hm, r, i]; ring

/-- Every isotropic vector is a multiple of the vector of a point. -/
lemma exists_point {u : E} (h : form u u = 0) : ∃ (z : Plane) (t : ℝ), u = t • p z := by
  by_cases hk : u.1 = 0
  · obtain ⟨t, ht⟩ := (orthogonal_point u ∞ (by rw [form_p_infty, hk]; norm_num)).2 h
    exact ⟨∞, t, ht⟩
  · exact ⟨_, _, isotropic h hk⟩

/-! ### Step 3, part (c) -/

/-- The plane spanned by two vectors. -/
def P (v₁ v₂ : E) : Set E := {u | ∃ x y : ℝ, u = x • v₁ + y • v₂}

/-- The pencil of two circles. -/
def pencil (v₁ v₂ : E) : Set (Set Plane) := {C | ∃ u ∈ P v₁ v₂, Oriented u ∧ K u = C}

/-- The limiting points: `z` is not on both circles, `p z` lies in the plane, and no member of the
pencil contains `z`. -/
def limiting (v₁ v₂ : E) : Set Plane :=
  {z | ¬(z ∈ K v₁ ∧ z ∈ K v₂) ∧ p z ∈ P v₁ v₂ ∧ ∀ C ∈ pencil v₁ v₂, z ∉ C}

lemma form_comb {v₁ v₂ : E} (h1 : Oriented v₁) (h2 : Oriented v₂) (x y : ℝ) :
    form (x • v₁ + y • v₂) (x • v₁ + y • v₂) = x ^ 2 + 2 * form v₁ v₂ * (x * y) + y ^ 2 := by
  simp only [form_add_left, form_add_right, form_smul_left, form_smul_right, form_comm v₂ v₁,
    show form v₁ v₁ = 1 from h1, show form v₂ v₂ = 1 from h2]
  ring

/-- The vectors are linearly independent. -/
lemma independent {v₁ v₂ : E} (h1 : Oriented v₁) (h2 : Oriented v₂) (hK : K v₁ ≠ K v₂)
    {x y : ℝ} (h : x • v₁ + y • v₂ = 0) : x = 0 ∧ y = 0 := by
  have hy : y = 0 := by
    by_contra hy
    refine hK ((K_eq_iff h1 h2).mpr (eq_or_neg_of_subset h1 h2 fun z hz => ?_))
    have := congrArg (fun u => form u (p z)) h
    simp only [form_add_left, form_smul_left, show form v₁ (p z) = 0 from hz, mul_zero,
      zero_add] at this
    have h0 : form 0 (p (z : Plane)) = 0 := by simp [form_eq]
    rw [h0] at this
    exact (mul_eq_zero.mp this).resolve_left hy
  refine ⟨?_, hy⟩
  rw [hy, zero_smul, add_zero] at h
  refine (smul_eq_zero.mp h).resolve_right ?_
  rintro rfl
  simp [Oriented, form_eq] at h1

/-- The vector `u₀` spanning the vectors of the plane that are orthogonal to `p z`. -/
def u₀ (v₁ v₂ : E) (z : Plane) : E := (form v₂ (p z)) • v₁ + (-form v₁ (p z)) • v₂

lemma u₀_spans {v₁ v₂ : E} {z : Plane} (hz : ¬(z ∈ K v₁ ∧ z ∈ K v₂)) {u : E} (hu : u ∈ P v₁ v₂) :
    form u (p z) = 0 ↔ ∃ t : ℝ, u = t • u₀ v₁ v₂ z := by
  obtain ⟨x, y, rfl⟩ := hu
  rw [form_add_left, form_smul_left, form_smul_left]
  constructor
  · intro h
    by_cases h2 : form v₂ (p z) = 0
    · have h1 : form v₁ (p z) ≠ 0 := fun h1 => hz ⟨h1, h2⟩
      have hx : x = 0 := by rw [h2, mul_zero, add_zero] at h; exact (mul_eq_zero.mp h).resolve_right h1
      refine ⟨-y / form v₁ (p z), ?_⟩
      rw [u₀, h2, hx, smul_add, smul_smul, smul_smul]
      congr 1
      · simp
      · congr 1; field_simp
    · refine ⟨x / form v₂ (p z), ?_⟩
      rw [u₀, smul_add, smul_smul, smul_smul]
      congr 2
      · field_simp
      · field_simp; linarith
  · rintro ⟨t, ht⟩
    have := congrArg (fun u => form u (p z)) ht
    simp only [form_add_left, form_smul_left, u₀] at this
    linear_combination this

lemma u₀_mem (v₁ v₂ : E) (z : Plane) : u₀ v₁ v₂ z ∈ P v₁ v₂ := ⟨_, _, rfl⟩

lemma u₀_ne {v₁ v₂ : E} (h1 : Oriented v₁) (h2 : Oriented v₂) (hK : K v₁ ≠ K v₂) {z : Plane}
    (hz : ¬(z ∈ K v₁ ∧ z ∈ K v₂)) : u₀ v₁ v₂ z ≠ 0 := fun h => by
  obtain ⟨a, b⟩ := independent h1 h2 hK h
  exact hz ⟨neg_eq_zero.mp b, a⟩

lemma smul_mem_P {v₁ v₂ u : E} (t : ℝ) (hu : u ∈ P v₁ v₂) : t • u ∈ P v₁ v₂ := by
  obtain ⟨x, y, rfl⟩ := hu
  exact ⟨t * x, t * y, by rw [smul_add, smul_smul, smul_smul]⟩

/-- A point that is not on both circles: it is on exactly one member and `p z` is not in the plane,
or it is on none and `p z` is in the plane. -/
lemma dichotomy {v₁ v₂ : E} (h1 : Oriented v₁) (h2 : Oriented v₂) (hK : K v₁ ≠ K v₂) {z : Plane}
    (hz : ¬(z ∈ K v₁ ∧ z ∈ K v₂)) :
    ((∃! C, C ∈ pencil v₁ v₂ ∧ z ∈ C) ∧ p z ∉ P v₁ v₂) ∨
      (p z ∈ P v₁ v₂ ∧ ∀ C ∈ pencil v₁ v₂, z ∉ C) := by
  set u := u₀ v₁ v₂ z with hu
  have hne : u ≠ 0 := u₀_ne h1 h2 hK hz
  have orth : form u (p z) = 0 := (u₀_spans hz (u₀_mem _ _ _)).mpr ⟨1, by rw [one_smul]⟩
  obtain ⟨nonneg, iso⟩ := orthogonal_point u z orth
  rcases nonneg.lt_or_eq with hpos | hzero
  · left
    set c := (Real.sqrt (form u u))⁻¹ with hc
    have hc2 : c * c * form u u = 1 := by
      rw [hc, ← mul_inv, Real.mul_self_sqrt nonneg, inv_mul_cancel₀ hpos.ne']
    have ocu : Oriented (c • u) := by
      rw [Oriented, form_smul_left, form_smul_right, ← mul_assoc]; exact hc2
    refine ⟨⟨K (c • u), ⟨⟨c • u, smul_mem_P c (u₀_mem _ _ _), ocu, rfl⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [mem_K, form_smul_left, orth, mul_zero]
    · rintro C ⟨⟨u', hu', o', rfl⟩, hz'⟩
      obtain ⟨t, rfl⟩ := (u₀_spans hz hu').mp hz'
      have ht : t ≠ 0 := by rintro rfl; simp [Oriented, form_eq] at o'
      have hc0 : c ≠ 0 := by rintro h0; rw [h0] at hc2; norm_num at hc2
      ext y
      rw [mem_K, mem_K, form_smul_left, form_smul_left, mul_eq_zero, mul_eq_zero,
        or_iff_right ht, or_iff_right hc0]
    · intro hP
      obtain ⟨t, ht⟩ := (u₀_spans hz hP).mp (form_p_self z)
      have h0 := form_p_self z
      rw [ht, form_smul_left, form_smul_right, ← hu] at h0
      have ht0 : t ≠ 0 := by rintro rfl; rw [zero_smul] at ht; exact p_ne_zero z ht
      have := (mul_eq_zero.mp h0).resolve_left ht0
      exact hpos.ne' ((mul_eq_zero.mp this).resolve_left ht0)
  · right
    obtain ⟨t, ht⟩ := iso hzero.symm
    have ht0 : t ≠ 0 := by rintro rfl; rw [zero_smul] at ht; exact hne ht
    refine ⟨?_, ?_⟩
    · have : p z = t⁻¹ • u := by rw [ht, smul_smul, inv_mul_cancel₀ ht0, one_smul]
      rw [this]; exact smul_mem_P _ (u₀_mem _ _ _)
    · rintro C ⟨u', hu', o', rfl⟩ hz'
      obtain ⟨s, hs⟩ := (u₀_spans hz hu').mp hz'
      rw [Oriented, hs, form_smul_left, form_smul_right, ← hu, ← hzero] at o'
      norm_num at o'

lemma limiting_iff {v₁ v₂ : E} (h1 : Oriented v₁) (h2 : Oriented v₂) (hK : K v₁ ≠ K v₂)
    (z : Plane) : z ∈ limiting v₁ v₂ ↔ ¬(z ∈ K v₁ ∧ z ∈ K v₂) ∧ p z ∈ P v₁ v₂ := by
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ?_⟩
  rcases dichotomy h1 h2 hK h.1 with h' | h'
  · exact absurd h.2 h'.2
  · exact ⟨h.1, h'⟩

/-- No limiting points if `|g| ≤ 1`. -/
lemma limiting_empty {v₁ v₂ : E} (h1 : Oriented v₁) (h2 : Oriented v₂) (hK : K v₁ ≠ K v₂)
    (hg : |form v₁ v₂| ≤ 1) : limiting v₁ v₂ = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro z hz
  obtain ⟨hz, x, y, e⟩ := (limiting_iff h1 h2 hK z).mp hz
  have h0 := form_p_self z
  rw [e, form_comb h1 h2] at h0
  have hpz := p_ne_zero z
  set g := form v₁ v₂ with hg'
  have hsq : (x + g * y) ^ 2 + (1 - g ^ 2) * y ^ 2 = 0 := by linear_combination h0
  have g2 : g ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one g).mpr hg
  have a1 : x + g * y = 0 := by nlinarith [sq_nonneg (x + g * y), sq_nonneg y]
  have a2 : (1 - g ^ 2) * y ^ 2 = 0 := by rw [a1] at hsq; linarith
  have hx : x = -g * y := by linarith
  rcases mul_eq_zero.mp a2 with hg1 | hy
  · -- `|g| = 1`: the vector is orthogonal to both
    refine hz ⟨?_, ?_⟩
    · rw [mem_K, e, form_add_right, form_smul_right, form_smul_right,
        show form v₁ v₁ = 1 from h1, ← hg']
      linear_combination hx
    · rw [mem_K, e, form_add_right, form_smul_right, form_smul_right, form_comm v₂ v₁,
        show form v₂ v₂ = 1 from h2, ← hg']
      linear_combination g * hx + y * hg1
  · have hy : y = 0 := pow_eq_zero_iff two_ne_zero |>.mp hy
    rw [hx, hy] at e
    simp only [mul_zero, zero_smul, add_zero] at e
    exact hpz e

/-- Exactly two limiting points if `|g| > 1`. -/
lemma limiting_two {v₁ v₂ : E} (h1 : Oriented v₁) (h2 : Oriented v₂) (hK : K v₁ ≠ K v₂)
    (hg : 1 < |form v₁ v₂|) : (limiting v₁ v₂).encard = 2 := by
  set g := form v₁ v₂ with hg'
  have g2 : 0 < g ^ 2 - 1 := by rw [← sq_abs]; nlinarith
  set r := Real.sqrt (g ^ 2 - 1) with hr
  have r0 : 0 < r := Real.sqrt_pos.mpr g2
  have r2 : r ^ 2 = g ^ 2 - 1 := Real.sq_sqrt g2.le
  -- the two isotropic lines
  have root (e : ℝ) (he : e ^ 2 = r ^ 2) : ∃ (z : Plane) (t : ℝ), t ≠ 0 ∧
      (-g + e) • v₁ + (1 : ℝ) • v₂ = t • p z := by
    obtain ⟨z, t, h⟩ := exists_point (u := (-g + e) • v₁ + (1 : ℝ) • v₂) (by
      rw [form_comb h1 h2, ← hg']; linear_combination he + r2)
    refine ⟨z, t, ?_, h⟩
    rintro rfl
    rw [zero_smul] at h
    exact one_ne_zero (independent h1 h2 hK h).2
  obtain ⟨z, t, ht, hz⟩ := root r rfl
  obtain ⟨z', t', ht', hz'⟩ := root (-r) (neg_sq r)
  have hzz : z ≠ z' := by
    rintro rfl
    have : (t' * (-g + r) - t * (-g - r)) • v₁ + (t' - t) • v₂ = 0 := by
      have a : t' • ((-g + r) • v₁ + (1 : ℝ) • v₂) - t • ((-g + -r) • v₁ + (1 : ℝ) • v₂) = 0 := by
        rw [hz, hz', smul_smul, smul_smul, mul_comm, sub_self]
      rw [← a]; module
    obtain ⟨a, b⟩ := independent h1 h2 hK this
    have : t' = t := by linarith
    rw [this] at a
    have : t * (2 * r) = 0 := by linarith
    simp [ht, r0.ne'] at this
  have none : ∀ y, ¬(y ∈ K v₁ ∧ y ∈ K v₂) := by
    intro y hy
    have := (count h1 h2 hK).2.2 hg
    rw [Set.encard_eq_zero] at this
    exact (Set.eq_empty_iff_forall_notMem.mp this) y hy
  have : limiting v₁ v₂ = {z, z'} := by
    ext y
    rw [limiting_iff h1 h2 hK, Set.mem_insert_iff, Set.mem_singleton_iff, and_iff_right (none y)]
    have back {z : Plane} {t e : ℝ} (ht : t ≠ 0) (h : (-g + e) • v₁ + (1 : ℝ) • v₂ = t • p z) :
        p z ∈ P v₁ v₂ := by
      have : p z = t⁻¹ • (t • p z) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
      rw [this, ← h]; exact smul_mem_P _ ⟨_, _, rfl⟩
    constructor
    · rintro ⟨a, b, e⟩
      have h0 := form_p_self y
      rw [e, form_comb h1 h2, ← hg'] at h0
      have fac : (a - (-g + r) * b) * (a - (-g + -r) * b) = 0 := by
        linear_combination h0 - b ^ 2 * r2
      have same {z : Plane} {t e' : ℝ} (h : (-g + e') • v₁ + (1 : ℝ) • v₂ = t • p z)
          (ha : a - (-g + e') * b = 0) : y = z := by
        have : p y = (b * t) • p z := by
          rw [e, mul_smul, ← h, sub_eq_zero.mp ha, smul_add, smul_smul, smul_smul, mul_one,
            mul_comm b]
        refine form_p_eq_zero.mp ?_
        rw [this, form_smul_left, form_p_self, mul_zero]
      rcases mul_eq_zero.mp fac with ha | ha
      · exact Or.inl (same hz ha)
      · exact Or.inr (same hz' ha)
    · rintro (rfl | rfl)
      · exact back ht hz
      · exact back ht' hz'
  rw [this, Set.encard_pair hzz]

/-! ### Step 4, part (b) -/

/-- Two different lines cross in a finite point, are parallel, or two circles are concentric. -/
def Cross (A B : Set Plane) : Prop := IsLine A ∧ IsLine B ∧ A ≠ B ∧ ∃ x : ℂ, (x : Plane) ∈ A ∩ B
def Parallel (A B : Set Plane) : Prop :=
  IsLine A ∧ IsLine B ∧ A ≠ B ∧ ∀ x : ℂ, (x : Plane) ∉ A ∩ B
def Concentric (A B : Set Plane) : Prop :=
  ∃ a s t, 0 < s ∧ 0 < t ∧ A = circle a s ∧ B = circle a t

lemma isLine_K {v : E} (h : Oriented v) (hi : (∞ : Plane) ∈ K v) : IsLine (K v) := by
  have hk : v.1 = 0 := by rw [mem_K, form_p_infty] at hi; linarith
  exact ⟨_, _, w_ne_zero h hk, K_line hk⟩

/-- `J` is the identity or an inversion in a circle. -/
def IdOrInv (J : Plane → Plane) : Prop := J = id ∨ ∃ c r, 0 < r ∧ J = inv c r

/-- Some `J` moves a given point to `∞`, and it acts on vectors without changing the form. -/
lemma exists_move (z : Plane) : ∃ (J : Plane → Plane) (S : E → E), IdOrInv J ∧
    Function.Bijective J ∧ J z = ∞ ∧ (∀ v, Oriented v → Oriented (S v)) ∧
    (∀ v, J '' K v = K (S v)) ∧ (∀ (x y : ℝ) (u v : E), S (x • u + y • v) = x • S u + y • S v) ∧
    ∃ t : ℝ, t ≠ 0 ∧ S (p z) = t • p ∞ := by
  induction z using OnePoint.rec with
  | infty => exact ⟨id, id, Or.inl rfl, Function.bijective_id, rfl, fun _ h => h,
      fun _ => Set.image_id _, fun _ _ _ _ => rfl, 1, one_ne_zero, by rw [one_smul]; rfl⟩
  | coe c =>
    have hn := unitAt_oriented c
    have e := invVec_unitAt c
    refine ⟨inv c 1, sigma (unitAt c), Or.inr ⟨c, 1, one_pos, rfl⟩, ?_, inv_centre c 1,
      fun v => sigma_oriented hn, fun v => by rw [← e, image_K hn],
      fun x y u v => by rw [sigma_add, sigma_smul, sigma_smul], ?_⟩
    · rw [← e]; exact (invVec_invol hn).bijective
    · obtain ⟨t, ht, h⟩ := point hn c
      exact ⟨t, ht.ne', by rw [h, e, inv_centre]⟩

/-- If `∞` is a limiting point, the circles are concentric. -/
lemma concentric_infty {v₁ v₂ : E}
    (n1 : (∞ : Plane) ∉ K v₁) (n2 : (∞ : Plane) ∉ K v₂) (hP : p ∞ ∈ P v₁ v₂) :
    v₁.1 ≠ 0 ∧ v₂.1 ≠ 0 ∧ (1 / v₁.1 : ℝ) • v₁.2.1 = (1 / v₂.1 : ℝ) • v₂.2.1 := by
  have k1 : v₁.1 ≠ 0 := fun h => n1 (by rw [mem_K, form_p_infty, h]; norm_num)
  have k2 : v₂.1 ≠ 0 := fun h => n2 (by rw [mem_K, form_p_infty, h]; norm_num)
  refine ⟨k1, k2, ?_⟩
  obtain ⟨x, y, e⟩ := hP
  have e1 := congrArg Prod.fst e
  have e2 := congrArg (fun u : E => u.2.1) e
  have hy : y ≠ 0 := by
    rintro rfl
    simp only [p_infty, Prod.fst_add, Prod.smul_fst, smul_eq_mul, zero_mul, add_zero] at e1
    have hx := (mul_eq_zero.mp e1.symm).resolve_right k1
    rw [hx, zero_smul, zero_smul, add_zero] at e
    exact p_ne_zero _ e
  simp only [p_infty, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2
  have r := congrArg re e2
  have i := congrArg im e2
  simp only [real_smul, add_re, add_im, re_ofReal_mul, im_ofReal_mul, zero_re, zero_im] at r i
  apply Complex.ext <;> simp only [real_smul, re_ofReal_mul, im_ofReal_mul] <;> field_simp <;>
    apply mul_left_cancel₀ hy
  · linear_combination v₁.1 * r - v₁.2.1.re * e1
  · linear_combination v₁.1 * i - v₁.2.1.im * e1

lemma normal_form {v₁ v₂ : E} (h1 : Oriented v₁) (h2 : Oriented v₂) (hK : K v₁ ≠ K v₂) :
    ∃ J : Plane → Plane, IdOrInv J ∧
      (|form v₁ v₂| < 1 → Cross (J '' K v₁) (J '' K v₂)) ∧
      (|form v₁ v₂| = 1 → Parallel (J '' K v₁) (J '' K v₂)) ∧
      (1 < |form v₁ v₂| → Concentric (J '' K v₁) (J '' K v₂)) := by
  obtain ⟨c2, c1, c0⟩ := count h1 h2 hK
  rcases le_or_gt |form v₁ v₂| 1 with hg | hg
  · have ne : (K v₁ ∩ K v₂).Nonempty := by
      rw [← Set.encard_ne_zero]
      rcases hg.lt_or_eq with h | h
      · rw [c2 h]; norm_num
      · rw [c1 h]; norm_num
    obtain ⟨z, z1, z2⟩ := ne
    obtain ⟨J, S, hJ, hb, hz, hS, hKS, -, -⟩ := exists_move z
    have i1 : ∞ ∈ J '' K v₁ := hz ▸ Set.mem_image_of_mem J z1
    have i2 : ∞ ∈ J '' K v₂ := hz ▸ Set.mem_image_of_mem J z2
    have l1 : IsLine (J '' K v₁) := by rw [hKS] at i1 ⊢; exact isLine_K (hS _ h1) i1
    have l2 : IsLine (J '' K v₂) := by rw [hKS] at i2 ⊢; exact isLine_K (hS _ h2) i2
    have hne := hb.1.image_injective.ne hK
    have card : (J '' K v₁ ∩ J '' K v₂).encard = (K v₁ ∩ K v₂).encard := by
      rw [← Set.image_inter hb.1, hb.1.encard_image]
    refine ⟨J, hJ, fun h => ⟨l1, l2, hne, ?_⟩, fun h => ⟨l1, l2, hne, fun x hx => ?_⟩,
      fun h => absurd h hg.not_gt⟩
    · -- a second common point is finite
      by_contra hno
      push Not at hno
      rw [c2 h] at card
      have : J '' K v₁ ∩ J '' K v₂ ⊆ {∞} := by
        intro y hy
        induction y using OnePoint.rec with
        | infty => rfl
        | coe x => exact absurd hy (hno x)
      have := Set.encard_le_encard this
      rw [card, Set.encard_singleton] at this
      norm_num at this
    · rw [c1 h, Set.encard_eq_one] at card
      obtain ⟨y, hy⟩ := card
      have a : (x : Plane) ∈ ({y} : Set Plane) := hy ▸ hx
      have b : (∞ : Plane) ∈ ({y} : Set Plane) := hy ▸ ⟨i1, i2⟩
      exact OnePoint.coe_ne_infty x (a.trans b.symm)
  · obtain ⟨z, hz⟩ : (limiting v₁ v₂).Nonempty := by
      rw [← Set.encard_ne_zero, limiting_two h1 h2 hK hg]; norm_num
    obtain ⟨J, S, hJ, hb, hz', hS, hKS, lin, t, ht, hp⟩ := exists_move z
    refine ⟨J, hJ, fun h => absurd h (by linarith), fun h => absurd h hg.ne', fun _ => ?_⟩
    -- `z` is on neither circle, because both are members of the pencil
    have m1 : z ∉ K v₁ := hz.2.2 _ ⟨v₁, ⟨1, 0, by simp⟩, h1, rfl⟩
    have m2 : z ∉ K v₂ := hz.2.2 _ ⟨v₂, ⟨0, 1, by simp⟩, h2, rfl⟩
    have hP : p ∞ ∈ P (S v₁) (S v₂) := by
      obtain ⟨x, y, e⟩ := hz.2.1
      have : p ∞ = t⁻¹ • S (p z) := by rw [hp, smul_smul, inv_mul_cancel₀ ht, one_smul]
      rw [this, e, lin]; exact smul_mem_P _ ⟨_, _, rfl⟩
    obtain ⟨k1, k2, e⟩ := concentric_infty
      (by rw [← hKS, ← hz', hb.1.mem_set_image]; exact m1)
      (by rw [← hKS, ← hz', hb.1.mem_set_image]; exact m2) hP
    exact ⟨_, 1 / |(S v₁).1|, 1 / |(S v₂).1|, by positivity, by positivity, by rw [hKS]; exact K_circle (hS _ h1) k1,
      by rw [hKS, e]; exact K_circle (hS _ h2) k2⟩

/-- geo.inversion.coaxal.proof. The generalised circles `K₁ ≠ K₂` with any orientations. -/
theorem coaxal {K₁ K₂ : Set Plane} (hne : K₁ ≠ K₂) {v₁ v₂ : E} (h1 : Oriented v₁)
    (h2 : Oriented v₂) (e1 : K v₁ = K₁) (e2 : K v₂ = K₂) :
    (∀ v₁' v₂', Oriented v₁' → Oriented v₂' → K v₁' = K₁ → K v₂' = K₂ →
      |form v₁' v₂'| = |form v₁ v₂|) ∧
    ((|form v₁ v₂| < 1 → (K₁ ∩ K₂).encard = 2) ∧ (|form v₁ v₂| = 1 → (K₁ ∩ K₂).encard = 1) ∧
      (1 < |form v₁ v₂| → (K₁ ∩ K₂).encard = 0)) ∧
    (∃ J : Plane → Plane, IdOrInv J ∧ (|form v₁ v₂| < 1 → Cross (J '' K₁) (J '' K₂)) ∧
      (|form v₁ v₂| = 1 → Parallel (J '' K₁) (J '' K₂)) ∧
      (1 < |form v₁ v₂| → Concentric (J '' K₁) (J '' K₂))) ∧
    (∀ z, ¬(z ∈ K₁ ∧ z ∈ K₂) → ((∃! C, C ∈ pencil v₁ v₂ ∧ z ∈ C) ∧ p z ∉ P v₁ v₂) ∨
      (p z ∈ P v₁ v₂ ∧ ∀ C ∈ pencil v₁ v₂, z ∉ C)) ∧
    (1 < |form v₁ v₂| → (limiting v₁ v₂).encard = 2) ∧
    (|form v₁ v₂| ≤ 1 → (limiting v₁ v₂).encard = 0) := by
  subst e1 e2
  refine ⟨fun v₁' v₂' o1 o2 f1 f2 => ?_, count h1 h2 hne, normal_form h1 h2 hne,
    fun z hz => dichotomy h1 h2 hne hz, limiting_two h1 h2 hne,
    fun h => by rw [limiting_empty h1 h2 hne h, Set.encard_empty]⟩
  rcases (K_eq_iff h1 o1).mp f1.symm with rfl | rfl <;>
    rcases (K_eq_iff h2 o2).mp f2.symm with rfl | rfl <;>
    simp [form_neg_left, form_neg_right]

end Arche.Lessons.CircleInversion.Coaxal
end
