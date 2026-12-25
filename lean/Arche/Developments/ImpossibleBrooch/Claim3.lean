import Arche.Developments.ImpossibleBrooch.Claim2

set_option autoImplicit false

namespace Arche.Developments.ImpossibleBrooch.Claim3

/-!
Certificate for the claim `m3` of `dev.geo.motions.centre.impossible-brooch`, stated in the section
"Four kinds of maps", in its exercise and in its table.

The Euclidean plane is `ℂ`. The shift by `v`, the turn about `c`, the line through `c` with the
direction `w` and the reflection in this line are the ones of the certificates of `m1` and `m2`, and
`part f` is the part `A` of `f(x) = Ax + b`.
-/

open Complex Bornology Claim1 Claim2 Filter
open scoped ComplexConjugate Real

/-- A shift by a vector that is not 0. -/
def IsShift (f : ℂ ≃ᵢ ℂ) : Prop := ∃ v : ℂ, v ≠ 0 ∧ f = shift v

/-- A turn about a point, not by a whole number of full turns. -/
def IsTurn (f : ℂ ≃ᵢ ℂ) : Prop := ∃ (c : ℂ) (a : Circle), a ≠ 1 ∧ f = turn c a

/-- The reflection in a line. -/
def IsReflection (f : ℂ ≃ᵢ ℂ) : Prop := ∃ (c : ℂ) (w : Circle), f = mirror c w

/-- The reflection in a line, followed by a shift along this line that is not 0. -/
def IsGlide (f : ℂ ≃ᵢ ℂ) : Prop :=
  ∃ (c : ℂ) (w : Circle) (s : ℝ), s ≠ 0 ∧ f = shift (s * w) * mirror c w

/-- `f` turns the plane over: the determinant of its part `A` is negative. -/
def TurnsOver (f : ℂ ≃ᵢ ℂ) : Prop := LinearMap.det ((part f).toLinearEquiv : ℂ →ₗ[ℝ] ℂ) < 0

theorem part_mirror (c : ℂ) (w : Circle) :
    part (mirror c w) = conjLIE.trans (rotation (w * w)) :=
  part_eq (b := c - w * w * conj c) fun x => by
    rw [mirror_apply, map_sub]
    change _ = ((w * w : Circle) : ℂ) * conj x + _
    rw [Circle.coe_mul]
    ring

theorem not_over_of_rotation {f : ℂ ≃ᵢ ℂ} {a : Circle} (h : part f = rotation a) :
    ¬ TurnsOver f := by
  rw [TurnsOver, h, det_rotation]
  norm_num

theorem over_of_conj {f : ℂ ≃ᵢ ℂ} {a : Circle} (h : part f = conjLIE.trans (rotation a)) :
    TurnsOver f := by
  have h2 : ((conjLIE.trans (rotation a)).toLinearEquiv : ℂ →ₗ[ℝ] ℂ) =
      ((rotation a).toLinearEquiv : ℂ →ₗ[ℝ] ℂ) ∘ₗ (conjLIE.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) := rfl
  rw [TurnsOver, h, h2, LinearMap.det_comp, det_rotation, det_conjLIE]
  norm_num

theorem not_over_shift (v : ℂ) : ¬ TurnsOver (shift v) :=
  not_over_of_rotation (a := 1) (by rw [part_shift, map_one])

theorem not_over_turn (c : ℂ) (a : Circle) : ¬ TurnsOver (turn c a) :=
  not_over_of_rotation (part_turn c a)

theorem over_glide (v c : ℂ) (w : Circle) : TurnsOver (shift v * mirror c w) :=
  over_of_conj (by rw [map_mul, part_shift, one_mul, part_mirror])

theorem over_mirror (c : ℂ) (w : Circle) : TurnsOver (mirror c w) := over_of_conj (part_mirror c w)

theorem coords_unique {w : Circle} {s t s' t' : ℝ}
    (h : (s : ℂ) * w + t * (I * w) = s' * w + t' * (I * w)) : s = s' ∧ t = t' := by
  have h1 : (s : ℂ) + t * I = s' + t' * I :=
    mul_right_cancel₀ (Circle.coe_ne_zero w) (by linear_combination h)
  exact ⟨by simpa using congrArg re h1, by simpa using congrArg im h1⟩

/-- The fixed points of a reflection followed by the shift by `s w` along its line. -/
theorem glide_fixed_iff (c : ℂ) (w : Circle) (s : ℝ) (z : ℂ) :
    (shift (s * w) * mirror c w) z = z ↔ s = 0 ∧ z ∈ line c w := by
  obtain ⟨p, q, rfl⟩ := exists_coords c w z
  rw [IsometryEquiv.mul_apply, mirror_coords, shift_apply]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := coords_unique (w := w) (s := p + s) (t := -q) (s' := p) (t' := q) (by
      push_cast; linear_combination h)
    have hq : q = 0 := by linarith
    exact ⟨by linarith, p, by rw [hq]; simp⟩
  · rintro ⟨rfl, t, ht⟩
    obtain ⟨-, h2⟩ := coords_unique (w := w) (s := p) (t := q) (s' := t) (t' := 0) (by
      push_cast; linear_combination ht)
    subst h2
    simp

theorem mirror_fixed_iff (c : ℂ) (w : Circle) (z : ℂ) : mirror c w z = z ↔ z ∈ line c w := by
  simpa [IsometryEquiv.mul_apply] using glide_fixed_iff c w 0 z

theorem glide_sq (c : ℂ) (w : Circle) (s : ℝ) :
    (shift (s * w) * mirror c w) ^ 2 = shift (2 * (s * w)) := by
  ext z
  obtain ⟨p, q, rfl⟩ := exists_coords c w z
  have e : c + p * w - q * (I * w) + s * w
      = c + ((p + s : ℝ) : ℂ) * w + ((-q : ℝ) : ℂ) * (I * w) := by push_cast; ring
  rw [pow_two, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply,
    mirror_coords, shift_apply, shift_apply, shift_apply, e, mirror_coords]
  push_cast
  ring

theorem mirror_sq (c : ℂ) (w : Circle) : mirror c w ^ 2 = 1 := by
  have h1 : shift 0 = 1 := by ext; simp
  simpa [h1] using glide_sq c w 0

theorem ne_zero_along {w : Circle} {s : ℝ} (hs : s ≠ 0) : (s : ℂ) * w ≠ 0 :=
  mul_ne_zero (ofReal_ne_zero.2 hs) (Circle.coe_ne_zero w)

theorem shift_no_fixed {v : ℂ} (hv : v ≠ 0) (x : ℂ) : shift v x ≠ x := by simpa using hv

/-- The first part of the exercise. -/
theorem turn_and_shift {a : Circle} (ha : a ≠ 1) (b : ℂ) :
    ∃ c : ℂ, ∀ x, turn 0 a x + b = turn c a x := by
  have h : (1 : ℂ) - a ≠ 0 := fun h => ha (Circle.ext (sub_eq_zero.1 h).symm)
  refine ⟨b / (1 - a), fun x => ?_⟩
  rw [turn_apply, turn_apply]
  field_simp
  ring

/-- The second part of the exercise, in coordinates. -/
theorem mirror_and_shift (w : Circle) (s t : ℝ) (x : ℂ) :
    mirror 0 w x + (s * w + t * (I * w))
      = (shift (s * w) * mirror (t * (I * w) / 2) w) x := by
  rw [IsometryEquiv.mul_apply, shift_apply, mirror_apply, mirror_apply]
  simp only [map_sub, map_div₀, map_mul, conj_ofReal, conj_I, map_ofNat, map_zero]
  linear_combination (-(t * (I * w)) / 2 : ℂ) * mul_conj_circle w

/-- A vector at a right angle to `w` is a multiple of `i w`. -/
theorem inner_coords (w : Circle) (s t : ℝ) :
    inner ℝ (w : ℂ) (s * w + t * (I * w)) = s := by
  rw [Complex.inner]
  have : ((s : ℂ) * w + t * (I * w)) * conj (w : ℂ) = s + t * I := by
    linear_combination ((s : ℂ) + t * I) * mul_conj_circle w
  rw [this]
  simp

theorem exists_kind {f : ℂ ≃ᵢ ℂ} (hf : f ≠ 1) :
    IsShift f ∨ IsTurn f ∨ IsReflection f ∨ IsGlide f := by
  rcases linear_dichotomy (part f) with ⟨a, h⟩ | ⟨w, h⟩
  · by_cases ha : a = 1
    · rw [ha, map_one] at h
      obtain ⟨v, rfl⟩ := (part_eq_one_iff f).1 h
      refine .inl ⟨v, ?_, rfl⟩
      rintro rfl
      exact hf (by ext; simp)
    · obtain ⟨c, hc⟩ := turn_and_shift ha (f 0)
      refine .inr (.inl ⟨c, a, ha, ?_⟩)
      ext x
      rw [← hc, part_apply, h, turn_apply, rotation_apply]
      ring
  · obtain ⟨s, t, hst⟩ := exists_coords 0 w (f 0)
    have key : f = shift (s * w) * mirror (t * (I * w) / 2) w := by
      ext x
      rw [← mirror_and_shift, part_apply, h, hst, mirror_apply, sub_zero, zero_add, zero_add]
      rfl
    by_cases hs : s = 0
    · refine .inr (.inr (.inl ⟨t * (I * w) / 2, w, ?_⟩))
      rw [key, hs]
      ext x
      simp [IsometryEquiv.mul_apply]
    · exact .inr (.inr (.inr ⟨_, w, s, hs, key⟩))

theorem shift_row {f : ℂ ≃ᵢ ℂ} (h : IsShift f) : ¬ TurnsOver f ∧ ¬ ∃ x, f x = x := by
  obtain ⟨v, hv, rfl⟩ := h
  exact ⟨not_over_shift v, fun ⟨x, hx⟩ => shift_no_fixed hv x hx⟩

theorem turn_row {f : ℂ ≃ᵢ ℂ} (h : IsTurn f) : ¬ TurnsOver f ∧ ∃ x, f x = x := by
  obtain ⟨c, a, ha, rfl⟩ := h
  exact ⟨not_over_turn c a, c, (turn_fixed_iff ha c).2 rfl⟩

theorem reflection_row {f : ℂ ≃ᵢ ℂ} (h : IsReflection f) : TurnsOver f ∧ ∃ x, f x = x := by
  obtain ⟨c, w, rfl⟩ := h
  exact ⟨over_mirror c w, c, (mirror_fixed_iff c w c).2 ⟨0, by simp⟩⟩

theorem glide_row {f : ℂ ≃ᵢ ℂ} (h : IsGlide f) : TurnsOver f ∧ ¬ ∃ x, f x = x := by
  obtain ⟨c, w, s, hs, rfl⟩ := h
  exact ⟨over_glide _ c w, fun ⟨x, hx⟩ => hs ((glide_fixed_iff c w s x).1 hx).1⟩

/-- The two questions decide the kind of a map that is not the identity. -/
theorem two_questions {f : ℂ ≃ᵢ ℂ} (hf : f ≠ 1) :
    (IsShift f ↔ ¬ TurnsOver f ∧ ¬ ∃ x, f x = x) ∧ (IsTurn f ↔ ¬ TurnsOver f ∧ ∃ x, f x = x) ∧
      (IsReflection f ↔ TurnsOver f ∧ ∃ x, f x = x) ∧
      (IsGlide f ↔ TurnsOver f ∧ ¬ ∃ x, f x = x) := by
  have h1 := shift_row (f := f)
  have h2 := turn_row (f := f)
  have h3 := reflection_row (f := f)
  have h4 := glide_row (f := f)
  have h5 := exists_kind hf
  tauto

theorem exactly_one {g : ℂ ≃ᵢ ℂ} (hg : g ≠ 1) :
    (IsShift g ∧ ¬ IsTurn g ∧ ¬ IsReflection g ∧ ¬ IsGlide g) ∨
      (¬ IsShift g ∧ IsTurn g ∧ ¬ IsReflection g ∧ ¬ IsGlide g) ∨
      (¬ IsShift g ∧ ¬ IsTurn g ∧ IsReflection g ∧ ¬ IsGlide g) ∨
      (¬ IsShift g ∧ ¬ IsTurn g ∧ ¬ IsReflection g ∧ IsGlide g) := by
  obtain ⟨e1, e2, e3, e4⟩ := two_questions hg
  rw [e1, e2, e3, e4]
  generalize TurnsOver g = p
  generalize (∃ x, g x = x) = q
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem not_shift_of_bounded {F : Set ℂ} (hF : F.Nonempty) (hB : IsBounded F) {f : ℂ ≃ᵢ ℂ}
    (h : f '' F = F) : ¬ IsShift f ∧ ¬ IsGlide f := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact not_isBounded_of_shift hF hv h hB
  · rintro ⟨c, w, s, hs, rfl⟩
    refine not_isBounded_of_shift hF (mul_ne_zero two_ne_zero (ne_zero_along (w := w) hs)) ?_ hB
    rw [← glide_sq c w s, pow_two]
    exact image_mul h h

theorem dist_iterate_turn (c : ℂ) (a : Circle) (X : ℂ) (k : ℤ) :
    dist ((turn c a ^ k) X) c = dist X c := by
  have h1 : turn c a '' {c} = {c} := by simp [turn_apply]
  have h2 : (turn c a ^ k) c = c := by simpa using image_zpow h1 k
  have h3 := (turn c a ^ k).dist_eq X c
  rwa [h2] at h3

/-- The claim `m3`. -/
theorem certificate :
    -- 1. let `A` be the turn about 0 by `a`, not the identity, and `f(x) = Ax + b`: there is exactly
    -- one fixed point `c`, and `f(x) = c + A(x - c)`, so `f` is the turn about `c` by the same angle
    (∀ (a : Circle) (b : ℂ), a ≠ 1 → ∃ c : ℂ, (∀ x, turn 0 a x + b = x ↔ x = c) ∧
      (∀ x, turn 0 a x + b = c + turn 0 a (x - c)) ∧ ∀ x, turn 0 a x + b = turn c a x) ∧
    -- 2. let `w` be the direction of the line `l` through 0: each `b` is `u + n` in exactly one way,
    -- with `u` along `l` and `n` at a right angle to it
    (∀ (w : Circle) (b : ℂ), ∃! p : ℂ × ℂ,
      (∃ s : ℝ, p.1 = s * w) ∧ inner ℝ (w : ℂ) p.2 = 0 ∧ b = p.1 + p.2) ∧
    -- let `A` be the reflection in `l`, and `f(x) = Ax + (u + n)`
    (∀ (w : Circle) (u n : ℂ) (f : ℂ → ℂ), (∃ s : ℝ, u = s * w) → inner ℝ (w : ℂ) n = 0 →
      (∀ x, f x = mirror 0 w x + (u + n)) →
        -- `f` is the reflection in the line through `n / 2` parallel to `l`, and then the shift by
        -- `u`
        (∀ x, f x = shift u (mirror (n / 2) w x)) ∧
        -- its fixed points are the points of this line if `u = 0`; otherwise there are none
        (u = 0 → ∀ x, f x = x ↔ x ∈ line (n / 2) w) ∧ (u ≠ 0 → ∀ x, f x ≠ x) ∧
        -- `f` done twice is the shift by `2 u`
        ∀ x, f (f x) = x + 2 * u) ∧
    -- every map that keeps distances and moves a point is exactly one of the four kinds
    (∀ f : ℂ → ℂ, (∀ x y, dist (f x) (f y) = dist x y) → (∃ x, f x ≠ x) →
      ∃ g : ℂ ≃ᵢ ℂ, ⇑g = f ∧
        ((IsShift g ∧ ¬ IsTurn g ∧ ¬ IsReflection g ∧ ¬ IsGlide g) ∨
          (¬ IsShift g ∧ IsTurn g ∧ ¬ IsReflection g ∧ ¬ IsGlide g) ∨
          (¬ IsShift g ∧ ¬ IsTurn g ∧ IsReflection g ∧ ¬ IsGlide g) ∨
          (¬ IsShift g ∧ ¬ IsTurn g ∧ ¬ IsReflection g ∧ IsGlide g))) ∧
    -- the kind of a map that is not the identity follows from two questions: does it turn the plane
    -- over, and does it leave a point alone?
    (∀ f : ℂ ≃ᵢ ℂ, f ≠ 1 →
      (IsShift f ↔ ¬ TurnsOver f ∧ ¬ ∃ x, f x = x) ∧ (IsTurn f ↔ ¬ TurnsOver f ∧ ∃ x, f x = x) ∧
      (IsReflection f ↔ TurnsOver f ∧ ∃ x, f x = x) ∧
      (IsGlide f ↔ TurnsOver f ∧ ¬ ∃ x, f x = x)) ∧
    -- the row of the shift: no fixed point, and each point goes away beyond every border
    (∀ v : ℂ, v ≠ 0 → (∀ x, shift v x ≠ x) ∧
      ∀ X, Tendsto (fun k : ℕ => dist ((shift v ^ k) X) X) atTop atTop ∧
        ¬ IsBounded (Set.range fun k : ℕ => (shift v ^ k) X)) ∧
    -- the row of the turn: one fixed point, and each point stays at the same distance from it
    (∀ (c : ℂ) (a : Circle), a ≠ 1 → (∀ x, turn c a x = x ↔ x = c) ∧
      ∀ X, (∀ k : ℤ, dist ((turn c a ^ k) X) c = dist X c) ∧
        IsBounded (Set.range fun k : ℤ => (turn c a ^ k) X)) ∧
    -- the row of the reflection: the fixed points are the points of the line, and `f² = 1`
    (∀ (c : ℂ) (w : Circle), (∀ x, mirror c w x = x ↔ x ∈ line c w) ∧ mirror c w ^ 2 = 1) ∧
    -- the row of the glide: no fixed point, and `f²` is a shift that is not 0
    (∀ (c : ℂ) (w : Circle) (s : ℝ), s ≠ 0 → (∀ x, (shift (s * w) * mirror c w) x ≠ x) ∧
      (shift (s * w) * mirror c w) ^ 2 = shift (2 * (s * w)) ∧ (2 * (s * w) : ℂ) ≠ 0) ∧
    -- a bounded non-empty set: its symmetries are neither shifts nor glides, so only turns and
    -- reflections remain beside the identity, and all its turns have the same centre
    ∀ F : Set ℂ, F.Nonempty → IsBounded F →
      (∀ f : ℂ ≃ᵢ ℂ, f '' F = F → ¬ IsShift f ∧ ¬ IsGlide f ∧
        (f ≠ 1 → IsTurn f ∨ IsReflection f)) ∧
      ∀ (P Q : ℂ) (a b : Circle), a ≠ 1 → b ≠ 1 → turn P a '' F = F → turn Q b '' F = F →
        P = Q := by
  refine ⟨fun a b ha => ?_, fun w b => ?_, fun w u n f hu hn hf => ?_, fun f hf hx => ?_,
    fun f hf => two_questions hf, fun v hv => ⟨shift_no_fixed hv, fun X => ⟨?_, ?_⟩⟩,
    fun c a ha => ⟨turn_fixed_iff ha, fun X => ⟨dist_iterate_turn c a X, ?_⟩⟩,
    fun c w => ⟨mirror_fixed_iff c w, mirror_sq c w⟩,
    fun c w s hs => ⟨fun x hx => hs ((glide_fixed_iff c w s x).1 hx).1, glide_sq c w s,
      mul_ne_zero two_ne_zero (ne_zero_along hs)⟩,
    fun F hF hB => ⟨fun f h => ?_, fun P Q a b ha hb h1 h2 => ?_⟩⟩
  · obtain ⟨c, hc⟩ := turn_and_shift ha b
    refine ⟨c, fun x => by rw [hc, turn_fixed_iff ha], fun x => ?_, hc⟩
    rw [hc, turn_apply, turn_apply]
    ring
  · obtain ⟨s, t, hst⟩ := exists_coords 0 w b
    rw [zero_add] at hst
    refine ⟨(s * w, t * (I * w)), ⟨⟨s, rfl⟩, by simpa using inner_coords w 0 t, hst⟩, ?_⟩
    rintro ⟨u, n⟩ ⟨⟨s', hs'⟩, hn, hb⟩
    dsimp only at hs' hn hb
    obtain ⟨p, q, hpq⟩ := exists_coords 0 w n
    rw [zero_add] at hpq
    rw [hpq, inner_coords] at hn
    subst hn hs' hpq
    obtain ⟨rfl, rfl⟩ := coords_unique (w := w) (s := s) (t := t) (s' := s') (t' := q) (by
      rw [← hst, hb]; simp)
    simp
  · obtain ⟨s, rfl⟩ := hu
    obtain ⟨p, t, hpt⟩ := exists_coords 0 w n
    rw [zero_add] at hpt
    rw [hpt, inner_coords] at hn
    subst hn
    rw [ofReal_zero, zero_mul, zero_add] at hpt
    subst hpt
    have key : ∀ x, f x = (shift (s * w) * mirror (t * (I * w) / 2) w) x := fun x => by
      rw [hf, mirror_and_shift]
    refine ⟨key, fun hs x => ?_, fun hs x hx => ?_, fun x => ?_⟩
    · have hs0 : s = 0 := by simpa using hs
      rw [key, glide_fixed_iff]
      simp [hs0]
    · rw [key, glide_fixed_iff] at hx
      exact hs (by simp [hx.1])
    · rw [key, key, ← IsometryEquiv.mul_apply, ← pow_two, glide_sq, shift_apply]
  · obtain ⟨g, rfl⟩ := exists_isometryEquiv hf
    refine ⟨g, rfl, ?_⟩
    have h1 : g ≠ 1 := by
      rintro rfl
      obtain ⟨x, hx⟩ := hx
      exact hx rfl
    exact exactly_one h1
  · have e : ∀ k : ℕ, dist ((shift v ^ k) X) X = k * ‖v‖ := fun k => by
      rw [shift_pow, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_natCast]
    simp only [e]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const (norm_pos_iff.2 hv)
  · simp only [shift_pow]
    exact not_isBounded_shifts X hv
  · refine (Metric.isBounded_closedBall (x := c) (r := dist X c)).subset ?_
    rintro _ ⟨k, rfl⟩
    exact (dist_iterate_turn c a X k).le
  · obtain ⟨h1, h2⟩ := not_shift_of_bounded hF hB h
    refine ⟨h1, h2, fun hf => ?_⟩
    have := exists_kind hf
    tauto
  · by_contra hne
    exact no_two_centres hne ha hb hF h1 h2 hB

end Arche.Developments.ImpossibleBrooch.Claim3
