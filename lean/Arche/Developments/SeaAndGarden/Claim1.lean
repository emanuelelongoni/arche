import Arche.Lessons.First.G1Between.Gap

set_option autoImplicit false

namespace Arche.Developments.SeaAndGarden.Claim1

open Arche.Lessons.First.G1Between

/-!
Certificate for the claim `m1` of `dev.geo.between.wall.sea-and-garden`, stated in the section
"There is no room". The plane is `Fin 2 → ℝ`; the point `p` has the coordinates `p 0` and `p 1`.
-/

/-- The sea: the half-plane `y ≤ 0`. -/
def sea : Set (Fin 2 → ℝ) := {p | p 1 ≤ 0}

/-- The garden: the points with `x > 0` and `y ≥ 1/x`. -/
def garden : Set (Fin 2 → ℝ) := {p | 0 < p 0 ∧ 1 / p 0 ≤ p 1}

/-- The line through `P` with the direction `v`. It is a line if `v ≠ 0`. -/
def line (P v : Fin 2 → ℝ) : Set (Fin 2 → ℝ) := {p | ∃ t : ℝ, p = P + t • v}

/-- The hyperplane `f = 0` is a wall between `A` and `B`: the affine function `f` is not constant,
`f ≤ 0` on `A` and `f ≥ 0` on `B`. -/
def IsWall (f : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ) (A B : Set (Fin 2 → ℝ)) : Prop :=
  (∃ P Q, f P ≠ f Q) ∧ (∀ p ∈ A, f p ≤ 0) ∧ ∀ p ∈ B, 0 ≤ f p

/-- The circle around `P` with the radius `r`, the border only. -/
def circle (P : Fin 2 → ℝ) (r : ℝ) : Set (Fin 2 → ℝ) :=
  {p | (p 0 - P 0) ^ 2 + (p 1 - P 1) ^ 2 = r ^ 2}

theorem garden_eq : garden = Gap.B := by
  ext p
  refine and_congr_right fun h => ?_
  rw [div_le_iff₀ h, mul_comm]

/-- A line that is not horizontal has a point at every height. -/
theorem line_height {P v : Fin 2 → ℝ} (hv : v 1 ≠ 0) (c : ℝ) : ∃ p ∈ line P v, p 1 = c :=
  ⟨P + ((c - P 1) / v 1) • v, ⟨_, rfl⟩, by simp [div_mul_cancel₀ _ hv]⟩

/-- A horizontal line is a line `y = c`. -/
theorem line_horizontal {P v : Fin 2 → ℝ} (hv : v ≠ 0) (h : v 1 = 0) :
    line P v = {p | p 1 = P 1} := by
  have h0 : v 0 ≠ 0 := fun h0 => hv (by funext i; fin_cases i <;> assumption)
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    simp [h]
  · intro hp
    have hp : p 1 = P 1 := hp
    refine ⟨(p 0 - P 0) / v 0, ?_⟩
    funext i
    fin_cases i
    · simp [div_mul_cancel₀ _ h0]
    · simp [h, hp]

theorem on_fence {c : ℝ} (hc : 0 < c) : ![1 / c, c] ∈ garden :=
  ⟨by simpa using hc, by simp⟩

theorem below_fence {c : ℝ} (hc : 0 < c) : ![2 / c, c / 2] ∈ garden :=
  ⟨by simpa using hc, by simp⟩

/-- Every line has a point in the sea or in the garden. -/
theorem line_meets {P v : Fin 2 → ℝ} (hv : v ≠ 0) : ∃ p ∈ line P v, p ∈ sea ∨ p ∈ garden := by
  by_cases h : v 1 = 0
  · rw [line_horizontal hv h]
    rcases le_or_gt (P 1) 0 with hc | hc
    · exact ⟨P, rfl, Or.inl hc⟩
    · exact ⟨_, by simp, Or.inr (on_fence hc)⟩
  · obtain ⟨p, hp, h0⟩ := line_height (P := P) h 0
    exact ⟨p, hp, Or.inl h0.le⟩

/-- The zeros of an affine function that is not constant contain a line (they are one). -/
theorem line_in_zeros (f : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ) (hf : ∃ P Q, f P ≠ f Q) :
    ∃ P v, v ≠ 0 ∧ line P v = {p | f p = 0} := by
  obtain ⟨a, b, c, h⟩ := Separation.affine_plane f
  have hab : 0 < a ^ 2 + b ^ 2 := by
    by_contra hn
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    obtain ⟨P, Q, hPQ⟩ := hf
    exact hPQ (by rw [h, h, ha, hb]; ring)
  have hn := hab.ne'
  refine ⟨![-c * a / (a ^ 2 + b ^ 2), -c * b / (a ^ 2 + b ^ 2)], ![-b, a], fun h0 => ?_, ?_⟩
  · have h1 : -b = 0 := congrFun h0 0
    have h2 : a = 0 := congrFun h0 1
    rw [neg_eq_zero.1 h1, h2] at hab
    norm_num at hab
  · ext p
    change p ∈ line _ _ ↔ f p = 0
    rw [h]
    constructor
    · rintro ⟨t, rfl⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp
      ring
    · intro hp
      refine ⟨(a * p 1 - b * p 0) / (a ^ 2 + b ^ 2), ?_⟩
      funext i
      fin_cases i
      · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
        field_simp
        linear_combination a * hp
      · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        field_simp
        linear_combination b * hp

/-- An affine function that is `≤ 0` in the centre and `≥ 0` on the circle is constant. -/
theorem circle_const (f : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ) {P : Fin 2 → ℝ} {r : ℝ} (hr : 0 < r)
    (h0 : f P ≤ 0) (h1 : ∀ p ∈ circle P r, 0 ≤ f p) (Q R : Fin 2 → ℝ) : f Q = f R := by
  obtain ⟨a, b, c, h⟩ := Separation.affine_plane f
  rw [h] at h0
  have e1 := h1 ![P 0 + r, P 1] (by simp [circle])
  have e2 := h1 ![P 0 - r, P 1] (by simp [circle])
  have e3 := h1 ![P 0, P 1 + r] (by simp [circle])
  have e4 := h1 ![P 0, P 1 - r] (by simp [circle])
  rw [h] at e1 e2 e3 e4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at e1 e2 e3 e4
  have ha : a * r = 0 := by linarith
  have hb : b * r = 0 := by linarith
  rw [h, h, (mul_eq_zero.1 ha).resolve_right hr.ne', (mul_eq_zero.1 hb).resolve_right hr.ne']
  ring

/-- A line can be described from each of its points. -/
theorem line_from {P v X : Fin 2 → ℝ} (hX : X ∈ line P v) : line P v = line X v := by
  obtain ⟨t, rfl⟩ := hX
  ext p
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨s - t, by module⟩
  · rintro ⟨s, rfl⟩
    exact ⟨t + s, by module⟩

theorem line_convex (P v : Fin 2 → ℝ) : Convex ℝ (line P v) := by
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ a b - - hab
  refine ⟨a * s + b * t, ?_⟩
  obtain rfl : b = 1 - a := by linarith
  module

/-- Two lines through `X` whose directions are multiples of each other are the same line. -/
theorem line_eq {X v w : Fin 2 → ℝ} (hv : v ≠ 0) (hw : w ≠ 0) (h : v 0 * w 1 = v 1 * w 0) :
    line X v = line X w := by
  have key : ∀ {v w : Fin 2 → ℝ}, w ≠ 0 → v 0 * w 1 = v 1 * w 0 → line X v ⊆ line X w := by
    rintro v w hw h _ ⟨t, rfl⟩
    obtain ⟨k, rfl⟩ : ∃ k : ℝ, v = k • w := by
      by_cases h0 : w 0 = 0
      · have h1 : w 1 ≠ 0 := fun h1 => hw (by funext i; fin_cases i <;> assumption)
        refine ⟨v 1 / w 1, ?_⟩
        funext i
        fin_cases i
        · simpa [h0, h1] using h
        · simp [div_mul_cancel₀ _ h1]
      · refine ⟨v 0 / w 0, ?_⟩
        funext i
        fin_cases i
        · simp [div_mul_cancel₀ _ h0]
        · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
          field_simp
          linarith
    exact ⟨t * k, by module⟩
  exact (key hw h).antisymm (key hv (by linarith))

/-- Two different lines with a common point have no other common point. -/
theorem lines_common {P v Q w X : Fin 2 → ℝ} (hv : v ≠ 0) (hw : w ≠ 0)
    (hne : line P v ≠ line Q w) (hX : X ∈ line P v ∩ line Q w) : line P v ∩ line Q w = {X} := by
  rw [line_from hX.1, line_from hX.2] at hne ⊢
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩, ?_⟩
  rintro _ ⟨⟨s, rfl⟩, t, h⟩
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_right_inj] at h0 h1
  have hs : s * (v 0 * w 1 - v 1 * w 0) = 0 := by linear_combination w 1 * h0 - w 0 * h1
  have hs := (mul_eq_zero.1 hs).resolve_right fun h => hne (line_eq hv hw (sub_eq_zero.1 h))
  simp [hs]

/-- Two different lines with a common point have no wall. -/
theorem lines_no_wall {P v Q w : Fin 2 → ℝ} (hv : v ≠ 0) (hw : w ≠ 0)
    (hne : line P v ≠ line Q w) (hX : (line P v ∩ line Q w).Nonempty)
    (f : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ) : ¬ IsWall f (line P v) (line Q w) := by
  obtain ⟨X, hX⟩ := hX
  rw [line_from hX.1, line_from hX.2] at hne ⊢
  rintro ⟨⟨R, S, hRS⟩, h1, h2⟩
  obtain ⟨a, b, c, h⟩ := Separation.affine_plane f
  -- `f` is `0` in `X`; a step to each side along a line shows that `f` does not change there
  have u0 := h1 X ⟨0, by simp⟩
  have u1 := h1 _ ⟨1, rfl⟩
  have u2 := h1 _ ⟨-1, rfl⟩
  have w0 := h2 X ⟨0, by simp⟩
  have w1 := h2 _ ⟨1, rfl⟩
  have w2 := h2 _ ⟨-1, rfl⟩
  rw [h] at u0 u1 u2 w0 w1 w2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at u1 u2 w1 w2
  have ev : a * v 0 + b * v 1 = 0 := by linarith
  have ew : a * w 0 + b * w 1 = 0 := by linarith
  have hd : v 0 * w 1 - v 1 * w 0 ≠ 0 := fun h => hne (line_eq hv hw (sub_eq_zero.1 h))
  have ha : a * (v 0 * w 1 - v 1 * w 0) = 0 := by linear_combination w 1 * ev - v 1 * ew
  have hb : b * (v 0 * w 1 - v 1 * w 0) = 0 := by linear_combination v 0 * ew - w 0 * ev
  refine hRS ?_
  rw [h, h, (mul_eq_zero.1 ha).resolve_right hd, (mul_eq_zero.1 hb).resolve_right hd]
  ring

/-- A wall between the sea and the garden is the coast. Here `f = a x + b y + c`. As `f` does not become
positive in the sea, `a = 0`, and `c ≤ 0`. The garden comes as near to the coast as one likes, so
`c ≥ 0`. -/
theorem wall_is_coast {f : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ} (hf : ∃ P Q, f P ≠ f Q)
    (h1 : ∀ p ∈ sea, f p ≤ 0) (h2 : ∀ p ∈ garden, 0 ≤ f p) :
    {p | f p = 0} = {p : Fin 2 → ℝ | p 1 = 0} := by
  obtain ⟨a, b, c, h⟩ := Separation.affine_plane f
  have s : ∀ x y : ℝ, y ≤ 0 → a * x + b * y + c ≤ 0 := fun x y hy => by
    simpa [h] using h1 ![x, y] (by simpa [sea] using hy)
  have g : ∀ y : ℝ, 0 < y → 0 ≤ a * (1 / y) + b * y + c := fun y hy => by
    simpa [h] using h2 _ (on_fence hy)
  have hc : c ≤ 0 := by simpa using s 0 0 le_rfl
  have ha : a = 0 := by
    by_contra ha
    have := s ((1 - c) / a) 0 le_rfl
    rw [mul_div_cancel₀ _ ha] at this
    linarith
  subst ha
  have hc' : 0 ≤ c := by
    by_contra hn
    have hb : 0 < b := by
      have := g 1 one_pos
      by_contra hb
      linarith
    have := g (-c / (2 * b)) (div_pos (by linarith) (by linarith))
    have e : b * (-c / (2 * b)) = -c / 2 := by field_simp
    rw [e] at this
    linarith
  obtain rfl : c = 0 := le_antisymm hc hc'
  have hb : b ≠ 0 := by
    rintro rfl
    obtain ⟨P, Q, hPQ⟩ := hf
    exact hPQ (by rw [h, h]; ring)
  ext p
  simp [h, hb]

/-- The claim `m1`. -/
theorem certificate :
    -- both sets are closed and convex, and they have no common point
    (IsClosed sea ∧ IsClosed garden ∧ Convex ℝ sea ∧ Convex ℝ garden ∧ sea ∩ garden = ∅) ∧
    -- a line that is not horizontal meets the sea; a horizontal line is a line `y = c`
    (∀ P v : Fin 2 → ℝ, v 1 ≠ 0 → (line P v ∩ sea).Nonempty) ∧
    (∀ P v : Fin 2 → ℝ, v ≠ 0 → v 1 = 0 → line P v = {p | p 1 = P 1}) ∧
    -- for `c ≤ 0` the line `y = c` lies in the sea
    (∀ c : ℝ, c ≤ 0 → {p : Fin 2 → ℝ | p 1 = c} ⊆ sea) ∧
    -- for `c > 0` the point `(2/c, c/2)` of the garden is below the line `y = c`, and the point
    -- `(1/c, c)` of the garden is on it
    (∀ c : ℝ, 0 < c → (![2 / c, c / 2] ∈ garden ∧ c / 2 < c) ∧
      ![1 / c, c] ∈ garden ∩ {p : Fin 2 → ℝ | p 1 = c}) ∧
    -- so every line touches one of the sets; the hyperplanes `f = 0` of the plane are lines
    (∀ P v : Fin 2 → ℝ, v ≠ 0 → (line P v ∩ (sea ∪ garden)).Nonempty) ∧
    (∀ f : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ, (∃ P Q, f P ≠ f Q) →
      (∃ P v, v ≠ 0 ∧ line P v = {p | f p = 0}) ∧ ({p | f p = 0} ∩ (sea ∪ garden)).Nonempty) ∧
    -- the line `y = 0` is a wall
    (∃ f, IsWall f sea garden ∧ {p | f p = 0} = {p : Fin 2 → ℝ | p 1 = 0}) ∧
    -- and it is the only one
    (∀ f, IsWall f sea garden ∨ IsWall f garden sea →
      {p | f p = 0} = {p : Fin 2 → ℝ | p 1 = 0}) ∧
    -- a point and a circle around it have no wall
    (∀ (P : Fin 2 → ℝ) (r : ℝ), 0 < r →
      ¬ ∃ f, IsWall f {P} (circle P r) ∨ IsWall f (circle P r) {P}) ∧
    -- two different lines that cross in a point `X` are convex, have only `X` in common, and have
    -- no wall
    ∀ P v Q w X : Fin 2 → ℝ, v ≠ 0 → w ≠ 0 → line P v ≠ line Q w → X ∈ line P v ∩ line Q w →
      Convex ℝ (line P v) ∧ Convex ℝ (line Q w) ∧ line P v ∩ line Q w = {X} ∧
      ¬ ∃ f, IsWall f (line P v) (line Q w) ∨ IsWall f (line Q w) (line P v) := by
  have meets : ∀ P v : Fin 2 → ℝ, v ≠ 0 → (line P v ∩ (sea ∪ garden)).Nonempty := fun P v hv =>
    let ⟨p, h1, h2⟩ := line_meets (P := P) hv
    ⟨p, h1, h2⟩
  refine ⟨⟨Gap.A_closed, garden_eq ▸ Gap.B_closed, Gap.A_convex, garden_eq ▸ Gap.B_convex,
    garden_eq ▸ Gap.no_common⟩, fun P v hv => ?_, fun P v => line_horizontal, fun c hc p hp => ?_,
    fun c hc => ⟨⟨below_fence hc, half_lt_self hc⟩, on_fence hc, by simp⟩, meets, fun f hf => ?_,
    ⟨(LinearMap.proj 1 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ).toAffineMap, ⟨⟨![0, 1], 0, by simp⟩,
      fun p hp => hp, fun p hp => ?_⟩, rfl⟩, ?_, ?_,
    fun P v Q w X hv hw hne hX => ⟨line_convex P v, line_convex Q w, lines_common hv hw hne hX, ?_⟩⟩
  · obtain ⟨p, hp, h0⟩ := line_height (P := P) hv 0
    exact ⟨p, hp, h0.le⟩
  · exact (show p 1 = c from hp).trans_le hc
  · obtain ⟨P, v, hv, h⟩ := line_in_zeros f hf
    exact ⟨⟨P, v, hv, h⟩, h ▸ meets P v hv⟩
  · rw [garden_eq] at hp
    exact (Gap.B_pos hp).le
  · rintro f (⟨hf, h1, h2⟩ | ⟨⟨P, Q, hPQ⟩, h1, h2⟩)
    · exact wall_is_coast hf h1 h2
    · rw [← wall_is_coast (f := -f) ⟨P, Q, by simpa using hPQ⟩ (fun p hp => by simpa using h2 p hp)
        fun p hp => by simpa using h1 p hp]
      ext p
      simp
  · rintro P r hr ⟨f, ⟨⟨Q, R, hQR⟩, h1, h2⟩ | ⟨⟨Q, R, hQR⟩, h1, h2⟩⟩
    · exact hQR (circle_const f hr (h1 P rfl) h2 Q R)
    · refine hQR (neg_injective ?_)
      exact circle_const (-f) hr (by simpa using h2 P rfl) (fun p hp => by simpa using h1 p hp) Q R
  · rintro ⟨f, h | h⟩
    · exact lines_no_wall hv hw hne ⟨X, hX⟩ f h
    · exact lines_no_wall hw hv hne.symm ⟨X, hX.symm⟩ f h

end Arche.Developments.SeaAndGarden.Claim1
