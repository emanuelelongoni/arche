import Arche.Lessons.Next.N10Table.Caustic

/-!
# Four bounces, always of the same length

Certificate for `geo.table.box.proof`.
-/

namespace Arche.Lessons.Next.N10Table.Box
open Arche.Lessons.Conics
open Arche.Lessons.Conics.Focal (Plane ellipse)
open Arche.Lessons.Conics.Reflection (h self_mem)
open SharedB

/-- Two lines are perpendicular: `(-v, u)` is a normal vector of the second if `(u, v)` is one of the
first. -/
def Perp (L₁ L₂ : Set Plane) : Prop :=
  ∃ u v w w' : ℝ, u ^ 2 + v ^ 2 = 1 ∧ L₁ = Line u v w ∧ L₂ = Line (-v) u w'

lemma Tan_eq (A B : ℝ) (P : Plane) : Tan A B P = Line (P 0 / A) (P 1 / B) 1 := by
  ext X; change _ = _ ↔ _ = _
  rw [mul_div_right_comm, mul_div_right_comm]

/-- Step 1, for one tangent `ux + vy = w` through `T` and the perpendicular line through `T`. -/
theorem step_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {T : Plane} {u v w w' : ℝ} (n : u ^ 2 + v ^ 2 = 1)
    (hT : T ∈ Line u v w) (hT' : T ∈ Line (-v) u w') (h1 : IsTangent (a ^ 2) (b ^ 2) (Line u v w)) :
    IsTangent (a ^ 2) (b ^ 2) (Line (-v) u w') ↔ ‖T‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have hT : u * T 0 + v * T 1 = w := hT
  have hT' : -v * T 0 + u * T 1 = w' := hT'
  rw [FocalProduct.step_one_ellipse (by positivity) (by positivity) (by linarith)] at h1
  rw [FocalProduct.step_one_ellipse (by positivity) (by positivity) (by linarith), norm_sq2]
  -- the two squares have the sum `|T|²`
  have sum : w ^ 2 + w' ^ 2 = T 0 ^ 2 + T 1 ^ 2 := by
    rw [← hT, ← hT']; linear_combination (T 0 ^ 2 + T 1 ^ 2) * n
  constructor <;> intro h2
  · linear_combination (a ^ 2 + b ^ 2) * n - h1 - h2 - sum
  · linear_combination (a ^ 2 + b ^ 2) * n - h1 - h2 - sum

/-- Different points of the ellipse have different tangents. -/
lemma Tan_inj {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {P Q : Plane} (hP : P ∈ ellipse a b)
    (hQ : Q ∈ ellipse a b) (e : Tan (a ^ 2) (b ^ 2) P = Tan (a ^ 2) (b ^ 2) Q) : P = Q := by
  by_contra ne
  have m : Q ∈ Tan (a ^ 2) (b ^ 2) P := by rw [e]; exact self_mem hQ
  exact (inner_side ha hb hP hQ (Ne.symm ne)).ne m

/-- Through a point outside the ellipse there are exactly two tangents. -/
theorem two_tangents {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {T : Plane}
    (hT : 1 < T 0 ^ 2 / a ^ 2 + T 1 ^ 2 / b ^ 2) :
    ∃ L₁ L₂, L₁ ≠ L₂ ∧ ∀ L, (IsTangent (a ^ 2) (b ^ 2) L ∧ T ∈ L) ↔ L = L₁ ∨ L = L₂ := by
  set ρ := T 0 ^ 2 / a ^ 2 + T 1 ^ 2 / b ^ 2 with hρ
  have ρ0 : 0 < ρ := by linarith
  set r := √(ρ - 1) with hr
  have r0 : 0 < r := Real.sqrt_pos.2 (by linarith)
  have r2 : r ^ 2 = ρ - 1 := Real.sq_sqrt (by linarith)
  -- the points of contact
  let C (m : ℝ) : Plane := !₂[a * (T 0 / a - m * (T 1 / b)) / ρ, b * (T 1 / b + m * (T 0 / a)) / ρ]
  have C0 (m) : C m 0 = a * (T 0 / a - m * (T 1 / b)) / ρ := rfl
  have C1 (m) : C m 1 = b * (T 1 / b + m * (T 0 / a)) / ρ := rfl
  have on (m : ℝ) (hm : m ^ 2 = ρ - 1) : C m ∈ ellipse a b := by
    change C m 0 ^ 2 / a ^ 2 + C m 1 ^ 2 / b ^ 2 = 1
    have : C m 0 ^ 2 / a ^ 2 + C m 1 ^ 2 / b ^ 2
        = (T 0 ^ 2 / a ^ 2 + T 1 ^ 2 / b ^ 2) * (1 + m ^ 2) / ρ ^ 2 := by
      rw [C0, C1]; field_simp; ring
    rw [this, ← hρ, hm]; field_simp; ring
  have thr (m : ℝ) : T ∈ Tan (a ^ 2) (b ^ 2) (C m) := by
    change C m 0 * T 0 / a ^ 2 + C m 1 * T 1 / b ^ 2 = 1
    have : C m 0 * T 0 / a ^ 2 + C m 1 * T 1 / b ^ 2 = (T 0 ^ 2 / a ^ 2 + T 1 ^ 2 / b ^ 2) / ρ := by
      rw [C0, C1]; field_simp; ring
    rw [this, ← hρ, div_self ρ0.ne']
  have p1 := on r r2
  have p2 := on (-r) (by rw [neg_sq, r2])
  refine ⟨Tan (a ^ 2) (b ^ 2) (C r), Tan (a ^ 2) (b ^ 2) (C (-r)), fun e => ?_, fun L => ⟨?_, ?_⟩⟩
  · have e := Tan_inj ha hb p1 p2 e
    have e0 : C r 0 = C (-r) 0 := by rw [← e]
    have e1 : C r 1 = C (-r) 1 := by rw [← e]
    rw [C0, C0] at e0; rw [C1, C1] at e1
    have z1 : T 1 = 0 := by
      rw [div_left_inj₀ ρ0.ne', mul_right_inj' ha.ne'] at e0
      have : r * (T 1 / b) = 0 := by linear_combination -e0 / 2
      have := (mul_eq_zero.1 this).resolve_left r0.ne'
      exact (div_eq_zero_iff.1 this).resolve_right hb.ne'
    have z0 : T 0 = 0 := by
      rw [div_left_inj₀ ρ0.ne', mul_right_inj' hb.ne'] at e1
      have : r * (T 0 / a) = 0 := by linear_combination e1 / 2
      have := (mul_eq_zero.1 this).resolve_left r0.ne'
      exact (div_eq_zero_iff.1 this).resolve_right ha.ne'
    rw [hρ, z0, z1] at hT; norm_num at hT
  · rintro ⟨⟨P, hP, rfl⟩, m⟩
    have m : P 0 * T 0 / a ^ 2 + P 1 * T 1 / b ^ 2 = 1 := m
    -- `m₀` is the determinant of the two vectors in the coordinates `x/a`, `y/b`
    set m₀ := (T 0 / a) * (P 1 / b) - (T 1 / b) * (P 0 / a) with hm₀
    have sq : m₀ ^ 2 = r ^ 2 := by
      rw [r2, hρ, hm₀]
      linear_combination (T 0 ^ 2 / a ^ 2 + T 1 ^ 2 / b ^ 2) * hP
        - (P 0 * T 0 / a ^ 2 + P 1 * T 1 / b ^ 2 + 1) * m
    have eP : P = C m₀ := by
      apply ext2
      · rw [C0, eq_div_iff ρ0.ne', hρ, hm₀]
        have : P 0 * (T 0 ^ 2 / a ^ 2 + T 1 ^ 2 / b ^ 2)
          - a * (T 0 / a - (T 0 / a * (P 1 / b) - T 1 / b * (P 0 / a)) * (T 1 / b))
          = T 0 * (P 0 * T 0 / a ^ 2 + P 1 * T 1 / b ^ 2 - 1) := by field_simp; ring
        rw [m] at this; linarith
      · rw [C1, eq_div_iff ρ0.ne', hρ, hm₀]
        have : P 1 * (T 0 ^ 2 / a ^ 2 + T 1 ^ 2 / b ^ 2)
          - b * (T 1 / b + (T 0 / a * (P 1 / b) - T 1 / b * (P 0 / a)) * (T 0 / a))
          = T 1 * (P 0 * T 0 / a ^ 2 + P 1 * T 1 / b ^ 2 - 1) := by field_simp; ring
        rw [m] at this; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 sq with h | h
    · left; rw [eP, h]
    · right; rw [eP, h]
  · rintro (rfl | rfl)
    · exact ⟨⟨_, p1, rfl⟩, thr _⟩
    · exact ⟨⟨_, p2, rfl⟩, thr _⟩

/-- Two different tangents through a point outside are all tangents through it. -/
lemma the_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {T : Plane}
    (hT : 1 < T 0 ^ 2 / a ^ 2 + T 1 ^ 2 / b ^ 2) {M₁ M₂ : Set Plane} (ne : M₁ ≠ M₂)
    (t1 : IsTangent (a ^ 2) (b ^ 2) M₁) (t2 : IsTangent (a ^ 2) (b ^ 2) M₂) (h1 : T ∈ M₁)
    (h2 : T ∈ M₂) (L : Set Plane) : (IsTangent (a ^ 2) (b ^ 2) L ∧ T ∈ L) ↔ L = M₁ ∨ L = M₂ := by
  obtain ⟨L₁, L₂, -, hL⟩ := two_tangents ha hb hT
  have c1 := (hL _).1 ⟨t1, h1⟩
  have c2 := (hL _).1 ⟨t2, h2⟩
  rw [hL]
  rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2
  · exact absurd (c1.trans c2.symm) ne
  · rw [c1, c2]
  · rw [c1, c2, or_comm]
  · exact absurd (c1.trans c2.symm) ne

/-- Part (a) for the two tangents through `T`. -/
theorem part_a {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {T : Plane} {L₁ L₂ : Set Plane} (ne : L₁ ≠ L₂)
    (hL : ∀ L, (IsTangent (a ^ 2) (b ^ 2) L ∧ T ∈ L) ↔ L = L₁ ∨ L = L₂) :
    Perp L₁ L₂ ↔ ‖T‖ ^ 2 = a ^ 2 + b ^ 2 := by
  obtain ⟨t1, m1⟩ := (hL L₁).2 (Or.inl rfl)
  obtain ⟨t2, m2⟩ := (hL L₂).2 (Or.inr rfl)
  constructor
  · rintro ⟨u, v, w, w', n, rfl, rfl⟩
    exact (step_one ha hb n m1 m2 t1).1 t2
  · intro hT
    -- the unit normal vector of `L₁`
    obtain ⟨u, v, w, n, e⟩ : ∃ u v w : ℝ, u ^ 2 + v ^ 2 = 1 ∧ L₁ = Line u v w := by
      obtain ⟨P, hP, e⟩ := t1
      have hk : 0 < κ a b P := κ_pos hP
      have r2 := Real.sq_sqrt hk.le
      have r0 := Real.sqrt_pos.2 hk
      generalize √(κ a b P) = r at r2 r0
      refine ⟨P 0 / a ^ 2 / r, P 1 / b ^ 2 / r, 1 / r, ?_, ?_⟩
      · rw [div_pow (P 0 / a ^ 2) r, div_pow (P 1 / b ^ 2) r, r2, ← add_div]; exact div_self hk.ne'
      · rw [e, Tan_eq]; ext X
        change P 0 / a ^ 2 * X 0 + P 1 / b ^ 2 * X 1 = 1 ↔
          P 0 / a ^ 2 / r * X 0 + P 1 / b ^ 2 / r * X 1 = 1 / r
        rw [div_mul_eq_mul_div (P 0 / a ^ 2) r, div_mul_eq_mul_div (P 1 / b ^ 2) r, ← add_div,
          div_left_inj₀ r0.ne']
    subst e
    have m' : T ∈ Line (-v) u (-v * T 0 + u * T 1) := rfl
    have t' := (step_one ha hb n m1 m' t1).2 hT
    rcases (hL _).1 ⟨t', m'⟩ with h | h
    · -- a line is not perpendicular to itself
      exfalso
      obtain ⟨r, -, h1, h2, -⟩ := Line_eq (by linarith) (by linarith) h.symm
      have : u ^ 2 + v ^ 2 = 0 := by linear_combination u * h2 - v * h1
      linarith
    · exact ⟨u, v, w, _, n, rfl, h.symm⟩

/-- If two points of the ellipse have parallel tangents, they are equal or opposite. -/
lemma parallel {a b : ℝ} {P Q : Plane} (hP : P ∈ ellipse a b) (hQ : Q ∈ ellipse a b)
    (d : P 0 * Q 1 - P 1 * Q 0 = 0) : Q = P ∨ Q = -P := by
  have eP : P 0 ^ 2 / a ^ 2 + P 1 ^ 2 / b ^ 2 = 1 := hP
  have eQ : Q 0 ^ 2 / a ^ 2 + Q 1 ^ 2 / b ^ 2 = 1 := hQ
  set l := P 0 * Q 0 / a ^ 2 + P 1 * Q 1 / b ^ 2 with hl
  have q0 : Q 0 = l * P 0 := by
    rw [hl]; linear_combination (-Q 0) * eP - P 1 / b ^ 2 * d
  have q1 : Q 1 = l * P 1 := by
    rw [hl]; linear_combination (-Q 1) * eP + P 0 / a ^ 2 * d
  have l2 : l ^ 2 = 1 := by
    rw [q0, q1] at eQ; linear_combination eQ - l ^ 2 * eP
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (l2.trans (one_pow 2).symm) with h | h
  · left; exact ext2 (by rw [q0, h, one_mul]) (by rw [q1, h, one_mul])
  · right; exact ext2 (by rw [q0, h]; simp) (by rw [q1, h]; simp)

/-- Step 2, for a chord whose tangents meet in `T`. -/
theorem step_two {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) {P Q T : Plane}
    (ne : Q ≠ P) (hP : T ∈ Tan (a ^ 2) (b ^ 2) P) (hQ : T ∈ Tan (a ^ 2) (b ^ 2) Q) :
    IsTangent ((a ^ 2 / s) ^ 2) ((b ^ 2 / s) ^ 2) (thru P Q) ↔ ‖T‖ = s := by
  have hP : P 0 * T 0 / a ^ 2 + P 1 * T 1 / b ^ 2 = 1 := hP
  have hQ : Q 0 * T 0 / a ^ 2 + Q 1 * T 1 / b ^ 2 = 1 := hQ
  have n : 0 < (T 0 / a ^ 2) ^ 2 + (T 1 / b ^ 2) ^ 2 := by
    by_contra! H
    have h0 : T 0 / a ^ 2 = 0 := by nlinarith [sq_nonneg (T 0 / a ^ 2), sq_nonneg (T 1 / b ^ 2)]
    have h1 : T 1 / b ^ 2 = 0 := by nlinarith [sq_nonneg (T 0 / a ^ 2), sq_nonneg (T 1 / b ^ 2)]
    rw [mul_div_assoc, mul_div_assoc, h0, h1] at hP; simp at hP
  rw [thru_eq (u := T 0 / a ^ 2) (v := T 1 / b ^ 2) (w := 1) ne n
    (by change _ = _; linear_combination hP) (by change _ = _; linear_combination hQ),
    FocalProduct.step_one_ellipse (by positivity) (by positivity) n,
    ← sq_eq_sq₀ (norm_nonneg _) hs.le, norm_sq2]
  have : (a ^ 2 / s) ^ 2 * (T 0 / a ^ 2) ^ 2 + (b ^ 2 / s) ^ 2 * (T 1 / b ^ 2) ^ 2
      = (T 0 ^ 2 + T 1 ^ 2) / s ^ 2 := by field_simp
  rw [this, one_pow, div_eq_one_iff_eq (by positivity)]

/-- Part (b). -/
theorem part_b {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) {P Q : Plane} (hP : P ∈ ellipse a b)
    (hQ : Q ∈ ellipse a b) (ne : Q ≠ P) :
    IsTangent ((a ^ 2 / s) ^ 2) ((b ^ 2 / s) ^ 2) (thru P Q) ↔
      ∃ T, T ∈ Tan (a ^ 2) (b ^ 2) P ∧ T ∈ Tan (a ^ 2) (b ^ 2) Q ∧ ‖T‖ = s := by
  constructor
  · intro ht
    by_cases d : P 0 * Q 1 - P 1 * Q 0 = 0
    · -- parallel tangents: the chord passes through `0`
      exfalso
      have e := (parallel hP hQ d).resolve_left ne
      obtain ⟨u, v, w, n, e'⟩ := exists_unit ne
      have m1 : u * P 0 + v * P 1 = w := by
        have := left_mem P Q; rw [e'] at this; exact this
      have m2 : u * Q 0 + v * Q 1 = w := by
        have := right_mem P Q; rw [e'] at this; exact this
      have w0 : w = 0 := by
        rw [e] at m2; simp only [PiLp.neg_apply] at m2; linarith
      rw [e', w0] at ht
      exact FocalProduct.not_through_centre ht
    · set D := P 0 * Q 1 - P 1 * Q 0 with hD
      let T : Plane := !₂[a ^ 2 * (Q 1 - P 1) / D, b ^ 2 * (P 0 - Q 0) / D]
      have hT1 : T ∈ Tan (a ^ 2) (b ^ 2) P := by
        change P 0 * (a ^ 2 * (Q 1 - P 1) / D) / a ^ 2 + P 1 * (b ^ 2 * (P 0 - Q 0) / D) / b ^ 2 = 1
        field_simp; rw [hD]; ring
      have hT2 : T ∈ Tan (a ^ 2) (b ^ 2) Q := by
        change Q 0 * (a ^ 2 * (Q 1 - P 1) / D) / a ^ 2 + Q 1 * (b ^ 2 * (P 0 - Q 0) / D) / b ^ 2 = 1
        field_simp; rw [hD]; ring
      exact ⟨T, hT1, hT2, (step_two ha hb hs ne hT1 hT2).1 ht⟩
  · rintro ⟨T, h1, h2, h3⟩
    exact (step_two ha hb hs ne h1 h2).2 h3

/-- A point with `|T|² = a² + b²` is outside the ellipse. -/
lemma outside {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {T : Plane} (hT : ‖T‖ ^ 2 = a ^ 2 + b ^ 2) :
    1 < T 0 ^ 2 / a ^ 2 + T 1 ^ 2 / b ^ 2 := by
  rw [norm_sq2] at hT
  have n0 : 0 ≤ T 0 ^ 2 / a ^ 2 := by positivity
  have n1 : 0 ≤ T 1 ^ 2 / b ^ 2 := by positivity
  by_contra! H
  have h0 : T 0 ^ 2 = T 0 ^ 2 / a ^ 2 * a ^ 2 := by field_simp
  have h1 : T 1 ^ 2 = T 1 ^ 2 / b ^ 2 * b ^ 2 := by field_simp
  set p := T 0 ^ 2 / a ^ 2
  set q := T 1 ^ 2 / b ^ 2
  have e : a ^ 2 * (1 - p) + b ^ 2 * (1 - q) = 0 := by linear_combination h0 + h1 - hT
  have z := mul_nonneg (sq_nonneg a) (by linarith : 0 ≤ 1 - p)
  have z' := mul_nonneg (sq_nonneg b) (by linarith : 0 ≤ 1 - q)
  have p1 : a ^ 2 * (1 - p) = 0 := by linarith
  have q1 : b ^ 2 * (1 - q) = 0 := by linarith
  have p2 := (mul_eq_zero.1 p1).resolve_left (by positivity)
  have q2 := (mul_eq_zero.1 q1).resolve_left (by positivity)
  linarith

/-- By (a) and (b) the tangents at the ends of a chord that touches `D` are perpendicular. -/
lemma perp_ends {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (hs2 : s ^ 2 = a ^ 2 + b ^ 2)
    {P Q : Plane} (hP : P ∈ ellipse a b) (hQ : Q ∈ ellipse a b) (ne : Q ≠ P)
    (ht : IsTangent ((a ^ 2 / s) ^ 2) ((b ^ 2 / s) ^ 2) (thru P Q)) :
    P 0 / a ^ 2 * (Q 0 / a ^ 2) + P 1 / b ^ 2 * (Q 1 / b ^ 2) = 0 := by
  obtain ⟨T, h1, h2, h3⟩ := (part_b ha hb hs hP hQ ne).1 ht
  have h4 : ‖T‖ ^ 2 = a ^ 2 + b ^ 2 := by rw [h3, hs2]
  have neT : Tan (a ^ 2) (b ^ 2) P ≠ Tan (a ^ 2) (b ^ 2) Q := fun e => ne (Tan_inj ha hb hP hQ e).symm
  have hL' := the_two ha hb (outside ha hb h4) neT ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩ h1 h2
  obtain ⟨u, v, w, w', n, e1, e2⟩ := (part_a ha hb neT hL').2 h4
  rw [Tan_eq] at e1 e2
  obtain ⟨r, -, x1, y1, -⟩ := Line_eq (by linarith) (κ_pos hP) e1.symm
  obtain ⟨r', -, x2, y2, -⟩ := Line_eq (by linarith) (κ_pos hQ) e2.symm
  rw [x1, y1, x2, y2]; ring

/-- Step 3. After two bounces the ball is at the opposite point. -/
theorem step_three {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (hs2 : s ^ 2 = a ^ 2 + b ^ 2)
    {P Q R : Plane} (hP : P ∈ ellipse a b) (hQ : Q ∈ ellipse a b) (hR : R ∈ ellipse a b)
    (nQ : Q ≠ P) (nR : R ≠ Q) (hB : Bounce a b P Q R)
    (t1 : IsTangent ((a ^ 2 / s) ^ 2) ((b ^ 2 / s) ^ 2) (thru P Q))
    (t2 : IsTangent ((a ^ 2 / s) ^ 2) ((b ^ 2 / s) ^ 2) (thru Q R)) : R = -P := by
  have p1 := perp_ends ha hb hs hs2 hP hQ nQ t1
  have p2 := perp_ends ha hb hs hs2 hQ hR nR t2
  have kQ : 0 < κ a b Q := κ_pos hQ
  -- the first and the third tangent are parallel
  have par : P 0 * R 1 - P 1 * R 0 = 0 := by
    have : κ a b Q * (P 0 / a ^ 2 * (R 1 / b ^ 2) - P 1 / b ^ 2 * (R 0 / a ^ 2)) = 0 := by
      unfold κ
      linear_combination (Q 0 / a ^ 2 * (R 1 / b ^ 2) - Q 1 / b ^ 2 * (R 0 / a ^ 2)) * p1
        + (P 0 / a ^ 2 * (Q 1 / b ^ 2) - P 1 / b ^ 2 * (Q 0 / a ^ 2)) * p2
    have := (mul_eq_zero.1 this).resolve_left kQ.ne'
    field_simp at this; linarith
  refine (parallel hP hR par).resolve_left fun e => ?_
  -- otherwise the line `PQ` is perpendicular to the tangent at `Q`, so it is the tangent at `P`
  obtain ⟨r, r0, e0, e1⟩ := bounce_dir ha hb hP hQ hR nQ.symm nR hB
  rw [e] at e0 e1
  have i := inner_side ha hb hP hQ nQ
  have hP' : P 0 ^ 2 / a ^ 2 + P 1 ^ 2 / b ^ 2 = 1 := hP
  have : (1 + r) * (h a b P Q - 1) = 0 := by
    unfold h at e0 e1 ⊢
    linear_combination (-(P 0 / a ^ 2)) * e0 - P 1 / b ^ 2 * e1 + (1 + r) * hP'
      + 2 * r * ((1 - (Q 0 * P 0 / a ^ 2 + Q 1 * P 1 / b ^ 2)) / κ a b Q) * p1
  rcases mul_eq_zero.1 this with h | h <;> linarith

/-- Two perpendicular unit vectors are coordinates for the length. -/
lemma pythagoras {e₀ e₁ f₀ f₁ : ℝ} (he : e₀ ^ 2 + e₁ ^ 2 = 1) (hf : f₀ ^ 2 + f₁ ^ 2 = 1)
    (o : e₀ * f₀ + e₁ * f₁ = 0) (x y : ℝ) :
    (e₀ * x + e₁ * y) ^ 2 + (f₀ * x + f₁ * y) ^ 2 = x ^ 2 + y ^ 2 := by
  have h0 : f₀ = -(e₀ * f₁ - e₁ * f₀) * e₁ := by linear_combination (-f₀) * he + e₀ * o
  have h1 : f₁ = (e₀ * f₁ - e₁ * f₀) * e₀ := by linear_combination (-f₁) * he + e₁ * o
  have d : (e₀ * f₁ - e₁ * f₀) ^ 2 = 1 := by
    linear_combination (f₀ ^ 2 + f₁ ^ 2) * he + hf - (e₀ * f₀ + e₁ * f₁) * o
  set D := e₀ * f₁ - e₁ * f₀
  rw [h0, h1]
  linear_combination (x ^ 2 + y ^ 2) * he + (e₀ * y - e₁ * x) ^ 2 * d

/-- Step 4. The first two sides have together the length `2s`. -/
theorem step_four {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (hs2 : s ^ 2 = a ^ 2 + b ^ 2)
    {P Q R : Plane} (hP : P ∈ ellipse a b) (hQ : Q ∈ ellipse a b) (hR : R ∈ ellipse a b)
    (nQ : Q ≠ P) (nR : R ≠ Q) (hB : Bounce a b P Q R)
    (t1 : IsTangent ((a ^ 2 / s) ^ 2) ((b ^ 2 / s) ^ 2) (thru P Q)) (opp : R = -P) :
    dist P Q + dist Q R = 2 * s := by
  have o := perp_ends ha hb hs hs2 hP hQ nQ t1
  obtain ⟨T, h1, h2, h3⟩ := (part_b ha hb hs hP hQ nQ).1 t1
  have h1 : P 0 * T 0 / a ^ 2 + P 1 * T 1 / b ^ 2 = 1 := h1
  have h2 : Q 0 * T 0 / a ^ 2 + Q 1 * T 1 / b ^ 2 = 1 := h2
  have hP' : P 0 ^ 2 / a ^ 2 + P 1 ^ 2 / b ^ 2 = 1 := hP
  have hQ' : Q 0 ^ 2 / a ^ 2 + Q 1 ^ 2 / b ^ 2 = 1 := hQ
  -- the unit normal vectors `(e₀, e₁)`, `(f₀, f₁)` of the two tangents, and `p`, `q`
  have kP : 0 < κ a b P := κ_pos hP
  have kQ : 0 < κ a b Q := κ_pos hQ
  obtain ⟨p, p0, hp⟩ : ∃ p : ℝ, 0 < p ∧ p ^ 2 * κ a b P = 1 :=
    ⟨(√(κ a b P))⁻¹, by positivity, by rw [inv_pow, Real.sq_sqrt kP.le, inv_mul_cancel₀ kP.ne']⟩
  obtain ⟨q, q0, hq⟩ : ∃ q : ℝ, 0 < q ∧ q ^ 2 * κ a b Q = 1 :=
    ⟨(√(κ a b Q))⁻¹, by positivity, by rw [inv_pow, Real.sq_sqrt kQ.le, inv_mul_cancel₀ kQ.ne']⟩
  have ue : (p * (P 0 / a ^ 2)) ^ 2 + (p * (P 1 / b ^ 2)) ^ 2 = 1 := by
    rw [← hp]; unfold κ; ring
  have uf : (q * (Q 0 / a ^ 2)) ^ 2 + (q * (Q 1 / b ^ 2)) ^ 2 = 1 := by
    rw [← hq]; unfold κ; ring
  have pyth := pythagoras ue uf (by linear_combination p * q * o)
  -- `(p, q)` is the common point of the two tangents
  have pq : p ^ 2 + q ^ 2 = s ^ 2 := by
    rw [← h3, norm_sq2, ← pyth (T 0) (T 1)]
    rw [show p * (P 0 / a ^ 2) * T 0 + p * (P 1 / b ^ 2) * T 1 = p by linear_combination p * h1,
      show q * (Q 0 / a ^ 2) * T 0 + q * (Q 1 / b ^ 2) * T 1 = q by linear_combination q * h2]
  -- the bounce at `Q` changes the sign of the second coordinate of the direction
  obtain ⟨r, r0, e0, e1⟩ := bounce_dir ha hb hP hQ hR nQ.symm nR hB
  set t := (1 - h a b Q P) / κ a b Q with ht
  have tk : t * κ a b Q = 1 - h a b Q P := div_mul_cancel₀ _ kQ.ne'
  have X2 : p * (P 0 / a ^ 2) * (R 0 - Q 0) + p * (P 1 / b ^ 2) * (R 1 - Q 1)
      = r * (p * (P 0 / a ^ 2) * (Q 0 - P 0) + p * (P 1 / b ^ 2) * (Q 1 - P 1)) := by
    rw [e0, e1]; linear_combination (-2) * r * t * p * o
  have Y2 : q * (Q 0 / a ^ 2) * (R 0 - Q 0) + q * (Q 1 / b ^ 2) * (R 1 - Q 1)
      = -(r * (q * (Q 0 / a ^ 2) * (Q 0 - P 0) + q * (Q 1 / b ^ 2) * (Q 1 - P 1))) := by
    rw [e0, e1]
    unfold κ h at tk
    linear_combination (-2) * r * q * tk + 2 * r * q * hQ'
  -- so the second side has `r` times the length of the first
  have len : dist Q R = r * dist P Q := by
    rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, dist_comm Q R, dist_comm P Q, dist_sq2,
      dist_sq2, ← pyth (R 0 - Q 0) (R 1 - Q 1), ← pyth (Q 0 - P 0) (Q 1 - P 1), X2, Y2]
    ring
  -- `X` changes from `p` to `-p`, and `Y` from `q` to `-q`
  have R0 : R 0 = -P 0 := by rw [opp]; rfl
  have R1 : R 1 = -P 1 := by rw [opp]; rfl
  have dX : (1 + r) * (p * (P 0 / a ^ 2) * (Q 0 - P 0) + p * (P 1 / b ^ 2) * (Q 1 - P 1)) = -2 * p := by
    rw [R0, R1] at X2
    linear_combination -X2 - 2 * p * hP'
  have dY : (1 + r) * (q * (Q 0 / a ^ 2) * (Q 0 - P 0) + q * (Q 1 / b ^ 2) * (Q 1 - P 1)) = 2 * q := by
    rw [R0, R1] at Y2
    linear_combination Y2 + 2 * q * hQ'
  have sq : (dist P Q + dist Q R) ^ 2 = (2 * s) ^ 2 := by
    have : (dist P Q + dist Q R) ^ 2 = (1 + r) ^ 2 * dist Q P ^ 2 := by
      rw [len, dist_comm Q P]; ring
    rw [this, dist_sq2, ← pyth (Q 0 - P 0) (Q 1 - P 1), mul_add, ← mul_pow, ← mul_pow, dX, dY]
    linear_combination 4 * pq
  exact (sq_eq_sq₀ (by positivity) (by positivity)).1 sq

/-- geo.table.box.proof. The two ellipses, and the parts (a), (b) and (c). -/
theorem box {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    let s := √(a ^ 2 + b ^ 2)
    let c := √(a ^ 2 - b ^ 2)
    -- `D` lies inside `S` and has the same foci
    (∀ X : Plane, X 0 ^ 2 / (a ^ 2 / s) ^ 2 + X 1 ^ 2 / (b ^ 2 / s) ^ 2 ≤ 1 →
      X 0 ^ 2 / a ^ 2 + X 1 ^ 2 / b ^ 2 < 1) ∧
    ellipse a b = {X | dist X !₂[c, 0] + dist X !₂[-c, 0] = 2 * a} ∧
    ellipse (a ^ 2 / s) (b ^ 2 / s) = {X | dist X !₂[c, 0] + dist X !₂[-c, 0] = 2 * (a ^ 2 / s)} ∧
    -- (a)
    (∀ T : Plane, 1 < T 0 ^ 2 / a ^ 2 + T 1 ^ 2 / b ^ 2 → ∃ L₁ L₂, L₁ ≠ L₂ ∧
      (∀ L, (IsTangent (a ^ 2) (b ^ 2) L ∧ T ∈ L) ↔ L = L₁ ∨ L = L₂) ∧ (Perp L₁ L₂ ↔ ‖T‖ = s)) ∧
    -- (b)
    (∀ P ∈ ellipse a b, ∀ Q ∈ ellipse a b, Q ≠ P →
      (IsTangent ((a ^ 2 / s) ^ 2) ((b ^ 2 / s) ^ 2) (thru P Q) ↔
        ∃ T, T ∈ Tan (a ^ 2) (b ^ 2) P ∧ T ∈ Tan (a ^ 2) (b ^ 2) Q ∧ ‖T‖ = s)) ∧
    -- (c)
    ∀ P : ℕ → Plane, IsPath a b P →
      IsTangent ((a ^ 2 / s) ^ 2) ((b ^ 2 / s) ^ 2) (thru (P 0) (P 1)) →
      P 4 = P 0 ∧ P 1 - P 0 = P 2 - P 3 ∧ P 2 ∉ thru (P 0) (P 1) ∧
        dist (P 0) (P 1) + dist (P 1) (P 2) + dist (P 2) (P 3) + dist (P 3) (P 0) = 4 * s := by
  intro s c
  have ha : 0 < a := hb.trans hab
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hc : 0 < c := Real.sqrt_pos.2 (by nlinarith)
  have hc2 : c ^ 2 = a ^ 2 - b ^ 2 := Real.sq_sqrt (by nlinarith)
  have hc2' : c ^ 2 = (a ^ 2 / s) ^ 2 - (b ^ 2 / s) ^ 2 := by
    rw [hc2, div_pow, div_pow, ← sub_div, hs2]; field_simp; ring
  have ha' : 0 < a ^ 2 / s := by positivity
  have hb' : 0 < b ^ 2 / s := by positivity
  refine ⟨fun X hX => ?_, (FocalProduct.foci_ellipse ha hb hc).2 (by linarith),
    (FocalProduct.foci_ellipse ha' hb' hc).2 (by linarith), fun T hT => ?_,
    fun P hP Q hQ ne => part_b ha hb hs hP hQ ne, fun P hP ht => ?_⟩
  · have e0 : X 0 ^ 2 / a ^ 2 = X 0 ^ 2 / (a ^ 2 / s) ^ 2 * (a ^ 2 / s ^ 2) := by field_simp
    have e1 : X 1 ^ 2 / b ^ 2 = X 1 ^ 2 / (b ^ 2 / s) ^ 2 * (b ^ 2 / s ^ 2) := by field_simp
    have l1 : b ^ 2 / s ^ 2 ≤ a ^ 2 / s ^ 2 := by gcongr
    have l2 : a ^ 2 / s ^ 2 < 1 := by rw [div_lt_one (by positivity), hs2]; nlinarith
    have n1 : 0 ≤ X 1 ^ 2 / (b ^ 2 / s) ^ 2 := by positivity
    have l0 : 0 < a ^ 2 / s ^ 2 := by positivity
    rw [e0, e1]
    nlinarith [mul_le_mul_of_nonneg_left l1 n1, mul_le_mul_of_nonneg_right hX l0.le]
  · obtain ⟨L₁, L₂, ne, hL⟩ := two_tangents ha hb hT
    refine ⟨L₁, L₂, ne, hL, ?_⟩
    rw [part_a ha hb ne hL, ← hs2, sq_eq_sq₀ (norm_nonneg _) hs.le]
  · have touch := Caustic.all_touch hb hab.le hc.le hc2 ha' hb' hc2' hP ht
    have opp (i) : P (i + 2) = -P i := step_three ha hb hs hs2 (hP.on i) (hP.on (i + 1))
      (hP.on (i + 2)) (hP.ne i) (hP.ne (i + 1)) (hP.bounce i) (touch i) (touch (i + 1))
    have o2 : P 2 = -P 0 := opp 0
    have o3 : P 3 = -P 1 := opp 1
    have o4 : P 4 = P 0 := by rw [opp 2, o2, neg_neg]
    have half := step_four ha hb hs hs2 (hP.on 0) (hP.on 1) (hP.on 2) (hP.ne 0) (hP.ne 1)
      (hP.bounce 0) (touch 0) o2
    refine ⟨o4, by rw [o2, o3]; abel, fun m => ?_, ?_⟩
    · have ne : P 2 ≠ P 0 := by
        intro e
        rw [o2] at e
        have z0 : -P 0 0 = P 0 0 := congrArg (fun X : Plane => X 0) e
        have z1 : -P 0 1 = P 0 1 := congrArg (fun X : Plane => X 1) e
        have on : P 0 0 ^ 2 / a ^ 2 + P 0 1 ^ 2 / b ^ 2 = 1 := hP.on 0
        rw [show P 0 0 = 0 by linarith, show P 0 1 = 0 by linarith] at on
        norm_num at on
      exact hP.ne 1 (second_unique ha hb (hP.on 0) (hP.on 1) (hP.on 2) (hP.ne 0) ne m)
    · have l2 : dist (P 2) (P 3) = dist (P 0) (P 1) := by rw [o2, o3, dist_neg_neg]
      have l3 : dist (P 3) (P 0) = dist (P 1) (P 2) := by rw [o2, o3, ← dist_neg_neg, neg_neg]
      rw [l2, l3]; linarith

/-- The numbers of the last sentence of the statement. -/
theorem box_example : √((4 : ℝ) ^ 2 + 3 ^ 2) = 5 ∧ (4 : ℝ) ^ 2 / 5 = 3.2 ∧ (3 : ℝ) ^ 2 / 5 = 1.8 ∧
    4 * √((4 : ℝ) ^ 2 + 3 ^ 2) = 20 := by
  have : √((4 : ℝ) ^ 2 + 3 ^ 2) = 5 := by
    rw [show (4 : ℝ) ^ 2 + 3 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [this]; norm_num

end Arche.Lessons.Next.N10Table.Box
