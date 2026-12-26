import Arche.Lessons.Next.N10Table.Box
import Arche.Lessons.Next.N10Table.SharedBMap

/-!
# An ellipse in a circle with the same centre

Certificate for `geo.table.centred-circle.proof`. Poncelet's theorem and the map `T` come from
`Conics/Poncelet.lean`.
-/

namespace Arche.Lessons.Next.N10Table.CentredCircle
open Arche.Lessons.Conics.Focal (Plane ellipse)
open Arche.Lessons.Conics.TangentMap Arche.Lessons.Conics.Poncelet
open SharedB SharedBMap

/-- The mirror image in the axis `x = 0`. -/
def ϱ (X : ℝ × ℝ) : ℝ × ℝ := (-X.1, X.2)

/-- The vectors `X - Q` and `Y - Q` are perpendicular exactly if the lines are. -/
lemma perp_thru {Q X Y : Plane} (hX : X ≠ Q) (hY : Y ≠ Q) :
    Box.Perp (thru Q X) (thru Q Y) ↔
      (X 0 - Q 0) * (Y 0 - Q 0) + (X 1 - Q 1) * (Y 1 - Q 1) = 0 := by
  constructor
  · rintro ⟨u, v, w, w', n, e1, e2⟩
    have a1 : u * Q 0 + v * Q 1 = w := by have := left_mem Q X; rw [e1] at this; exact this
    have a2 : u * X 0 + v * X 1 = w := by have := right_mem Q X; rw [e1] at this; exact this
    have b1 : -v * Q 0 + u * Q 1 = w' := by have := left_mem Q Y; rw [e2] at this; exact this
    have b2 : -v * Y 0 + u * Y 1 = w' := by have := right_mem Q Y; rw [e2] at this; exact this
    have a : u * (X 0 - Q 0) + v * (X 1 - Q 1) = 0 := by linear_combination a2 - a1
    have b : -v * (Y 0 - Q 0) + u * (Y 1 - Q 1) = 0 := by linear_combination b2 - b1
    linear_combination (-((X 0 - Q 0) * (Y 0 - Q 0) + (X 1 - Q 1) * (Y 1 - Q 1))) * n
      + (u * (Y 0 - Q 0) + v * (Y 1 - Q 1)) * a + (u * (X 1 - Q 1) - v * (X 0 - Q 0)) * b
  · intro o
    obtain ⟨u, v, w, n, e⟩ := exists_unit hX
    have a1 : u * Q 0 + v * Q 1 = w := by have := left_mem Q X; rw [e] at this; exact this
    have a2 : u * X 0 + v * X 1 = w := by have := right_mem Q X; rw [e] at this; exact this
    refine ⟨u, v, w, -v * Q 0 + u * Q 1, n, e, thru_eq hY (by linarith) rfl ?_⟩
    change -v * Y 0 + u * Y 1 = _
    have d := ne2 hX
    have a : u * (X 0 - Q 0) + v * (X 1 - Q 1) = 0 := by linear_combination a2 - a1
    have : ((X 0 - Q 0) ^ 2 + (X 1 - Q 1) ^ 2) * (-v * (Y 0 - Q 0) + u * (Y 1 - Q 1)) = 0 := by
      linear_combination (u * (X 1 - Q 1) - v * (X 0 - Q 0)) * o
        + ((X 0 - Q 0) * (Y 1 - Q 1) - (X 1 - Q 1) * (Y 0 - Q 0)) * a
    linear_combination (mul_eq_zero.1 this).resolve_left d.ne'

section
variable {a b R : ℝ} (ha : 0 < a) (hb : 0 < b)

/-- Step 1. The second point `Q` of a tangent through `(0, R)` is not on the axis and has the height
`h = R (a² + b² - R²) / (a² - b² + R²)`. -/
theorem step_one {Q : ℝ × ℝ} (hQ : Q.1 ^ 2 + Q.2 ^ 2 = R ^ 2)
    (ne : Q ≠ (0, R))
    (ht : Touches (std (a ^ 2) (b ^ 2) (by positivity) (by positivity)).D (0, R) Q) :
    Q.1 ≠ 0 ∧ Q.2 = R * (a ^ 2 + b ^ 2 - R ^ 2) / (a ^ 2 - b ^ 2 + R ^ 2) := by
  have ne' : toP Q ≠ toP (0, R) := fun h => ne (toP_inj h)
  rw [touches_std _ _ ne] at ht
  -- the vertical line is no tangent
  have x0 : Q.1 ≠ 0 := by
    intro h0
    rw [thru_eq (u := 1) (v := 0) (w := 0) ne' (by norm_num)
      (by change (1 : ℝ) * 0 + 0 * R = 0; ring) (by change 1 * Q.1 + 0 * Q.2 = 0; rw [h0]; ring)] at ht
    exact FocalProduct.not_through_centre ht
  refine ⟨x0, ?_⟩
  -- the line `y = mx + R`
  obtain ⟨m, hm⟩ : ∃ m, Q.2 = m * Q.1 + R := ⟨(Q.2 - R) / Q.1, by field_simp; ring⟩
  rw [thru_eq (u := m) (v := -1) (w := -R) ne' (by positivity)
    (by change m * 0 + -1 * R = -R; ring) (by change m * Q.1 + -1 * Q.2 = -R; rw [hm]; ring),
    FocalProduct.step_one_ellipse (by positivity) (by positivity) (by positivity)] at ht
  have m2 : a ^ 2 * m ^ 2 = R ^ 2 - b ^ 2 := by linear_combination ht
  have x1 : Q.1 * (1 + m ^ 2) = -2 * m * R := by
    rw [hm] at hQ
    apply mul_left_cancel₀ x0
    linear_combination hQ
  have y1 : Q.2 * (1 + m ^ 2) = R * (1 - m ^ 2) := by rw [hm]; linear_combination m * x1
  have d : 0 < a ^ 2 - b ^ 2 + R ^ 2 := by nlinarith [sq_nonneg R]
  rw [eq_div_iff d.ne']
  linear_combination a ^ 2 * y1 - (Q.2 + R) * m2

end

/-- Step 2, the equation for `R`. -/
theorem step_two_equation {a b R y : ℝ} (hb : 0 < b) (hab : b < a) (hR : a < R)
    (hy : y = R * (a ^ 2 + b ^ 2 - R ^ 2) / (a ^ 2 - b ^ 2 + R ^ 2)) : y ^ 2 = b ^ 2 ↔ R = a + b := by
  have d : 0 < a ^ 2 - b ^ 2 + R ^ 2 := by nlinarith [sq_nonneg R]
  rw [eq_div_iff d.ne'] at hy
  -- `h = -b` and `h = b`, multiplied with the denominator
  have minus : y = -b ↔ (R - a - b) * (R + a - b) * (R + b) = 0 := by
    constructor
    · rintro rfl; linear_combination hy
    · intro h; apply mul_right_cancel₀ d.ne'; linear_combination hy - h
  have plus : y = b ↔ (R - a + b) * (R + a + b) * (R - b) = 0 := by
    constructor
    · rintro rfl; linear_combination hy
    · intro h; apply mul_right_cancel₀ d.ne'; linear_combination hy - h
  have p1 : R + a - b ≠ 0 := by linarith
  have p2 : R + b ≠ 0 := by linarith
  have q1 : R - a + b ≠ 0 := by linarith
  have q2 : R + a + b ≠ 0 := by linarith
  have q3 : R - b ≠ 0 := by linarith
  rw [sq_eq_sq_iff_eq_or_eq_neg, plus, minus]
  constructor
  · rintro (h | h)
    · simp [q1, q2, q3] at h
    · have := (mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_right p2)).resolve_right p1
      linarith
  · rintro rfl; right; ring

/-- geo.table.centred-circle.proof. `T` is the map of Poncelet's theorem for the circle `S` with the radius
`R` and the ellipse `D`. -/
theorem centred_circle {a b R : ℝ} (hb : 0 < b) (hab : b < a) (hR : a < R) :
    let S := std (R ^ 2) (R ^ 2) (by nlinarith) (by nlinarith)
    let D := std (a ^ 2) (b ^ 2) (by nlinarith) (by positivity)
    D.D ⊆ S.inside ∧ (∃! T, IsTangentMap S D T) ∧ ∀ T, IsTangentMap S D T →
      ((∀ P, T^[3] P = P) ↔ R = a + b) ∧ ((∀ P, T^[4] P = P) ↔ R ^ 2 = a ^ 2 + b ^ 2) := by
  intro S D
  have ha : 0 < a := hb.trans hab
  have R0 : 0 < R := ha.trans hR
  have onS (X : ℝ × ℝ) : X ∈ S.curve ↔ X.1 ^ 2 + X.2 ^ 2 = R ^ 2 := by
    rw [mem_curve_std, ← add_div, div_eq_one_iff_eq (by positivity)]
  have inside : D.D ⊆ S.inside := by
    intro X hX
    rw [mem_D_std] at hX
    rw [mem_inside_std, ← add_div, div_lt_one (by positivity)]
    have e0 : X.1 ^ 2 = X.1 ^ 2 / a ^ 2 * a ^ 2 := by field_simp
    have e1 : X.2 ^ 2 = X.2 ^ 2 / b ^ 2 * b ^ 2 := by field_simp
    have n1 : 0 ≤ X.2 ^ 2 / b ^ 2 := by positivity
    have l1 : b ^ 2 ≤ a ^ 2 := by nlinarith
    have l2 : a ^ 2 < R ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left l1 n1, mul_le_mul_of_nonneg_right hX (sq_nonneg a)]
  obtain ⟨ex, pon⟩ := poncelet inside
  refine ⟨inside, ex, fun T hT => ?_⟩
  obtain ⟨inj, surj⟩ := T_bij inside hT
  -- begin at the top of the circle
  let P : S.curve := ⟨(0, R), (onS _).2 (by ring)⟩
  have top (n : ℕ) (hn : 1 ≤ n) : (∀ X, T^[n] X = X) ↔ T^[n] P = P :=
    ⟨fun h => h P, fun h => pon T hT n hn P h⟩
  obtain ⟨Q', hQ'⟩ := surj P
  set Q := T P with hQ
  have hts := hT P
  have qh := step_one ha hb ((onS _).1 Q.2) (T_ne hT P) (hT P).2.1
  have nQ' : (Q' : ℝ × ℝ) ≠ P := fun e => by
    have := T_ne hT Q'; rw [hQ'] at this; exact this e.symm
  have tQ' : Touches D.D P Q' := touches_comm.1 (by have := (hT Q').2.1; rwa [hQ'] at this)
  have qh' := step_one ha hb ((onS _).1 Q'.2) nQ' tQ'
  constructor
  · -- Step 2
    rw [top 3 (by norm_num)]
    have QQ' : Q' ≠ Q := by
      intro e; rw [e] at hQ'; exact TT_ne hT P hQ'
    have c1 : T^[3] P = P ↔ T Q = Q' := by
      change T (T Q) = P ↔ _
      rw [← hQ', inj.eq_iff]
    have c2 : T Q = Q' ↔ Touches D.D Q Q' := by
      constructor
      · intro e; rw [← e]; exact (hT Q).2.1
      · intro t
        refine (T_or inside hT QQ' t).resolve_right fun e => ?_
        rw [hQ'] at e
        exact (hT P).1 e.symm
    have nn : toP Q' ≠ toP Q := fun e => QQ' (Subtype.ext (toP_inj e))
    -- the line `QQ'` is `y = h`
    rw [c1, c2, touches_std _ _ (fun e => QQ' (Subtype.ext e)),
      thru_eq (u := 0) (v := 1) (w := Q.1.2) nn (by norm_num)
        (by change 0 * Q.1.1 + 1 * Q.1.2 = _; ring)
        (by change 0 * Q'.1.1 + 1 * Q'.1.2 = _; rw [qh'.2, qh.2]; ring),
      FocalProduct.step_one_ellipse (by positivity) (by positivity) (by norm_num),
      ← step_two_equation hb hab hR qh.2]
    constructor <;> intro h <;> linear_combination -h
  · -- Step 3: the reflection `ϱ`
    rw [top 4 (by norm_num)]
    let r : S.curve → S.curve := fun X => ⟨ϱ X, (onS _).2 (by
      have := (onS _).1 X.2; simp only [ϱ]; linear_combination this)⟩
    have rr (X) : r (r X) = X := Subtype.ext (Prod.ext (neg_neg _) rfl)
    have rP : r P = P := Subtype.ext (Prod.ext neg_zero rfl)
    -- `T⁻¹ = ϱ T ϱ`
    have conj (X) : T (r (T X)) = r X := by
      have ne : r X ≠ r (T X) := fun e => (hT X).1 (by rw [← rr (T X), ← e, rr])
      refine T_eq inside hT ne ?_ ?_
      · have t := (hT X).2.1
        rw [touches_std _ _ (T_ne hT X)] at t
        rw [touches_std _ _ (fun e => ne (Subtype.ext e))]
        obtain ⟨u, v, w, n, e⟩ := exists_unit (P := toP X) (Q := toP (T X))
          (fun e => T_ne hT X (toP_inj e))
        have a1 : u * X.1.1 + v * X.1.2 = w := by
          have := left_mem (toP X) (toP (T X)); rw [e] at this; exact this
        have a2 : u * (T X).1.1 + v * (T X).1.2 = w := by
          have := right_mem (toP X) (toP (T X)); rw [e] at this; exact this
        rw [e, FocalProduct.step_one_ellipse (by positivity) (by positivity) (by linarith)] at t
        rw [thru_eq (u := -u) (v := v) (w := w) (fun e => ne (Subtype.ext (toP_inj e)))
          (by rw [neg_sq]; linarith)
          (by change -u * -(T X).1.1 + v * (T X).1.2 = w; linear_combination a2)
          (by change -u * -X.1.1 + v * X.1.2 = w; linear_combination a1),
          FocalProduct.step_one_ellipse (by positivity) (by positivity) (by rw [neg_sq]; linarith), neg_sq]
        exact t
      · intro Y hY
        have hY' : ϱ Y ∈ D.D := by
          rw [mem_D_std] at hY ⊢; simp only [ϱ, neg_sq]; exact hY
        have := (hT X).2.2 _ hY'
        simp only [cross, ϱ, r, Prod.fst_sub, Prod.snd_sub] at this ⊢
        linarith
    set Z := T Q with hZ
    have back : T (T (r Z)) = P := by rw [hZ, conj, hQ, conj, rP]
    have c1 : T^[4] P = P ↔ r Z = Z := by
      change T (T Z) = P ↔ _
      rw [← back, inj.eq_iff, inj.eq_iff, eq_comm]
    have nZ : Z ≠ P := TT_ne hT P
    let N : S.curve := ⟨(0, -R), (onS _).2 (by ring)⟩
    have c2 : r Z = Z ↔ Z = N := by
      constructor
      · intro e
        have z0 : -Z.1.1 = Z.1.1 := congrArg (fun X : S.curve => X.1.1) e
        have z0 : Z.1.1 = 0 := by linarith
        have := (onS _).1 Z.2
        rw [z0] at this
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 (by linear_combination this : Z.1.2 ^ 2 = R ^ 2) with h | h
        · exact absurd (Subtype.ext (Prod.ext z0 h)) nZ
        · exact Subtype.ext (Prod.ext z0 h)
      · intro e; rw [e]; exact Subtype.ext (Prod.ext neg_zero rfl)
    -- the two tangents through `Q` are `QP` and `QZ`
    have nP : toP P ≠ toP Q := fun e => T_ne hT P (toP_inj e).symm
    have nZQ : toP Z ≠ toP Q := fun e => T_ne hT Q (toP_inj e)
    have el (X : S.curve) : toP X ∈ ellipse R R := by
      change X.1.1 ^ 2 / R ^ 2 + X.1.2 ^ 2 / R ^ 2 = 1
      rw [← add_div, (onS _).1 X.2, div_self (by positivity)]
    have t1 : IsTangent (a ^ 2) (b ^ 2) (thru (toP Q) (toP P)) :=
      (touches_std (by positivity) (by positivity) (T_ne hT P).symm).1 (touches_comm.1 (hT P).2.1)
    have t2 : IsTangent (a ^ 2) (b ^ 2) (thru (toP Q) (toP Z)) :=
      (touches_std (by positivity) (by positivity) (T_ne hT Q)).1 (hT Q).2.1
    have neL : thru (toP Q) (toP P) ≠ thru (toP Q) (toP Z) := by
      intro e
      refine nZ (Subtype.ext (toP_inj (second_unique R0 R0 (el Q) (el P) (el Z) nP nZQ ?_)))
      rw [e]; exact right_mem _ _
    have out : 1 < (toP Q) 0 ^ 2 / a ^ 2 + (toP Q) 1 ^ 2 / b ^ 2 := by
      by_contra! H
      have := inside ((mem_D_std (by positivity) (by positivity) Q.1).2 H)
      have h1 : S.q Q.1 < 0 := this
      have h2 : S.q Q.1 = 0 := Q.2
      linarith
    have pa := Box.part_a ha hb neL (Box.the_two ha hb out neL t1 t2 (left_mem _ _) (left_mem _ _))
    have nq : ‖toP Q‖ ^ 2 = R ^ 2 := by rw [norm_sq2]; exact (onS _).1 Q.2
    rw [nq] at pa
    -- the points `(0, R)` and `(0, -R)` are the ends of a diameter
    have right : ((toP P) 0 - (toP Q) 0) * ((toP N) 0 - (toP Q) 0)
        + ((toP P) 1 - (toP Q) 1) * ((toP N) 1 - (toP Q) 1) = 0 := by
      change (0 - Q.1.1) * (0 - Q.1.1) + (R - Q.1.2) * (-R - Q.1.2) = 0
      linear_combination (onS _).1 Q.2
    have nN : toP N ≠ toP Q := by
      intro e
      exact qh.1 (congrArg (fun X : Plane => X 0) e).symm
    rw [c1, c2, ← pa]
    constructor
    · intro e; rw [e, perp_thru nP nN]; exact right
    · intro pe
      rw [perp_thru nP nZQ] at pe
      -- the perpendicular to `QP` in `Q` contains `(0, -R)`
      obtain ⟨u, v, w, w', n, e1, e2⟩ := (perp_thru nP nN).2 right
      have hu : thru (toP Q) (toP Z) = thru (toP Q) (toP N) := by
        obtain ⟨u₁, v₁, w₁, w₁', n₁, f1, f2⟩ := (perp_thru nP nZQ).2 pe
        obtain ⟨s, s0, g1, g2, -⟩ := Line_eq (by linarith) (by linarith) (e1.symm.trans f1)
        have m : u₁ * (toP N) 1 - v₁ * (toP N) 0 = w₁' := by
          have b1 : -v * (toP Q) 0 + u * (toP Q) 1 = w' := by
            have := left_mem (toP Q) (toP N); rw [e2] at this; exact this
          have b2 : -v * (toP N) 0 + u * (toP N) 1 = w' := by
            have := right_mem (toP Q) (toP N); rw [e2] at this; exact this
          have b3 : -v₁ * (toP Q) 0 + u₁ * (toP Q) 1 = w₁' := by
            have := left_mem (toP Q) (toP Z); rw [f2] at this; exact this
          rw [g1, g2] at b3 ⊢
          linear_combination b3 + s * (b2 - b1)
        rw [f2]
        refine (thru_eq nN (by linarith) ?_ ?_).symm
        · rw [← f2]; exact left_mem _ _
        · change -v₁ * _ + u₁ * _ = _; linear_combination m
      refine Subtype.ext (toP_inj (second_unique R0 R0 (el Q) (el N) (el Z) nN nZQ ?_))
      rw [← hu]; exact right_mem _ _

/-- The radii for `a = 4` and `b = 3`. -/
theorem centred_circle_example {R : ℝ} (hR : 4 < R) :
    (R = 4 + 3 ↔ R = 7) ∧ (R ^ 2 = 4 ^ 2 + 3 ^ 2 ↔ R = 5) := by
  constructor
  · norm_num
  · constructor
    · intro h; nlinarith
    · rintro rfl; norm_num

end Arche.Lessons.Next.N10Table.CentredCircle
