import Arche.Lessons.Next.N10Table.CentredCircle

/-!
# Home after six steps

Certificate for `x.geo.table.six-steps.solution`: an ellipse in a circle with the same centre, and the
map `T` of `Conics/Poncelet.lean` with `T⁶ = 1` and `T³ ≠ 1`.
-/

namespace Arche.Lessons.Next.N10Table.SixSteps
open Arche.Lessons.Conics.Focal (Plane)
open Arche.Lessons.Conics.TangentMap Arche.Lessons.Conics.Poncelet
open SharedB SharedBMap

/-- The maps `(x, y) ↦ (αx, βy)`. For `α = -1`, `β = 1` this is the reflection `ϱ` in the axis `x = 0`, for
`α = β = -1` it is the turn `X ↦ -X`. -/
def flip (α β : ℝ) (X : ℝ × ℝ) : ℝ × ℝ := (α * X.1, β * X.2)

section
variable {A B α β : ℝ} (hA : 0 < A) (hB : 0 < B) (hα : α ^ 2 = 1) (hβ : β ^ 2 = 1)
include hα hβ

lemma flip_flip (X : ℝ × ℝ) : flip α β (flip α β X) = X :=
  Prod.ext (by change α * (α * X.1) = X.1; linear_combination X.1 * hα)
    (by change β * (β * X.2) = X.2; linear_combination X.2 * hβ)

/-- These maps carry tangents of `D` to tangents of `D`. -/
lemma touches_flip {P Q : ℝ × ℝ} (ne : Q ≠ P) (t : Touches (std A B hA hB).D P Q) :
    Touches (std A B hA hB).D (flip α β P) (flip α β Q) := by
  have ne' : flip α β Q ≠ flip α β P := fun e => ne (by
    rw [← flip_flip hα hβ Q, e, flip_flip hα hβ])
  rw [touches_std _ _ ne] at t
  rw [touches_std _ _ ne']
  obtain ⟨u, v, w, n, e⟩ := exists_unit (P := toP P) (Q := toP Q) (fun e => ne (toP_inj e))
  have a1 : u * P.1 + v * P.2 = w := by
    have := left_mem (toP P) (toP Q); rw [e] at this; exact this
  have a2 : u * Q.1 + v * Q.2 = w := by
    have := right_mem (toP P) (toP Q); rw [e] at this; exact this
  have n' : 0 < (α * u) ^ 2 + (β * v) ^ 2 := by rw [mul_pow, mul_pow, hα, hβ]; linarith
  rw [e, FocalProduct.step_one_ellipse hA hB (by linarith)] at t
  rw [thru_eq (u := α * u) (v := β * v) (w := w) (fun e => ne' (toP_inj e)) n'
    (by change α * u * (α * P.1) + β * v * (β * P.2) = w
        linear_combination a1 + u * P.1 * hα + v * P.2 * hβ)
    (by change α * u * (α * Q.1) + β * v * (β * Q.2) = w
        linear_combination a2 + u * Q.1 * hα + v * Q.2 * hβ),
    FocalProduct.step_one_ellipse hA hB n', mul_pow, mul_pow, hα, hβ, one_mul, one_mul]
  exact t

lemma mem_flip {X : ℝ × ℝ} (hX : X ∈ (std A B hA hB).D) : flip α β X ∈ (std A B hA hB).D := by
  rw [mem_D_std] at hX ⊢
  change (α * X.1) ^ 2 / A + (β * X.2) ^ 2 / B ≤ 1
  rwa [mul_pow, mul_pow, hα, hβ, one_mul, one_mul]

/-- The turn keeps left and right. -/
lemma left_turn (d : α * β = 1) {P Q : ℝ × ℝ} (l : OnLeft (std A B hA hB).D P Q) :
    OnLeft (std A B hA hB).D (flip α β P) (flip α β Q) := by
  intro X hX
  have := l _ (mem_flip hA hB hα hβ hX)
  simp only [cross, flip, Prod.fst_sub, Prod.snd_sub] at this ⊢
  have e : (α * Q.1 - α * P.1) * (X.2 - β * P.2) - (β * Q.2 - β * P.2) * (X.1 - α * P.1)
      = (Q.1 - P.1) * (β * X.2 - P.2) - (Q.2 - P.2) * (α * X.1 - P.1) := by
    have ab : α = β := by linear_combination β * d - α * hβ
    subst ab
    linear_combination (-(Q.1 - P.1) * P.2 + (Q.2 - P.2) * P.1) * hα
  rw [e]; exact this

/-- The reflection exchanges left and right. -/
lemma left_reflect (d : α * β = -1) {P Q : ℝ × ℝ} (l : OnLeft (std A B hA hB).D P Q) :
    OnLeft (std A B hA hB).D (flip α β Q) (flip α β P) := by
  intro X hX
  have := l _ (mem_flip hA hB hα hβ hX)
  simp only [cross, flip, Prod.fst_sub, Prod.snd_sub] at this ⊢
  have e : (α * P.1 - α * Q.1) * (X.2 - β * Q.2) - (β * P.2 - β * Q.2) * (X.1 - α * Q.1)
      = (Q.1 - P.1) * (β * X.2 - P.2) - (Q.2 - P.2) * (α * X.1 - P.1) := by
    have ab : α = -β := by linear_combination β * d - α * hβ
    subst ab
    linear_combination ((P.1 - Q.1) * Q.2 - (P.2 - Q.2) * Q.1) * hβ
  rw [e]; exact this

end

/-- Step 3. The equation `x² = a²` for the second point `(x, h)` of a tangent through the top. -/
theorem step_three {a b R x h : ℝ} (hb : 0 < b) (hab : b < a)
    (on : x ^ 2 + h ^ 2 = R ^ 2) (hh : h = R * (a ^ 2 + b ^ 2 - R ^ 2) / (a ^ 2 - b ^ 2 + R ^ 2)) :
    x ^ 2 = a ^ 2 ↔ 4 * R ^ 2 * (R ^ 2 - b ^ 2) = (R ^ 2 + a ^ 2 - b ^ 2) ^ 2 := by
  have a0 : 0 < a ^ 2 := by nlinarith
  have d : 0 < a ^ 2 - b ^ 2 + R ^ 2 := by nlinarith [sq_nonneg R]
  obtain ⟨M, hM⟩ : ∃ M, M = (R ^ 2 - b ^ 2) / a ^ 2 := ⟨_, rfl⟩
  have M1 : a ^ 2 * M = R ^ 2 - b ^ 2 := by rw [hM, mul_div_cancel₀ _ a0.ne']
  have p : 0 < 1 + M := by
    by_contra! H
    nlinarith
  -- `x² = 4m²R²/(1 + m²)²` with `M = m²`
  have h1 : h * (1 + M) = R * (1 - M) := by
    rw [eq_div_iff d.ne'] at hh
    apply mul_left_cancel₀ a0.ne'
    linear_combination hh + (h + R) * M1
  have x1 : x ^ 2 = 4 * M * R ^ 2 / (1 + M) ^ 2 := by
    rw [eq_div_iff (by positivity)]
    linear_combination (1 + M) ^ 2 * on - (h * (1 + M) + R * (1 - M)) * h1
  have e1 : a ^ 2 * (1 + M) = a ^ 2 + R ^ 2 - b ^ 2 := by linear_combination M1
  have e2 : a ^ 2 * (a ^ 2 * (1 + M) ^ 2) = (a ^ 2 + R ^ 2 - b ^ 2) ^ 2 := by rw [← e1]; ring
  rw [x1, div_eq_iff (by positivity)]
  constructor
  · intro h; linear_combination a ^ 2 * h + e2 - 4 * R ^ 2 * M1
  · intro h; apply mul_left_cancel₀ a0.ne'
    linear_combination h - e2 + 4 * R ^ 2 * M1

/-- Part (a). -/
theorem part_a {a b R : ℝ} (hb : 0 < b) (hab : b < a) (hR : a < R) :
    let S := std (R ^ 2) (R ^ 2) (by nlinarith) (by nlinarith)
    let D := std (a ^ 2) (b ^ 2) (by nlinarith) (by positivity)
    ∀ T, IsTangentMap S D T →
      (((∀ P, T^[6] P = P) ∧ ¬ ∀ P, T^[3] P = P) ↔
        4 * R ^ 2 * (R ^ 2 - b ^ 2) = (R ^ 2 + a ^ 2 - b ^ 2) ^ 2) := by
  intro S D T hT
  have ha : 0 < a := hb.trans hab
  have R0 : 0 < R := ha.trans hR
  have a2 : 0 < a ^ 2 := by positivity
  have b2 : 0 < b ^ 2 := by positivity
  have onS (X : ℝ × ℝ) : X ∈ S.curve ↔ X.1 ^ 2 + X.2 ^ 2 = R ^ 2 := by
    rw [mem_curve_std, ← add_div, div_eq_one_iff_eq (by positivity)]
  have inside : D.D ⊆ S.inside := (CentredCircle.centred_circle hb hab hR).1
  obtain ⟨inj, -⟩ := T_bij inside hT
  -- begin at the top of the circle
  let P : S.curve := ⟨(0, R), (onS _).2 (by ring)⟩
  have top (n : ℕ) (hn : 1 ≤ n) : (∀ X, T^[n] X = X) ↔ T^[n] P = P :=
    ⟨fun h => h P, fun h => (poncelet inside).2 T hT n hn P h⟩
  -- the reflection and the turn
  let r : S.curve → S.curve := fun X => ⟨flip (-1) 1 X, (onS _).2 (by
    have := (onS _).1 X.2; simp only [flip]; linear_combination this)⟩
  let m : S.curve → S.curve := fun X => ⟨flip (-1) (-1) X, (onS _).2 (by
    have := (onS _).1 X.2; simp only [flip]; linear_combination this)⟩
  have s1 : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have s2 : (1 : ℝ) ^ 2 = 1 := by norm_num
  have rr (X) : r (r X) = X := Subtype.ext (flip_flip s1 s2 _)
  have mm (X) : m (m X) = X := Subtype.ext (flip_flip s1 s1 _)
  have rP : r P = P := Subtype.ext (Prod.ext (mul_zero _) (one_mul _))
  -- `T⁻¹ = ϱTϱ`
  have conj (X) : T (r (T X)) = r X :=
    T_eq inside hT (fun e => (hT X).1 (by rw [← rr (T X), ← e, rr]))
      (touches_comm.1 (touches_flip a2 b2 s1 s2 (T_ne hT X) (hT X).2.1))
      (left_reflect a2 b2 s1 s2 (by norm_num) (hT X).2.2)
  -- `T(-X) = -T(X)`
  have turn (X) : T (m X) = m (T X) :=
    T_eq inside hT (fun e => (hT X).1 (by rw [← mm (T X), e, mm]))
      (touches_flip a2 b2 s1 s1 (T_ne hT X) (hT X).2.1)
      (left_turn a2 b2 s1 s1 (by norm_num) (hT X).2.2)
  have mP : m P ≠ P := fun e => by
    have : -1 * R = R := congrArg (fun X : S.curve => X.1.2) e
    linarith
  -- Step 1
  have one : ((∀ X, T^[6] X = X) ∧ ¬ ∀ X, T^[3] X = X) ↔ T^[3] P = m P := by
    rw [top 6 (by norm_num), top 3 (by norm_num)]
    -- `T⁻³(P) = ϱ(T³(P))`
    have back : T^[3] (r (T^[3] P)) = P := by
      change T (T (T (r (T (T (T P)))))) = P
      rw [conj, conj, conj, rP]
    have c1 : T^[6] P = P ↔ r (T^[3] P) = T^[3] P := by
      rw [show T^[6] P = T^[3] (T^[3] P) from rfl]
      nth_rewrite 2 [← back]
      rw [(inj.iterate 3).eq_iff, eq_comm]
    have c2 : r (T^[3] P) = T^[3] P ↔ T^[3] P = P ∨ T^[3] P = m P := by
      constructor
      · intro e
        have z0 : -1 * (T^[3] P).1.1 = (T^[3] P).1.1 := congrArg (fun X : S.curve => X.1.1) e
        have z0 : (T^[3] P).1.1 = 0 := by linarith
        have := (onS _).1 (T^[3] P).2
        rw [z0] at this
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 (by linear_combination this :
          (T^[3] P).1.2 ^ 2 = R ^ 2) with h | h
        · exact Or.inl (Subtype.ext (Prod.ext z0 h))
        · refine Or.inr (Subtype.ext (Prod.ext ?_ ?_))
          · rw [z0]; change 0 = -1 * (0 : ℝ); ring
          · rw [h]; change -R = -1 * R; ring
      · rintro (e | e) <;> rw [e]
        · exact rP
        · exact Subtype.ext (Prod.ext (by change -1 * (-1 * (0 : ℝ)) = -1 * 0; ring)
            (by change 1 * (-1 * R) = -1 * R; ring))
    rw [c1, c2]
    constructor
    · rintro ⟨h | h, n⟩
      · exact absurd h n
      · exact h
    · intro h; exact ⟨Or.inr h, by rw [h]; exact mP⟩
  set Q := T P with hQ
  have qh := CentredCircle.step_one ha hb ((onS _).1 Q.2) (T_ne hT P) (hT P).2.1
  have qS := (onS _).1 Q.2
  -- Step 2
  have two : T^[3] P = m P ↔ Q.1.1 ^ 2 = a ^ 2 := by
    -- the point `(x, -h) = -ϱ(Q)`
    set M := m (r Q) with hM
    have M1 : M.1.1 = Q.1.1 := by change -1 * (-1 * Q.1.1) = _; ring
    have M2 : M.1.2 = -Q.1.2 := by change -1 * (1 * Q.1.2) = _; ring
    have c1 : T^[3] P = m P ↔ T Q = M := by
      have : T M = m P := by rw [hM, turn, hQ, conj, rP]
      change T (T Q) = m P ↔ _
      rw [← this, inj.eq_iff]
    -- the vertical line through `Q`
    have vert (ne : M ≠ Q) : Touches D.D Q M ↔ Q.1.1 ^ 2 = a ^ 2 := by
      rw [touches_std _ _ (fun e => ne (Subtype.ext e)),
        thru_eq (u := 1) (v := 0) (w := Q.1.1) (fun e => ne (Subtype.ext (toP_inj e))) (by norm_num)
          (by change 1 * Q.1.1 + 0 * Q.1.2 = _; ring)
          (by change 1 * M.1.1 + 0 * M.1.2 = _; rw [M1]; ring),
        FocalProduct.step_one_ellipse a2 b2 (by norm_num)]
      constructor <;> intro h <;> linear_combination -h
    rw [c1]
    constructor
    · intro e
      have ne : M ≠ Q := by rw [← e]; exact (hT Q).1
      refine (vert ne).1 ?_
      rw [← e]; exact (hT Q).2.1
    · intro x2
      have h0 : Q.1.2 ≠ 0 := by
        intro h0; rw [h0, x2] at qS; nlinarith
      have ne : M ≠ Q := fun e => h0 (by
        have : M.1.2 = Q.1.2 := by rw [e]
        rw [M2] at this; linarith)
      -- the vertical line does not contain `P`, so it is the other tangent
      refine (T_or inside hT ne ((vert ne).2 x2)).resolve_right fun e => qh.1 ?_
      rw [← M1, inj e]
  rw [one, two]
  exact step_three hb hab qS qh.2

/-- Step 4. The equation for `a = 4` and `b = 3`. -/
theorem step_four {R : ℝ} (hR : 0 < R) :
    4 * R ^ 2 * (R ^ 2 - 3 ^ 2) = (R ^ 2 + 4 ^ 2 - 3 ^ 2) ^ 2 ↔ R = √((25 + 2 * √193) / 3) := by
  have s : √193 ^ 2 = 193 := Real.sq_sqrt (by norm_num)
  have s0 : 13 < √193 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have p : 0 < (25 + 2 * √193) / 3 := by positivity
  have poly : 4 * R ^ 2 * (R ^ 2 - 3 ^ 2) = (R ^ 2 + 4 ^ 2 - 3 ^ 2) ^ 2 ↔
      3 * (R ^ 2) ^ 2 - 50 * R ^ 2 - 49 = 0 := by
    constructor <;> intro h <;> linear_combination h
  rw [poly, eq_comm (a := R), Real.sqrt_eq_iff_eq_sq p.le hR.le]
  constructor
  · intro h
    have f : (R ^ 2 - (25 + 2 * √193) / 3) * (R ^ 2 - (25 - 2 * √193) / 3) = 0 := by
      linear_combination h / 3 - 4 / 9 * s
    have n : R ^ 2 - (25 - 2 * √193) / 3 ≠ 0 := by nlinarith [sq_nonneg R]
    linarith [(mul_eq_zero.1 f).resolve_right n]
  · intro h; rw [← h]; linear_combination 4 / 3 * s

/-- x.geo.table.six-steps.solution. `T` is the map of Poncelet's theorem for the circle `S` with the radius
`R` and the ellipse `D`; it exists and is unique. Parts (a) and (b). -/
theorem six_steps :
    (∀ (a b R : ℝ) (hb : 0 < b) (hab : b < a) (hR : a < R),
      let S := std (R ^ 2) (R ^ 2) (by nlinarith) (by nlinarith)
      let D := std (a ^ 2) (b ^ 2) (by nlinarith) (by positivity)
      (∃! T, IsTangentMap S D T) ∧ ∀ T, IsTangentMap S D T →
        (((∀ P, T^[6] P = P) ∧ ¬ ∀ P, T^[3] P = P) ↔
          4 * R ^ 2 * (R ^ 2 - b ^ 2) = (R ^ 2 + a ^ 2 - b ^ 2) ^ 2)) ∧
    (∀ (R : ℝ) (hR : 4 < R),
      let S := std (R ^ 2) (R ^ 2) (by nlinarith) (by nlinarith)
      let D := std (4 ^ 2) (3 ^ 2) (by norm_num) (by norm_num)
      ∀ T, IsTangentMap S D T →
        (((∀ P, T^[6] P = P) ∧ ¬ ∀ P, T^[3] P = P) ↔ R = √((25 + 2 * √193) / 3))) ∧
    4 < √((25 + 2 * √193) / 3) ∧ |√((25 + 2 * √193) / 3) - 4.1946| < 0.00005 := by
  have l : 13.8924 < √193 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have u : √193 < 13.8925 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  refine ⟨fun a b R hb hab hR => ⟨(CentredCircle.centred_circle hb hab hR).2.1, part_a hb hab hR⟩,
    ?_, Real.lt_sqrt_of_sq_lt (by linarith), ?_⟩
  · intro R hR S D T hT
    exact (part_a (by norm_num) (by norm_num) hR T hT).trans (step_four (by linarith))
  rw [abs_sub_lt_iff]
  constructor
  · have : √((25 + 2 * √193) / 3) < 4.19465 := (Real.sqrt_lt' (by norm_num)).2 (by linarith)
    linarith
  · have : 4.19455 < √((25 + 2 * √193) / 3) := Real.lt_sqrt_of_sq_lt (by linarith)
    linarith

end Arche.Lessons.Next.N10Table.SixSteps
