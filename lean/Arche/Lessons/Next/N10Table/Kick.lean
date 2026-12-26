import Arche.Lessons.Next.N10Table.Box

/-!
# Kick a ball on an elliptic table

Certificate for `x.geo.table.kick.solution`. The table has the half axes `4` and `3`.
-/

namespace Arche.Lessons.Next.N10Table.Kick
open Arche.Lessons.Conics.Focal (Plane ellipse)
open SharedB
open FocalProduct (k)

/-- The start `(0, 3)`. -/
def A : Plane := !₂[0, 3]

lemma A_mem : A ∈ ellipse 4 3 := by
  change (0 : ℝ) ^ 2 / 4 ^ 2 + 3 ^ 2 / 3 ^ 2 = 1; norm_num

/-- Step 1. The first line is `3x + ty = 3t`, and its number is `9(t² - 7)/(9 + t²)`. -/
theorem first_line {t : ℝ} {Q : Plane} (ne : Q ≠ A) (ht : (!₂[t, 0] : Plane) ∈ thru A Q) :
    ∃ u v w : ℝ, u ^ 2 + v ^ 2 = 1 ∧ thru A Q = Line u v w ∧ k √7 u w = 9 * (t ^ 2 - 7) / (9 + t ^ 2) := by
  set r := √(9 + t ^ 2) with hr
  have r0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have r2 : r ^ 2 = 9 + t ^ 2 := Real.sq_sqrt (by positivity)
  have n : (3 / r) ^ 2 + (t / r) ^ 2 = 1 := by field_simp; linear_combination -r2
  refine ⟨3 / r, t / r, 3 * t / r, n, ?_, ?_⟩
  · obtain ⟨s, e0, e1⟩ := mem_thru.1 ht
    have e0 : t = 0 + s * (Q 0 - 0) := e0
    have e1 : 0 = 3 + s * (Q 1 - 3) := e1
    have s0 : s ≠ 0 := by rintro rfl; norm_num at e1
    refine thru_eq ne (by rw [n]; exact one_pos) ?_ ?_
    · change 3 / r * 0 + t / r * 3 = 3 * t / r; ring
    · change 3 / r * Q 0 + t / r * Q 1 = 3 * t / r
      have : 3 * Q 0 + t * Q 1 = 3 * t := by
        apply mul_left_cancel₀ s0
        linear_combination (-3) * e0 - t * e1
      field_simp; exact this
  · rw [FocalProduct.k_eq, Real.sq_sqrt (by norm_num), div_pow, div_pow, r2]; ring

/-- The points of the segment between the foci lie inside the table. -/
lemma focal_segment {X : Plane} (hX : X ∈ segment ℝ (!₂[-√7, 0] : Plane) !₂[√7, 0]) :
    X 0 ^ 2 / 4 ^ 2 + X 1 ^ 2 / 3 ^ 2 < 1 := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hX
  change (s * -√7 + t * √7) ^ 2 / 4 ^ 2 + (s * 0 + t * 0) ^ 2 / 3 ^ 2 < 1
  have h7 : √7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have : (s * -√7 + t * √7) ^ 2 = 7 * (t - s) ^ 2 := by linear_combination (t - s) ^ 2 * h7
  rw [this]
  have : (t - s) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hs ht]
  linarith

/-- The three cases for the way between two bounces, by the sign of `k`. -/
theorem cases {P Q : Plane} (hP : P ∈ ellipse 4 3) (hQ : Q ∈ ellipse 4 3) {u v w : ℝ}
    (n : u ^ 2 + v ^ 2 = 1) (e : thru P Q = Line u v w) :
    let F₁ : Plane := !₂[√7, 0]
    let F₂ : Plane := !₂[-√7, 0]
    (Disjoint (segment ℝ P Q) (segment ℝ F₂ F₁) ↔ 0 < k √7 u w) ∧
    ((F₁ ∉ segment ℝ P Q ∧ F₂ ∉ segment ℝ P Q ∧ ∃ X ∈ openSegment ℝ P Q, X ∈ segment ℝ F₂ F₁) ↔
      k √7 u w < 0) ∧
    ((F₁ ∈ openSegment ℝ P Q ∨ F₂ ∈ openSegment ℝ P Q) ↔ k √7 u w = 0) := by
  intro F₁ F₂
  obtain ⟨-, neg, -, zero, -⟩ := FocalProduct.step_four (w := w) (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 7)) n
  rw [← e] at neg zero
  -- the points of the line on the segment between the foci are between the two bounces
  have inn {X : Plane} (h1 : X ∈ thru P Q) (h2 : X ∈ segment ℝ F₂ F₁) : X ∈ openSegment ℝ P Q :=
    between hP hQ h1 (focal_segment h2)
  have f1 : F₁ ∈ segment ℝ F₂ F₁ := right_mem_segment ℝ _ _
  have f2 : F₂ ∈ segment ℝ F₂ F₁ := left_mem_segment ℝ _ _
  have os {X : Plane} (h : X ∈ openSegment ℝ P Q) := openSegment_subset_segment ℝ P Q h
  have third : (F₁ ∈ openSegment ℝ P Q ∨ F₂ ∈ openSegment ℝ P Q) ↔ k √7 u w = 0 := by
    rw [zero]
    constructor
    · rintro (h | h)
      · exact Or.inl (segment_sub_thru (os h))
      · exact Or.inr (segment_sub_thru (os h))
    · rintro (h | h)
      · exact Or.inl (inn h f1)
      · exact Or.inr (inn h f2)
  have second : (F₁ ∉ segment ℝ P Q ∧ F₂ ∉ segment ℝ P Q ∧
      ∃ X ∈ openSegment ℝ P Q, X ∈ segment ℝ F₂ F₁) ↔ k √7 u w < 0 := by
    rw [neg]
    constructor
    · rintro ⟨h1, h2, X, hX, hX'⟩
      exact ⟨fun h => h1 (os (inn h f1)), fun h => h2 (os (inn h f2)), X, hX', segment_sub_thru (os hX)⟩
    · rintro ⟨h1, h2, X, hX, hX'⟩
      exact ⟨fun h => h1 (segment_sub_thru h), fun h => h2 (segment_sub_thru h), X, inn hX' hX, hX⟩
  refine ⟨?_, second, third⟩
  constructor
  · intro d
    rw [Set.disjoint_left] at d
    rcases lt_trichotomy (k √7 u w) 0 with h | h | h
    · obtain ⟨-, -, X, hX, hX'⟩ := second.2 h
      exact absurd hX' (d (os hX))
    · rcases third.2 h with h | h
      · exact absurd f1 (d (os h))
      · exact absurd f2 (d (os h))
    · exact h
  · intro h
    rw [Set.disjoint_left]
    intro X hX hX'
    by_cases m : F₁ ∈ thru P Q ∨ F₂ ∈ thru P Q
    · exact h.ne' (zero.2 m)
    · push Not at m
      exact lt_asymm h (neg.2 ⟨m.1, m.2, X, hX', segment_sub_thru hX⟩)

/-- All lines of a path have the number of the first one, and its sign gives the three cases. -/
theorem by_number {P : ℕ → Plane} (hP : IsPath 4 3 P) {u v w : ℝ} (n : u ^ 2 + v ^ 2 = 1)
    (e : thru (P 0) (P 1) = Line u v w) :
    let F₁ : Plane := !₂[√7, 0]
    let F₂ : Plane := !₂[-√7, 0]
    ((∀ i, Disjoint (segment ℝ (P i) (P (i + 1))) (segment ℝ F₂ F₁)) ↔ 0 < k √7 u w) ∧
    ((∀ i, F₁ ∉ segment ℝ (P i) (P (i + 1)) ∧ F₂ ∉ segment ℝ (P i) (P (i + 1)) ∧
      ∃ X ∈ openSegment ℝ (P i) (P (i + 1)), X ∈ segment ℝ F₂ F₁) ↔ k √7 u w < 0) ∧
    ((∀ i, F₁ ∈ openSegment ℝ (P i) (P (i + 1)) ∨ F₂ ∈ openSegment ℝ (P i) (P (i + 1))) ↔
      k √7 u w = 0) := by
  intro F₁ F₂
  have h7 : √7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  choose u' v' w' n' e' using fun i => exists_unit (hP.ne i)
  have all (i) := by
    have c := cases (hP.on i) (hP.on (i + 1)) (n' i) (e' i)
    rwa [Caustic.step_three (by norm_num) (by norm_num) (Real.sqrt_nonneg 7) (by rw [h7]; norm_num)
      hP n e i (n' i) (e' i)] at c
  exact ⟨⟨fun h => (all 0).1.1 (h 0), fun h i => (all i).1.2 h⟩,
    ⟨fun h => (all 0).2.1.1 (h 0), fun h i => (all i).2.1.2 h⟩,
    ⟨fun h => (all 0).2.2.1 (h 0), fun h i => (all i).2.2.2 h⟩⟩

/-- Step 1. Part (a). -/
theorem step_one {t : ℝ} {P : ℕ → Plane} (hP : IsPath 4 3 P) (h0 : P 0 = A)
    (ht : (!₂[t, 0] : Plane) ∈ thru (P 0) (P 1)) :
    let F₁ : Plane := !₂[√7, 0]
    let F₂ : Plane := !₂[-√7, 0]
    ((∀ i, Disjoint (segment ℝ (P i) (P (i + 1))) (segment ℝ F₂ F₁)) ↔ 7 < t ^ 2) ∧
    ((∀ i, F₁ ∉ segment ℝ (P i) (P (i + 1)) ∧ F₂ ∉ segment ℝ (P i) (P (i + 1)) ∧
      ∃ X ∈ openSegment ℝ (P i) (P (i + 1)), X ∈ segment ℝ F₂ F₁) ↔ t ^ 2 < 7) ∧
    ((∀ i, F₁ ∈ openSegment ℝ (P i) (P (i + 1)) ∨ F₂ ∈ openSegment ℝ (P i) (P (i + 1))) ↔
      t ^ 2 = 7) := by
  intro F₁ F₂
  have ne : P 1 ≠ A := by rw [← h0]; exact hP.ne 0
  rw [h0] at ht
  obtain ⟨u, v, w, n, e, hk⟩ := first_line ne ht
  rw [← h0] at e
  obtain ⟨c1, c2, c3⟩ := by_number hP n e
  rw [hk] at c1 c2 c3
  have p : 0 < 9 + t ^ 2 := by positivity
  have s1 : 0 < 9 * (t ^ 2 - 7) / (9 + t ^ 2) ↔ 7 < t ^ 2 := by
    rw [div_pos_iff_of_pos_right p]; constructor <;> intro h <;> linarith
  have s2 : 9 * (t ^ 2 - 7) / (9 + t ^ 2) < 0 ↔ t ^ 2 < 7 := by
    rw [div_lt_iff₀ p, zero_mul]; constructor <;> intro h <;> linarith
  have s3 : 9 * (t ^ 2 - 7) / (9 + t ^ 2) = 0 ↔ t ^ 2 = 7 := by
    rw [div_eq_zero_iff, or_iff_left p.ne']; constructor <;> intro h <;> linarith
  exact ⟨c1.trans s1, c2.trans s2, c3.trans s3⟩

/-- The mirror image in the tangent at `(4ε, 0)`, which is vertical. -/
lemma bounce_side {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (δ : ℝ) :
    Bounce 4 3 !₂[0, 3 * δ] !₂[4 * ε, 0] !₂[0, -(3 * δ)] := by
  have ε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have ε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have on : (!₂[4 * ε, 0] : Plane) ∈ ellipse 4 3 := by
    change (4 * ε) ^ 2 / 4 ^ 2 + (0 : ℝ) ^ 2 / 3 ^ 2 = 1
    linear_combination ε2
  refine bounce_of on (fun e => ?_) (fun e => ?_) ?_
  · have : 4 * ε = 0 := congrArg (fun X : Plane => X 0) e
    exact ε0 (by linarith)
  · have : 0 = 4 * ε := congrArg (fun X : Plane => X 0) e
    exact ε0 (by linarith)
  · rw [mirror_apply on, mem_thru]
    rcases hε with rfl | rfl <;> refine ⟨2, ?_, ?_⟩ <;>
      norm_num [κ, Arche.Lessons.Conics.Reflection.h] <;> ring

/-- The mirror image in the tangent at `(0, 3δ)`, which is horizontal. -/
lemma bounce_top {δ : ℝ} (hδ : δ = 1 ∨ δ = -1) (ε : ℝ) :
    Bounce 4 3 !₂[4 * ε, 0] !₂[0, 3 * δ] !₂[-(4 * ε), 0] := by
  have δ2 : δ ^ 2 = 1 := by rcases hδ with rfl | rfl <;> norm_num
  have δ0 : δ ≠ 0 := by rcases hδ with rfl | rfl <;> norm_num
  have on : (!₂[0, 3 * δ] : Plane) ∈ ellipse 4 3 := by
    change (0 : ℝ) ^ 2 / 4 ^ 2 + (3 * δ) ^ 2 / 3 ^ 2 = 1
    linear_combination δ2
  refine bounce_of on (fun e => ?_) (fun e => ?_) ?_
  · have : 3 * δ = 0 := congrArg (fun X : Plane => X 1) e
    exact δ0 (by linarith)
  · have : 0 = 3 * δ := congrArg (fun X : Plane => X 1) e
    exact δ0 (by linarith)
  · rw [mirror_apply on, mem_thru]
    rcases hδ with rfl | rfl <;> refine ⟨2, ?_, ?_⟩ <;>
      norm_num [κ, Arche.Lessons.Conics.Reflection.h] <;> ring

/-- Step 2. The first line touches the ellipse with the half axes `16/5` and `9/5` exactly if
`k = 81/25`, that is `t² = 16`. -/
theorem step_two {t : ℝ} {Q : Plane} (ne : Q ≠ A) (ht : (!₂[t, 0] : Plane) ∈ thru A Q) :
    IsTangent ((16 / 5) ^ 2) ((9 / 5) ^ 2) (thru A Q) ↔ t = 4 ∨ t = -4 := by
  have h7 : √7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  obtain ⟨u, v, w, n, e, hk⟩ := first_line ne ht
  rw [e, Caustic.confocal_iff (c := √7) (by norm_num) (by norm_num) (by rw [h7]; norm_num) n, hk,
    div_eq_iff (by positivity)]
  constructor
  · intro h
    exact sq_eq_sq_iff_eq_or_eq_neg.1 (by linear_combination (25 / 144) * h)
  · rintro (rfl | rfl) <;> norm_num

/-- The rhombus for `t = 4ε`. -/
theorem rhombus {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {P : ℕ → Plane} (hP : IsPath 4 3 P) (h0 : P 0 = A)
    (ht : (!₂[4 * ε, 0] : Plane) ∈ thru (P 0) (P 1)) :
    P 1 = !₂[4 * ε, 0] ∧ P 2 = !₂[0, -3] ∧ P 3 = !₂[-(4 * ε), 0] ∧ P 4 = A := by
  have ε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have ε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have on1 (x : ℝ) (hx : x ^ 2 = 1) : (!₂[4 * x, 0] : Plane) ∈ ellipse 4 3 := by
    change (4 * x) ^ 2 / 4 ^ 2 + (0 : ℝ) ^ 2 / 3 ^ 2 = 1
    linear_combination hx
  have on2 : (!₂[0, -3] : Plane) ∈ ellipse 4 3 := by
    change (0 : ℝ) ^ 2 / 4 ^ 2 + (-3) ^ 2 / 3 ^ 2 = 1; norm_num
  have sep (x y : ℝ) (hy : y ≠ 0) (z : ℝ) : (!₂[x, 0] : Plane) ≠ !₂[z, y] := fun e =>
    hy (congrArg (fun X : Plane => X 1) e).symm
  have p1 : P 1 = !₂[4 * ε, 0] := by
    refine (second_unique (by norm_num) (by norm_num) (hP.on 0) (hP.on 1) (on1 ε ε2) (hP.ne 0) ?_ ht).symm
    rw [h0]; exact sep _ _ (by norm_num) _
  have p2 : P 2 = !₂[0, -3] := by
    have b := hP.bounce 0
    have b' := bounce_side hε 1
    rw [mul_one] at b'
    have n := hP.ne 1
    change Bounce 4 3 (P 0) (P 1) (P 2) at b
    change P 2 ≠ P 1 at n
    rw [h0, p1] at b; rw [p1] at n
    exact bounce_unique (by norm_num) (by norm_num) (on1 ε ε2) on2 (hP.on 2)
      (sep _ _ (by norm_num) _).symm n b' b
  have p3 : P 3 = !₂[-(4 * ε), 0] := by
    have b := hP.bounce 1
    have b' := bounce_top (Or.inr (rfl : (-1 : ℝ) = -1)) ε
    rw [show (3 : ℝ) * -1 = -3 by norm_num] at b'
    have n := hP.ne 2
    change Bounce 4 3 (P 1) (P 2) (P 3) at b
    change P 3 ≠ P 2 at n
    rw [p1, p2] at b; rw [p2] at n
    refine bounce_unique (by norm_num) (by norm_num) on2 ?_ (hP.on 3) (sep _ _ (by norm_num) _) n b' b
    rw [← mul_neg]; exact on1 (-ε) (by rw [neg_sq, ε2])
  refine ⟨p1, p2, p3, ?_⟩
  have b := hP.bounce 2
  have b' := bounce_side (ε := -ε) (by rcases hε with rfl | rfl <;> simp) (-1)
  rw [show (3 : ℝ) * -1 = -3 by norm_num, neg_neg, mul_neg] at b'
  have n := hP.ne 3
  change Bounce 4 3 (P 2) (P 3) (P 4) at b
  change P 4 ≠ P 3 at n
  rw [p2, p3] at b; rw [p3] at n
  refine bounce_unique (by norm_num) (by norm_num) ?_ A_mem (hP.on 4)
    (sep _ _ (by norm_num) _).symm n b' b
  rw [← mul_neg]; exact on1 (-ε) (by rw [neg_sq, ε2])

/-- The ball lies at `(x₀, 0)` and is kicked in the direction `(cos β, sin β)`. Its bounces are
`Q 0, Q 1, Q 2, …`. -/
structure KickedFrom (x₀ β : ℝ) (Q : ℕ → Plane) : Prop where
  path : IsPath 4 3 Q
  first : ∃ r : ℝ, 0 < r ∧ Q 0 = !₂[x₀ + r * Real.cos β, r * Real.sin β]
  bounce : Bounce 4 3 !₂[x₀, 0] (Q 0) (Q 1)

/-- Step 3. The line through `(x₀, 0)` with the angle `β` has the unit normal `(-sin β, cos β)`. -/
lemma line_from {x₀ β r s : ℝ} (h : s ≠ r) :
    thru !₂[x₀ + r * Real.cos β, r * Real.sin β] !₂[x₀ + s * Real.cos β, s * Real.sin β]
      = Line (-Real.sin β) (Real.cos β) (-(x₀ * Real.sin β)) := by
  have n := Real.sin_sq_add_cos_sq β
  refine thru_eq (fun e => h ?_) (by rw [neg_sq, n]; exact one_pos) ?_ ?_
  · have e0 : x₀ + s * Real.cos β = x₀ + r * Real.cos β := congrArg (fun X : Plane => X 0) e
    have e1 : s * Real.sin β = r * Real.sin β := congrArg (fun X : Plane => X 1) e
    linear_combination Real.cos β * e0 + Real.sin β * e1 - (s - r) * n
  · change -Real.sin β * (x₀ + r * Real.cos β) + Real.cos β * (r * Real.sin β) = _; ring
  · change -Real.sin β * (x₀ + s * Real.cos β) + Real.cos β * (s * Real.sin β) = _; ring

lemma line_start {x₀ β s : ℝ} (h : s ≠ 0) :
    thru !₂[x₀, 0] !₂[x₀ + s * Real.cos β, s * Real.sin β]
      = Line (-Real.sin β) (Real.cos β) (-(x₀ * Real.sin β)) := by
  have := line_from (x₀ := x₀) (β := β) h
  rwa [zero_mul, zero_mul, add_zero] at this

/-- The path exists: the line meets the edge on both sides of the ball. -/
theorem exists_kicked {x₀ : ℝ} (h0 : 0 ≤ x₀) (h4 : x₀ < 4) (β : ℝ) : ∃ Q, KickedFrom x₀ β Q := by
  have n := Real.sin_sq_add_cos_sq β
  set c := Real.cos β with hc
  set s := Real.sin β with hs
  have A0 : 0 < c ^ 2 / 16 + s ^ 2 / 9 := by nlinarith [sq_nonneg c, sq_nonneg s]
  set A' := c ^ 2 / 16 + s ^ 2 / 9 with hA
  set B := x₀ * c / 16 with hB
  have C0 : 0 < 1 - x₀ ^ 2 / 16 := by nlinarith
  set C := 1 - x₀ ^ 2 / 16 with hC
  set d := √(B ^ 2 + A' * C) with hd
  have d2 : d ^ 2 = B ^ 2 + A' * C := Real.sq_sqrt (by positivity)
  have dB : |B| < d := by
    rw [hd, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [mul_pos A0 C0])
  obtain ⟨b1, b2⟩ := abs_lt.1 dB
  have on (r : ℝ) (hr : A' * r ^ 2 + 2 * B * r = C) :
      (!₂[x₀ + r * c, r * s] : Plane) ∈ ellipse 4 3 := by
    change (x₀ + r * c) ^ 2 / 4 ^ 2 + (r * s) ^ 2 / 3 ^ 2 = 1
    rw [hA, hB, hC] at hr; linear_combination hr
  have root (δ : ℝ) (hδ : δ ^ 2 = d ^ 2) :
      A' * ((δ - B) / A') ^ 2 + 2 * B * ((δ - B) / A') = C := by
    have : A' * ((δ - B) / A') = δ - B := mul_div_cancel₀ _ A0.ne'
    apply mul_left_cancel₀ A0.ne'
    linear_combination (A' * ((δ - B) / A') + δ + B) * this + hδ + d2
  have r1 : 0 < (d - B) / A' := div_pos (by linarith) A0
  have r2 : (-d - B) / A' < 0 := div_neg_of_neg_of_pos (by linarith) A0
  have h1 := on _ (root d rfl)
  have h2 := on _ (root (-d) (neg_sq d))
  have ne : (d - B) / A' ≠ (-d - B) / A' := by linarith
  have e := line_from (x₀ := x₀) (β := β) ne
  have e' := line_start (x₀ := x₀) (β := β) r1.ne'
  rw [← hc, ← hs] at e e'
  have np : (!₂[x₀ + (d - B) / A' * c, (d - B) / A' * s] : Plane)
      ≠ !₂[x₀ + (-d - B) / A' * c, (-d - B) / A' * s] := by
    intro f
    have f0 : x₀ + (d - B) / A' * c = x₀ + (-d - B) / A' * c := congrArg (fun X : Plane => X 0) f
    have f1 : (d - B) / A' * s = (-d - B) / A' * s := congrArg (fun X : Plane => X 1) f
    exact ne (by linear_combination c * f0 + s * f1 - ((d - B) / A' - (-d - B) / A') * n)
  obtain ⟨Y, hY, y0, y1⟩ := exists_path (by norm_num) (by norm_num) h2 h1 np
  refine ⟨fun i => Y (i + 1), ⟨fun i => hY.on _, fun i => hY.ne _, fun i => hY.bounce _⟩,
    ⟨_, r1, y1⟩, ?_⟩
  have b := hY.bounce 0
  change thru (Y 1) (Y 2) = mirror 4 3 (Y 1) '' thru (Y 0) (Y 1) at b
  change thru (Y 1) (Y 2) = mirror 4 3 (Y 1) '' thru !₂[x₀, 0] (Y 1)
  rw [b, y0, y1, e, e']

/-- Step 3. The number of the first line is `(x₀² - 7) sin² β`, and its sign gives the three cases. -/
theorem step_three {x₀ β : ℝ} (h0 : 0 ≤ x₀) (hβ : Real.sin β ≠ 0) {Q : ℕ → Plane}
    (hQ : KickedFrom x₀ β Q) :
    let F₁ : Plane := !₂[√7, 0]
    let F₂ : Plane := !₂[-√7, 0]
    ((Disjoint (segment ℝ !₂[x₀, 0] (Q 0)) (segment ℝ F₂ F₁) ∧
      ∀ i, Disjoint (segment ℝ (Q i) (Q (i + 1))) (segment ℝ F₂ F₁)) ↔ 7 < x₀ ^ 2) ∧
    ((∀ i, F₁ ∉ segment ℝ (Q i) (Q (i + 1)) ∧ F₂ ∉ segment ℝ (Q i) (Q (i + 1)) ∧
      ∃ X ∈ openSegment ℝ (Q i) (Q (i + 1)), X ∈ segment ℝ F₂ F₁) ↔ x₀ ^ 2 < 7) ∧
    ((∀ i, F₁ ∈ openSegment ℝ (Q i) (Q (i + 1)) ∨ F₂ ∈ openSegment ℝ (Q i) (Q (i + 1))) ↔
      x₀ ^ 2 = 7) := by
  intro F₁ F₂
  have h7 : √7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  obtain ⟨hP, ⟨r, r0, q0⟩, b⟩ := hQ
  have n : (-Real.sin β) ^ 2 + Real.cos β ^ 2 = 1 := by rw [neg_sq]; exact Real.sin_sq_add_cos_sq β
  have e := line_start (x₀ := x₀) (β := β) r0.ne'
  rw [← q0] at e
  -- the line after the first bounce has the same number
  obtain ⟨u, v, w, n', e'⟩ := exists_unit (hP.ne 0)
  have hk : k √7 u w = (x₀ ^ 2 - 7) * Real.sin β ^ 2 := by
    rw [Caustic.step_two (by norm_num) (by norm_num) (Real.sqrt_nonneg 7) (by rw [h7]; norm_num)
      (hP.on 0) n n' (e ▸ right_mem _ _) (by rw [← e, ← e']; exact b.symm), FocalProduct.k_eq, h7]
    ring
  obtain ⟨c1, c2, c3⟩ := by_number hP n' e'
  have p : 0 < Real.sin β ^ 2 := by positivity
  rw [hk] at c1 c2 c3
  rw [mul_pos_iff_of_pos_right p, sub_pos] at c1
  rw [← neg_pos, ← neg_mul, mul_pos_iff_of_pos_right p, neg_pos, sub_neg] at c2
  rw [mul_eq_zero, or_iff_left p.ne', sub_eq_zero] at c3
  refine ⟨⟨fun h => c1.1 h.2, fun h => ⟨?_, c1.2 h⟩⟩, c2, c3⟩
  -- the way to the first bounce has only the ball's place on the long axis
  rw [Set.disjoint_left]
  rintro X ⟨s, t, hs, ht, hst, rfl⟩ ⟨s', t', hs', ht', hst', f⟩
  have f0 : s' * -√7 + t' * √7 = s * x₀ + t * (Q 0) 0 := congrArg (fun X : Plane => X 0) f
  have f1 : s' * 0 + t' * 0 = s * 0 + t * (Q 0) 1 := congrArg (fun X : Plane => X 1) f
  have q1 : (Q 0) 1 = r * Real.sin β := by rw [q0]; rfl
  have t0 : t = 0 := by
    have : t * (r * Real.sin β) = 0 := by rw [← q1]; linarith
    exact (mul_eq_zero.1 this).resolve_right (mul_ne_zero r0.ne' hβ)
  have s1 : s = 1 := by linarith
  rw [t0, s1] at f0
  have : √7 < x₀ := Real.sqrt_lt_sqrt (by norm_num) h |>.trans_eq (Real.sqrt_sq h0)
  nlinarith [Real.sqrt_nonneg 7]

/-- x.geo.table.kick.solution. The foci; for every `t` a path and the parts (a) and (b); for every `x₀` and
every direction outside the long axis a path and part (c). -/
theorem kick :
    let F₁ : Plane := !₂[√7, 0]
    let F₂ : Plane := !₂[-√7, 0]
    ellipse 4 3 = {X | dist X F₁ + dist X F₂ = 2 * 4} ∧
    (∀ t : ℝ, -4 ≤ t → t ≤ 4 →
      (∃ P : ℕ → Plane, IsPath 4 3 P ∧ P 0 = !₂[0, 3] ∧ (!₂[t, 0] : Plane) ∈ thru (P 0) (P 1)) ∧
        ∀ P : ℕ → Plane, IsPath 4 3 P → P 0 = !₂[0, 3] → (!₂[t, 0] : Plane) ∈ thru (P 0) (P 1) →
          -- (a) never, always, through a focus
          ((∀ i, Disjoint (segment ℝ (P i) (P (i + 1))) (segment ℝ F₂ F₁)) ↔ 7 < t ^ 2) ∧
          ((∀ i, F₁ ∉ segment ℝ (P i) (P (i + 1)) ∧ F₂ ∉ segment ℝ (P i) (P (i + 1)) ∧
            ∃ X ∈ openSegment ℝ (P i) (P (i + 1)), X ∈ segment ℝ F₂ F₁) ↔ t ^ 2 < 7) ∧
          ((∀ i, F₁ ∈ openSegment ℝ (P i) (P (i + 1)) ∨ F₂ ∈ openSegment ℝ (P i) (P (i + 1))) ↔
            t ^ 2 = 7) ∧
          -- (b)
          (IsTangent ((16 / 5) ^ 2) ((9 / 5) ^ 2) (thru (P 0) (P 1)) ↔ t = 4 ∨ t = -4) ∧
          (t = 4 → P 1 = !₂[4, 0] ∧ P 2 = !₂[0, -3] ∧ P 3 = !₂[-4, 0]) ∧
          (t = -4 → P 1 = !₂[-4, 0] ∧ P 2 = !₂[0, -3] ∧ P 3 = !₂[4, 0]) ∧
          (t = 4 ∨ t = -4 → P 4 = P 0 ∧ P 1 ≠ P 0 ∧ P 2 ≠ P 0 ∧ P 3 ≠ P 0 ∧
            dist (P 0) (P 1) + dist (P 1) (P 2) + dist (P 2) (P 3) + dist (P 3) (P 4) = 20)) ∧
    -- (c)
    ∀ x₀ β : ℝ, 0 ≤ x₀ → x₀ < 4 → Real.sin β ≠ 0 →
      (∃ Q, KickedFrom x₀ β Q) ∧ ∀ Q, KickedFrom x₀ β Q →
        ((Disjoint (segment ℝ !₂[x₀, 0] (Q 0)) (segment ℝ F₂ F₁) ∧
          ∀ i, Disjoint (segment ℝ (Q i) (Q (i + 1))) (segment ℝ F₂ F₁)) ↔ 7 < x₀ ^ 2) ∧
        ((∀ i, F₁ ∉ segment ℝ (Q i) (Q (i + 1)) ∧ F₂ ∉ segment ℝ (Q i) (Q (i + 1)) ∧
          ∃ X ∈ openSegment ℝ (Q i) (Q (i + 1)), X ∈ segment ℝ F₂ F₁) ↔ x₀ ^ 2 < 7) ∧
        ((∀ i, F₁ ∈ openSegment ℝ (Q i) (Q (i + 1)) ∨ F₂ ∈ openSegment ℝ (Q i) (Q (i + 1))) ↔
          x₀ ^ 2 = 7) := by
  intro F₁ F₂
  have h7 : √7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  refine ⟨(FocalProduct.foci_ellipse (by norm_num) (by norm_num) (by positivity)).2
    (by rw [h7]; norm_num), fun t _ _ => ⟨?_, fun P hP h0 ht => ?_⟩,
    fun x₀ β h0 h4 hβ => ⟨exists_kicked h0 h4 β, fun Q hQ => step_three h0 hβ hQ⟩⟩
  · -- the second point of the first line on the edge
    let Q : Plane := !₂[32 * t / (16 + t ^ 2), 3 * (t ^ 2 - 16) / (16 + t ^ 2)]
    have hQ : Q ∈ ellipse 4 3 := by
      change (32 * t / (16 + t ^ 2)) ^ 2 / 4 ^ 2 + (3 * (t ^ 2 - 16) / (16 + t ^ 2)) ^ 2 / 3 ^ 2 = 1
      field_simp; ring
    have ne : Q ≠ A := by
      intro e
      have : 3 * (t ^ 2 - 16) / (16 + t ^ 2) = 3 := congrArg (fun X : Plane => X 1) e
      rw [div_eq_iff (by positivity)] at this
      linarith
    obtain ⟨P, hP, h0, h1⟩ := exists_path (by norm_num) (by norm_num) A_mem hQ ne
    refine ⟨P, hP, h0, ?_⟩
    rw [h0, h1, mem_thru]
    refine ⟨(16 + t ^ 2) / 32, ?_, ?_⟩
    · change t = 0 + (16 + t ^ 2) / 32 * (32 * t / (16 + t ^ 2) - 0); field_simp; ring
    · change 0 = 3 + (16 + t ^ 2) / 32 * (3 * (t ^ 2 - 16) / (16 + t ^ 2) - 3); field_simp; ring
  · obtain ⟨a1, a2, a3⟩ := step_one hP h0 ht
    have ne : P 1 ≠ A := by have := hP.ne 0; rw [h0] at this; exact this
    have ht' := ht
    rw [h0] at ht'
    have r1 (h : t = 4) := rhombus (Or.inl rfl) hP h0 (by rw [mul_one, ← h]; exact ht)
    have r2 (h : t = -4) := rhombus (Or.inr rfl) hP h0
      (by rw [show (4 : ℝ) * -1 = -4 by norm_num, ← h]; exact ht)
    refine ⟨a1, a2, a3, by rw [h0]; exact step_two ne ht', fun h => ?_, fun h => ?_, fun h => ?_⟩
    · obtain ⟨p1, p2, p3, -⟩ := r1 h
      rw [mul_one] at p1 p3; exact ⟨p1, p2, p3⟩
    · obtain ⟨p1, p2, p3, -⟩ := r2 h
      rw [show (4 : ℝ) * -1 = -4 by norm_num] at p1
      rw [show -((4 : ℝ) * -1) = 4 by norm_num] at p3; exact ⟨p1, p2, p3⟩
    · obtain ⟨ε, hε, p1, p2, p3, p4⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ P 1 = !₂[4 * ε, 0] ∧
          P 2 = !₂[0, -3] ∧ P 3 = !₂[-(4 * ε), 0] ∧ P 4 = A := by
        rcases h with h | h
        · exact ⟨1, Or.inl rfl, r1 h⟩
        · exact ⟨-1, Or.inr rfl, r2 h⟩
      have ε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
      have side {X Y : Plane} (h : (X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2 = 25) : dist X Y = 5 := by
        rw [← sq_eq_sq₀ dist_nonneg (by norm_num), dist_sq2, h]; norm_num
      have c1 {X Y : Plane} (h : X 1 ≠ Y 1) : X ≠ Y := fun e => h (by rw [e])
      refine ⟨by rw [p4, h0]; rfl, c1 ?_, c1 ?_, c1 ?_, ?_⟩
      · rw [p1, h0]; norm_num
      · rw [p2, h0]; norm_num
      · rw [p3, h0]; norm_num
      · rw [p4, p1, p2, p3, h0]
        rw [side, side, side, side]
        · norm_num
        · change (-(4 * ε) - 0) ^ 2 + ((0 : ℝ) - 3) ^ 2 = 25; linear_combination 16 * ε2
        · change (0 - -(4 * ε)) ^ 2 + ((-3 : ℝ) - 0) ^ 2 = 25; linear_combination 16 * ε2
        · change (4 * ε - 0) ^ 2 + ((0 : ℝ) - -3) ^ 2 = 25; linear_combination 16 * ε2
        · change (0 - 4 * ε) ^ 2 + ((3 : ℝ) - 0) ^ 2 = 25; linear_combination 16 * ε2

end Arche.Lessons.Next.N10Table.Kick
