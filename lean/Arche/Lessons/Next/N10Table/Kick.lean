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
  have h7 : √7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have ne : P 1 ≠ A := by rw [← h0]; exact hP.ne 0
  rw [h0] at ht
  obtain ⟨u, v, w, n, e, hk⟩ := first_line ne ht
  rw [← h0] at e
  -- all lines have the same number
  choose u' v' w' n' e' using fun i => exists_unit (hP.ne i)
  have all (i) := by
    have c := cases (hP.on i) (hP.on (i + 1)) (n' i) (e' i)
    rwa [Caustic.step_three (by norm_num) (by norm_num) (Real.sqrt_nonneg 7) (by rw [h7]; norm_num)
      hP n e i (n' i) (e' i), hk] at c
  have p : 0 < 9 + t ^ 2 := by positivity
  have s1 : 0 < 9 * (t ^ 2 - 7) / (9 + t ^ 2) ↔ 7 < t ^ 2 := by
    rw [div_pos_iff_of_pos_right p]; constructor <;> intro h <;> linarith
  have s2 : 9 * (t ^ 2 - 7) / (9 + t ^ 2) < 0 ↔ t ^ 2 < 7 := by
    rw [div_lt_iff₀ p, zero_mul]; constructor <;> intro h <;> linarith
  have s3 : 9 * (t ^ 2 - 7) / (9 + t ^ 2) = 0 ↔ t ^ 2 = 7 := by
    rw [div_eq_zero_iff, or_iff_left p.ne']; constructor <;> intro h <;> linarith
  exact ⟨⟨fun h => s1.1 ((all 0).1.1 (h 0)), fun h i => (all i).1.2 (s1.2 h)⟩,
    ⟨fun h => s2.1 ((all 0).2.1.1 (h 0)), fun h i => (all i).2.1.2 (s2.2 h)⟩,
    ⟨fun h => s3.1 ((all 0).2.2.1 (h 0)), fun h i => (all i).2.2.2 (s3.2 h)⟩⟩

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

/-- x.geo.table.kick.solution. For every `t` there is a path; the parts (a) and (b). -/
theorem kick {t : ℝ} (_ht : -4 ≤ t ∧ t ≤ 4) :
    let F₁ : Plane := !₂[√7, 0]
    let F₂ : Plane := !₂[-√7, 0]
    ellipse 4 3 = {X | dist X F₁ + dist X F₂ = 2 * 4} ∧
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
        dist (P 0) (P 1) + dist (P 1) (P 2) + dist (P 2) (P 3) + dist (P 3) (P 4) = 20) := by
  intro F₁ F₂
  have h7 : √7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  refine ⟨(FocalProduct.foci_ellipse (by norm_num) (by norm_num) (by positivity)).2
    (by rw [h7]; norm_num), ?_, fun P hP h0 ht => ?_⟩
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
