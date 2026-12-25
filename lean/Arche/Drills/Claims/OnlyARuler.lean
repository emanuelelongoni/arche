import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.Midpoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-! Certificates for what the assignment `only-a-ruler` in `library/inquiries/projective.yaml` asserts.
The sheet is the whole real plane `ℝ × ℝ`. -/

namespace Arche.Drills.Claims.OnlyARuler

/-- A point of the sheet. -/
abbrev Pt := ℝ × ℝ

/-- Twice the area of the triangle `P Q R`, with a sign that says on which side of the line from `P` to
`Q` the point `R` lies. -/
def side (P Q R : Pt) : ℝ := (Q.1 - P.1) * (R.2 - P.2) - (Q.2 - P.2) * (R.1 - P.1)

/-- A line is given by two of its points. They need not be marked on the sheet. -/
abbrev Line := Pt × Pt

/-- The point `R` lies on the line `l`. -/
def On (l : Line) (R : Pt) : Prop := side l.1 l.2 R = 0

/-- `R` is the one and only common point of the lines `k` and `l`. -/
def Meets (k l : Line) (R : Pt) : Prop := ∀ X, On k X ∧ On l X ↔ X = R

/-- The lines `k` and `l` have the same direction. (A line is parallel to itself.) -/
def Parallel (k l : Line) : Prop :=
  (k.2.1 - k.1.1) * (l.2.2 - l.1.2) = (k.2.2 - k.1.2) * (l.2.1 - l.1.1)

/-! ### What an instruction is -/

/-- One step with pencil and ruler. The numbers say which of the marked points, or which of the drawn
lines, are meant, in the order in which they came onto the sheet, from `0` on. -/
inductive Step
  /-- Mark any point of the sheet. -/
  | free
  /-- Mark any point of the line number `i`. -/
  | freeOn (i : ℕ)
  /-- Join the points number `i` and `j`. -/
  | join (i j : ℕ)
  /-- Mark the point in which the lines number `i` and `j` meet. -/
  | meet (i j : ℕ)

/-- A sheet: the marked points and the drawn lines, in their order. -/
@[ext] structure Sheet where
  /-- the marked points -/
  pts : List Pt
  /-- the drawn lines -/
  lines : List Line

/-- `Run ps s t`: with some choice of the free points, the steps `ps` can be carried out on the sheet
`s`, and then the sheet looks like `t`. Two points can be joined only if they are different, and two
lines give a point only if they have exactly one point in common. -/
def Run : List Step → Sheet → Sheet → Prop
  | [], s, t => t = s
  | .free :: ps, s, t => ∃ R, Run ps ⟨s.pts ++ [R], s.lines⟩ t
  | .freeOn i :: ps, s, t => ∃ l R, s.lines[i]? = some l ∧ On l R ∧ Run ps ⟨s.pts ++ [R], s.lines⟩ t
  | .join i j :: ps, s, t => ∃ P Q, s.pts[i]? = some P ∧ s.pts[j]? = some Q ∧ P ≠ Q ∧
      Run ps ⟨s.pts, s.lines ++ [(P, Q)]⟩ t
  | .meet i j :: ps, s, t => ∃ k l R, s.lines[i]? = some k ∧ s.lines[j]? = some l ∧ Meets k l R ∧
      Run ps ⟨s.pts ++ [R], s.lines⟩ t

/-- The instruction `ps` leads from the sheet `s` to the goal for certain: it can be carried out for at
least one choice of the free points, and whenever it can be carried out, the goal is reached. -/
def Leads (ps : List Step) (s : Sheet) (goal : Sheet → Prop) : Prop :=
  (∃ t, Run ps s t) ∧ ∀ t, Run ps s t → goal t

theorem run_append (ps qs : List Step) (s t : Sheet) :
    Run (ps ++ qs) s t ↔ ∃ r, Run ps s r ∧ Run qs r t := by
  induction ps generalizing s with
  | nil => simp [Run]
  | cons a ps ih => cases a <;> simp only [List.cons_append, Run, ih] <;> grind

section steps

variable {ps : List Step} {p : List Pt} {L : List Line} {t : Sheet} {i j : ℕ}

theorem run_free : Run (.free :: ps) ⟨p, L⟩ t ↔ ∃ R, Run ps ⟨p ++ [R], L⟩ t := Iff.rfl

theorem run_freeOn {l : Line} (h : L[i]? = some l) :
    Run (.freeOn i :: ps) ⟨p, L⟩ t ↔ ∃ R, On l R ∧ Run ps ⟨p ++ [R], L⟩ t := by
  simp [Run, h]

theorem run_join {P Q : Pt} (h : p[i]? = some P) (h' : p[j]? = some Q) :
    Run (.join i j :: ps) ⟨p, L⟩ t ↔ P ≠ Q ∧ Run ps ⟨p, L ++ [(P, Q)]⟩ t := by
  simp [Run, h, h']

theorem run_meet {k l : Line} (h : L[i]? = some k) (h' : L[j]? = some l) :
    Run (.meet i j :: ps) ⟨p, L⟩ t ↔ ∃ R, Meets k l R ∧ Run ps ⟨p ++ [R], L⟩ t := by
  simp [Run, h, h']

theorem lk {α : Type*} {l m : List α} {x : α} {i : ℕ} (h : l[i]? = some x) :
    (l ++ m)[i]? = some x := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  simp [List.getElem?_append, hi]

end steps

/-- Finds a point or a line in the list of a sheet. -/
macro "look" : tactic =>
  `(tactic| first
    | rfl
    | assumption
    | (simp [List.getElem?_append]; done)
    | ((repeat apply lk); assumption))

/-! ### Lines and their meeting points -/

theorem meets_iff {k l : Line} (hk : k.1 ≠ k.2) (R : Pt) :
    Meets k l R ↔ On k R ∧ On l R ∧ ¬ (On l k.1 ∧ On l k.2) := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := k
  obtain ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ := l
  obtain ⟨x, y⟩ := R
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := (h (x, y)).2 rfl
    refine ⟨h1, h2, fun ⟨h3, h4⟩ => hk ?_⟩
    rw [(h (a, b)).1 ⟨by simp [On, side], h3⟩, (h (c, d)).1 ⟨by simp only [On, side]; ring, h4⟩]
  · rintro ⟨h1, h2, h3⟩ ⟨u, v⟩
    simp only [On, side, ne_eq, Prod.mk.injEq] at *
    refine ⟨fun ⟨h4, h5⟩ => ?_, by rintro ⟨rfl, rfl⟩; exact ⟨h1, h2⟩⟩
    have hD : (c - a) * (d' - b') - (d - b) * (c' - a') ≠ 0 := by
      intro hD
      apply h3
      by_cases hc : c - a = 0
      · have hd : d - b ≠ 0 := fun hd => hk ⟨by linarith, by linarith⟩
        constructor <;> apply mul_left_cancel₀ hd <;> simp only [mul_zero]
        · linear_combination (d - b) * h2 - (d' - b') * h1 + (y - b) * hD
        · linear_combination (d - b) * h2 - (d' - b') * h1 + (y - b) * hD - (d - b) * hD
      · constructor <;> apply mul_left_cancel₀ hc <;> simp only [mul_zero]
        · linear_combination (c - a) * h2 - (c' - a') * h1 + (x - a) * hD
        · linear_combination (c - a) * h2 - (c' - a') * h1 + (x - a) * hD - (c - a) * hD
    constructor <;> apply mul_left_cancel₀ hD
    · linear_combination (c' - a') * (h4 - h1) - (c - a) * (h5 - h2)
    · linear_combination (d' - b') * (h4 - h1) - (d - b) * (h5 - h2)

/-- The map with the matrix with the columns `u`, `v`, followed by the shift by `O`. -/
def aff (O u v X : Pt) : Pt := (O.1 + X.1 * u.1 + X.2 * v.1, O.2 + X.1 * u.2 + X.2 * v.2)

section aff

variable {O u v : Pt}

theorem side_aff (P Q R : Pt) : side (aff O u v P) (aff O u v Q) (aff O u v R) =
    (u.1 * v.2 - u.2 * v.1) * side P Q R := by
  simp only [side, aff]; ring

theorem aff_surj (h : u.1 * v.2 - u.2 * v.1 ≠ 0) (Y : Pt) : ∃ X, aff O u v X = Y := by
  obtain ⟨i, hi⟩ : ∃ i, (u.1 * v.2 - u.2 * v.1) * i = 1 := ⟨_, mul_inv_cancel₀ h⟩
  refine ⟨(((Y.1 - O.1) * v.2 - (Y.2 - O.2) * v.1) * i,
    (u.1 * (Y.2 - O.2) - u.2 * (Y.1 - O.1)) * i), ?_⟩
  ext <;> simp only [aff]
  · linear_combination (Y.1 - O.1) * hi
  · linear_combination (Y.2 - O.2) * hi

theorem aff_inj (h : u.1 * v.2 - u.2 * v.1 ≠ 0) {X Y : Pt} : aff O u v X = aff O u v Y ↔ X = Y := by
  refine ⟨fun e => ?_, fun e => by rw [e]⟩
  simp only [aff, Prod.mk.injEq] at e
  ext <;> apply mul_left_cancel₀ h
  · linear_combination v.2 * e.1 - v.1 * e.2
  · linear_combination u.1 * e.2 - u.2 * e.1

theorem on_aff (h : u.1 * v.2 - u.2 * v.1 ≠ 0) (P Q R : Pt) :
    On (aff O u v P, aff O u v Q) (aff O u v R) ↔ On (P, Q) R := by
  simp [On, side_aff, h]

theorem meets_aff (h : u.1 * v.2 - u.2 * v.1 ≠ 0) (P Q P' Q' R : Pt) :
    Meets (aff O u v P, aff O u v Q) (aff O u v P', aff O u v Q') (aff O u v R) ↔
      Meets (P, Q) (P', Q') R := by
  constructor
  · intro H X
    simpa only [on_aff h, aff_inj h] using H (aff O u v X)
  · intro H Y
    obtain ⟨X, rfl⟩ := aff_surj (O := O) h Y
    simpa only [on_aff h, aff_inj h] using H X

theorem parallel_aff (h : u.1 * v.2 - u.2 * v.1 ≠ 0) (P Q P' Q' : Pt) :
    Parallel (aff O u v P, aff O u v Q) (aff O u v P', aff O u v Q') ↔ Parallel (P, Q) (P', Q') := by
  simp only [Parallel, aff]
  constructor <;> intro H
  · apply mul_left_cancel₀ h; linear_combination H
  · linear_combination (u.1 * v.2 - u.2 * v.1) * H

theorem mid_eq (A B : Pt) : midpoint ℝ A B = ((A.1 + B.1) / 2, (A.2 + B.2) / 2) := by
  ext <;> simp [midpoint_eq_smul_add] <;> ring

theorem mid_aff (P Q : Pt) :
    midpoint ℝ (aff O u v P) (aff O u v Q) = aff O u v (midpoint ℝ P Q) := by
  simp only [mid_eq, aff]; ext <;> simp only <;> ring

/-- Three points that are not on one line are the image of `(0,0)`, `(1,0)`, `(0,1)`. -/
theorem frame {A B C : Pt} (h : ¬ On (A, B) C) : ∃ O u v : Pt, u.1 * v.2 - u.2 * v.1 ≠ 0 ∧
    A = aff O u v (0, 0) ∧ B = aff O u v (1, 0) ∧ C = aff O u v (0, 1) :=
  ⟨A, B - A, C - A, by simpa [On, side] using h, by simp [aff], by simp [aff], by simp [aff]⟩

end aff

/-! ### The middle from a parallel -/

/-- What the figure of the first construction must fulfil. -/
def HalfFig (A B : Pt) (l : Line) (P D C Q M : Pt) : Prop :=
  A ≠ P ∧ B ≠ P ∧ Meets (A, P) l D ∧ Meets (B, P) l C ∧ A ≠ C ∧ B ≠ D ∧ Meets (A, C) (B, D) Q ∧
    P ≠ Q ∧ A ≠ B ∧ Meets (P, Q) (A, B) M

theorem halfFig_iff {A B : Pt} {l : Line} (hl : l.1 ≠ l.2) (hp : Parallel (A, B) l) (hA : ¬ On l A)
    (P : Pt) : (∀ D C Q M, HalfFig A B l P D C Q M → M = midpoint ℝ A B) ∧
    ((∃ D C Q M, HalfFig A B l P D C Q M) ↔ A ≠ B ∧ ¬ On (A, B) P ∧ ¬ On l P ∧
      2 * side A B P ≠ side A B l.1) := by
  obtain ⟨U, V⟩ := l
  by_cases hAB : A = B
  · subst hAB
    exact ⟨fun D C Q M h => absurd rfl h.2.2.2.2.2.2.2.2.1, by simp [HalfFig]⟩
  have hU : ¬ On (A, B) U := by
    intro h
    apply hA
    simp only [On, side, Parallel] at *
    by_cases hc : B.1 - A.1 = 0
    · have hd : B.2 - A.2 ≠ 0 := fun hd => hAB (Prod.ext (by linarith) (by linarith))
      apply mul_left_cancel₀ hd
      linear_combination (U.2 - A.2) * hp - (V.2 - U.2) * h
    · apply mul_left_cancel₀ hc
      linear_combination (U.1 - A.1) * hp - (V.1 - U.1) * h
  obtain ⟨O, u, v, e, rfl, rfl, rfl⟩ := frame hU
  obtain ⟨⟨w, w'⟩, rfl⟩ := aff_surj (O := O) e V
  obtain ⟨⟨p, q⟩, rfl⟩ := aff_surj (O := O) e P
  rw [parallel_aff e] at hp
  obtain rfl : w' = 1 := by simp [Parallel] at hp; linarith
  simp only [ne_eq, aff_inj e] at hl
  have hw : w ≠ 0 := fun h => hl (by rw [h])
  constructor
  · intro D C Q M
    obtain ⟨⟨d, d'⟩, rfl⟩ := aff_surj (O := O) e D
    obtain ⟨⟨c, c'⟩, rfl⟩ := aff_surj (O := O) e C
    obtain ⟨⟨x, y⟩, rfl⟩ := aff_surj (O := O) e Q
    obtain ⟨⟨m, m'⟩, rfl⟩ := aff_surj (O := O) e M
    simp only [HalfFig, meets_aff e, ne_eq, aff_inj e, mid_aff]
    rintro ⟨-, -, h1, h2, -, -, h3, h4, -, h5⟩
    obtain ⟨k1, k1'⟩ := (h1 _).2 rfl
    obtain ⟨k2, k2'⟩ := (h2 _).2 rfl
    obtain ⟨k3, k3'⟩ := (h3 _).2 rfl
    obtain ⟨k5, k5'⟩ := (h5 _).2 rfl
    simp only [On, side, sub_self, zero_mul, sub_zero, one_mul, mul_eq_zero, hw, false_or,
      sub_eq_zero] at k1' k2' k5'
    subst k1' k2' k5'
    simp only [On, side, Prod.mk.injEq] at k1 k2 k3 k3' h4 k5
    have hq : q * (1 + d - c) = 1 := by linear_combination k2 - k1
    have hq0 : q ≠ 0 := by rintro rfl; simp at hq
    have hy : (2 * q - 1) * y = q := by
      linear_combination q * k3 - q * k3' + y * hq
    have hq1 : q ≠ 1 := by
      rintro rfl
      exact h4 ⟨by linear_combination k1 + k3 - c * hy + hq, by linarith⟩
    rw [mid_eq]
    have : m = 1 / 2 := by
      have h6 : y * (m + q - 1) = q * m := by
        linear_combination -k5 + q * k3 + y * hq + y * k1
      have h7 : q * ((q - 1) * (2 * m - 1)) = 0 := by
        linear_combination (m + q - 1) * hy - (2 * q - 1) * h6
      have := (mul_eq_zero.1 ((mul_eq_zero.1 h7).resolve_left hq0)).resolve_left
        (sub_ne_zero.2 hq1)
      linarith
    subst this
    norm_num
  · have h0 : On (aff O u v (0, 0), aff O u v (1, 0)) (aff O u v (p, q)) ↔ q = 0 := by
      rw [on_aff e]; simp [On, side]
    have h1 : On (aff O u v (0, 1), aff O u v (w, 1)) (aff O u v (p, q)) ↔ q = 1 := by
      rw [on_aff e]; simp [On, side, hw, sub_eq_zero]
    have h2 : 2 * side (aff O u v (0, 0)) (aff O u v (1, 0)) (aff O u v (p, q)) =
        side (aff O u v (0, 0)) (aff O u v (1, 0)) (aff O u v (0, 1)) ↔ 2 * q - 1 = 0 := by
      rw [side_aff, side_aff]
      simp only [side]
      constructor <;> intro h
      · apply mul_left_cancel₀ e; linear_combination h
      · linear_combination (u.1 * v.2 - u.2 * v.1) * h
    rw [ne_eq, ne_eq, h0, h1, h2]
    constructor
    · rintro ⟨D, C, Q, M, h⟩
      obtain ⟨⟨d, d'⟩, rfl⟩ := aff_surj (O := O) e D
      obtain ⟨⟨c, c'⟩, rfl⟩ := aff_surj (O := O) e C
      obtain ⟨⟨x, y⟩, rfl⟩ := aff_surj (O := O) e Q
      obtain ⟨⟨m, m'⟩, rfl⟩ := aff_surj (O := O) e M
      simp only [HalfFig, meets_aff e, ne_eq, aff_inj e] at h
      obtain ⟨-, -, h1, h2, -, -, h3, h4, -, -⟩ := h
      obtain ⟨k1, k1'⟩ := (h1 _).2 rfl
      obtain ⟨k2, k2'⟩ := (h2 _).2 rfl
      obtain ⟨k3, k3'⟩ := (h3 _).2 rfl
      simp only [On, side, sub_self, zero_mul, sub_zero, mul_eq_zero, hw, false_or,
        sub_eq_zero] at k1' k2'
      subst k1' k2'
      simp only [On, side, Prod.mk.injEq] at k1 k2 k3 k3' h4
      have hq : q * (1 + d - c) = 1 := by linear_combination k2 - k1
      have hq0 : q ≠ 0 := by rintro rfl; simp at hq
      have hy : (2 * q - 1) * y = q := by
        linear_combination q * k3 - q * k3' + y * hq
      refine ⟨hAB, hq0, ?_, fun h => hq0 (by rw [← hy, h, zero_mul])⟩
      rintro rfl
      exact h4 ⟨by linear_combination k1 + k3 - c * hy + hq, by linarith⟩
    · rintro ⟨-, hq0, hq1, hq2⟩
      obtain ⟨r, hr⟩ : ∃ r, q * r = 1 := ⟨_, mul_inv_cancel₀ hq0⟩
      obtain ⟨y, hy⟩ : ∃ y, (2 * q - 1) * y = q := ⟨_, mul_div_cancel₀ q hq2⟩
      refine ⟨aff O u v (p * r, 1), aff O u v (1 + (p - 1) * r, 1),
        aff O u v ((1 + (p - 1) * r) * y, y), aff O u v (1 / 2, 0), ?_⟩
      have n1 : ((0 : ℝ), (0 : ℝ)) ≠ (p, q) := by simp [Ne.symm hq0]
      have n2 : ((1 : ℝ), (0 : ℝ)) ≠ (p, q) := by simp [Ne.symm hq0]
      have n5 : (p, q) ≠ ((1 + (p - 1) * r) * y, y) := by
        intro h
        have h := (Prod.mk.inj h).2
        have : q * (2 * (q - 1)) = 0 := by linear_combination hy + (2 * q - 1) * h
        simp [hq0, sub_ne_zero.2 hq1] at this
      simp only [HalfFig, meets_aff e, ne_eq, aff_inj e]
      refine ⟨n1, n2, ?_, ?_, by simp, by simp, ?_, n5, by simp, ?_⟩
      · rw [meets_iff n1]
        refine ⟨?_, ?_, ?_⟩ <;> simp only [On, side]
        · linear_combination -p * hr
        · ring
        · simp [hw]
      · rw [meets_iff n2]
        refine ⟨?_, ?_, ?_⟩ <;> simp only [On, side]
        · linear_combination -(p - 1) * hr
        · ring
        · simp [hw]
      · rw [meets_iff (by simp)]
        refine ⟨?_, ?_, ?_⟩ <;> simp only [On, side]
        · ring
        · linear_combination -r * hy + (2 * y - 1) * hr
        · rintro ⟨h, -⟩
          have : (1 : ℝ) = 0 := by linear_combination h
          norm_num at this
      · rw [meets_iff n5]
        refine ⟨?_, ?_, ?_⟩ <;> simp only [On, side]
        · linear_combination -(1 / 2) * hy - y * (p - 1) * hr
        · ring
        · simp [hq0]

/-- The first construction, as steps on a sheet with `n` points and `m` lines. The points number `a`
and `b` are `A` and `B`, and the line number `l` is parallel to the line `AB`. Choose `P` freely. Join
`A` and `B` with `P`; the two lines meet the line `l` in `D` and `C`. The lines `AC` and `BD` meet in
`Q`. The line `PQ` meets the line `AB` in the middle. -/
def half (a b l n m : ℕ) : List Step :=
  [.free, .join a n, .join b n, .meet m l, .meet (m + 1) l, .join a (n + 2), .join b (n + 1),
    .meet (m + 2) (m + 3), .join n (n + 3), .join a b, .meet (m + 4) (m + 5)]

theorem run_half {p : List Pt} {L : List Line} {a b l n m : ℕ} {A B : Pt} {k : Line} {t : Sheet}
    (hn : p.length = n) (hm : L.length = m) (ha : p[a]? = some A) (hb : p[b]? = some B)
    (hl : L[l]? = some k) :
    Run (half a b l n m) ⟨p, L⟩ t ↔ ∃ P D C Q M, HalfFig A B k P D C Q M ∧
      t = ⟨p ++ [P, D, C, Q, M], L ++ [(A, P), (B, P), (A, C), (B, D), (P, Q), (A, B)]⟩ := by
  subst hn hm
  rw [half, run_free]
  refine exists_congr fun P => ?_
  rw [run_join (P := A) (Q := P) (by look) (by look), run_join (P := B) (Q := P) (by look) (by look),
    run_meet (k := (A, P)) (l := k) (by look) (by look)]
  simp only [HalfFig, and_assoc, exists_and_left]
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun D => ?_
  refine and_congr_right fun _ => ?_
  rw [run_meet (k := (B, P)) (l := k) (by look) (by look)]
  refine exists_congr fun C => and_congr_right fun _ => ?_
  rw [run_join (P := A) (Q := C) (by look) (by look), run_join (P := B) (Q := D) (by look) (by look),
    run_meet (k := (A, C)) (l := (B, D)) (by look) (by look)]
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun Q => ?_
  refine and_congr_right fun _ => ?_
  rw [run_join (P := P) (Q := Q) (by look) (by look), run_join (P := A) (Q := B) (by look) (by look),
    run_meet (k := (P, Q)) (l := (A, B)) (by look) (by look)]
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun M => ?_
  refine and_congr_right fun _ => ?_
  simp [Run]

/-! ### The parallel from a middle -/

/-- What the figure of the second construction must fulfil. Here `M` is the middle of `A` and `B`. -/
def ParFig (A B M X R S T : Pt) : Prop :=
  A ≠ X ∧ On (A, X) R ∧ R ≠ B ∧ R ≠ M ∧ X ≠ B ∧ Meets (R, M) (X, B) S ∧ A ≠ S ∧
    Meets (A, S) (R, B) T ∧ X ≠ T

theorem exists_off {A B : Pt} (hAB : A ≠ B) : ∃ C, ¬ On (A, B) C := by
  refine ⟨(A.1 - (B.2 - A.2), A.2 + (B.1 - A.1)), fun h => hAB ?_⟩
  simp only [On, side] at h
  ext <;> nlinarith [sq_nonneg (B.1 - A.1), sq_nonneg (B.2 - A.2)]

theorem parFig_sound {A B X R S T : Pt} (hAB : A ≠ B) (h : ParFig A B (midpoint ℝ A B) X R S T) :
    ¬ On (A, B) X ∧ Parallel (A, B) (X, T) ∧ R ≠ A ∧ R ≠ X ∧ R ≠ midpoint ℝ A X := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have hX : ¬ On (A, B) X := by
    intro hX
    obtain ⟨C, hC⟩ := exists_off hAB
    obtain ⟨O, u, v, e, rfl, rfl, -⟩ := frame hC
    obtain ⟨⟨x, x'⟩, rfl⟩ := aff_surj (O := O) e X
    obtain ⟨⟨r, r'⟩, rfl⟩ := aff_surj (O := O) e R
    simp only [mid_aff, ne_eq, aff_inj e] at *
    rw [on_aff e] at h2 hX
    obtain rfl : x' = 0 := by simpa [On, side] using hX
    obtain rfl : r' = 0 := by
      have hx : x ≠ 0 := fun h => h1 (by rw [h])
      simpa [On, side, hx] using h2
    rw [meets_iff ((aff_inj e).not.2 h4)] at h6
    refine h6.2.2 ⟨?_, ?_⟩ <;> rw [on_aff e] <;> simp [On, side, mid_eq]
  refine ⟨hX, ?_⟩
  obtain ⟨O, u, v, e, rfl, rfl, rfl⟩ := frame hX
  obtain ⟨⟨r, r'⟩, rfl⟩ := aff_surj (O := O) e R
  obtain ⟨⟨x, y⟩, rfl⟩ := aff_surj (O := O) e S
  obtain ⟨⟨a, b⟩, rfl⟩ := aff_surj (O := O) e T
  simp only [mid_aff, ne_eq, aff_inj e, meets_aff e, on_aff e, parallel_aff e] at *
  obtain rfl : r = 0 := by simpa [On, side] using h2
  obtain ⟨k1, k2⟩ := (h6 _).2 rfl
  obtain ⟨k3, k4⟩ := (h8 _).2 rfl
  simp only [On, side, mid_eq] at k1 k2 k3 k4
  have hr : r' ≠ 0 := by
    rintro rfl
    obtain rfl : y = 0 := by linarith
    obtain rfl : x = 1 := by linarith
    have h := (h8 (0, 0)).1 (by simp [On, side])
    have h' := (h8 (1, 0)).1 (by simp [On, side])
    rw [← h'] at h
    simp at h
  have hx : x * (2 * r' - 1) = r' - 1 := by linear_combination 2 * k1 - k2
  have hy : y * (2 * r' - 1) = r' := by linear_combination (2 * r' - 1) * k2 - hx
  have hb : b = 1 := by
    apply mul_left_cancel₀ hr
    linear_combination (2 * r' - 1) * k3 - b * hx + a * hy + k4
  subst hb
  refine ⟨by simp [Parallel], ?_, ?_, ?_⟩
  · simp [hr]
  · rintro h
    obtain rfl : r' = 1 := (Prod.mk.inj h).2
    exact h9 (by rw [show a = 0 by linarith])
  · intro h
    have : r' = 1 / 2 := by simpa [mid_eq] using h
    subst this
    norm_num at hx

theorem parFig_exists {A B X R : Pt} (hX : ¬ On (A, B) X) (h1 : On (A, X) R) (h2 : R ≠ A)
    (h3 : R ≠ X) (h4 : R ≠ midpoint ℝ A X) : ∃ S T, ParFig A B (midpoint ℝ A B) X R S T := by
  obtain ⟨O, u, v, e, rfl, rfl, rfl⟩ := frame hX
  obtain ⟨⟨r', r⟩, rfl⟩ := aff_surj (O := O) e R
  simp only [mid_aff, ne_eq, aff_inj e, on_aff e] at *
  obtain rfl : r' = 0 := by simpa [On, side] using h1
  have hr0 : r ≠ 0 := by simpa using h2
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.2 (by simpa using h3)
  have hr2 : 2 * r - 1 ≠ 0 := by
    intro h
    exact h4 (by rw [mid_eq]; ext <;> simp; linarith)
  obtain ⟨i, hi⟩ : ∃ i, r * i = 1 := ⟨_, mul_inv_cancel₀ hr0⟩
  obtain ⟨j, hj⟩ : ∃ j, (2 * r - 1) * j = 1 := ⟨_, mul_inv_cancel₀ hr2⟩
  have hi0 : i ≠ 0 := by rintro rfl; simp at hi
  have hj0 : j ≠ 0 := by rintro rfl; simp at hj
  refine ⟨aff O u v ((r - 1) * j, r * j), aff O u v ((r - 1) * i, 1), ?_⟩
  simp only [ParFig, ne_eq, aff_inj e, on_aff e, meets_aff e, mid_eq]
  refine ⟨by simp, by simp [On, side], by simp, by simp, by simp, ?_, by simp [hr0, hj0], ?_,
    by simp [hr1, hi0]⟩
  · rw [meets_iff (by simp)]
    refine ⟨?_, ?_, ?_⟩ <;> simp only [On, side]
    · linear_combination (r / 2) * hj
    · linear_combination hj
    · rintro ⟨h, -⟩
      exact hr1 (by linear_combination h)
  · rw [meets_iff (by simp [hr0, hj0])]
    refine ⟨?_, ?_, ?_⟩ <;> simp only [On, side]
    · linear_combination -(r - 1) * j * hi
    · linear_combination (r - 1) * hi
    · rintro ⟨h, -⟩
      exact hr0 (by linear_combination -h)

/-- The second construction, as steps on a sheet with `n` points and `m` lines. The points number `a`,
`b`, `c` and `x` are `A`, `B`, the middle `M` of `A` and `B`, and `X`. Choose `R` freely on the line
`AX`. The lines `RM` and `XB` meet in `S`. The lines `AS` and `RB` meet in `T`. The line `XT` is the
parallel. -/
def par (a b c x n m : ℕ) : List Step :=
  [.join a x, .freeOn m, .join n b, .join n c, .join x b, .meet (m + 2) (m + 3), .join a (n + 1),
    .meet (m + 4) (m + 1), .join x (n + 2)]

theorem run_par {p : List Pt} {L : List Line} {a b c x n m : ℕ} {A B M X : Pt} {t : Sheet}
    (hn : p.length = n) (hm : L.length = m) (ha : p[a]? = some A) (hb : p[b]? = some B)
    (hc : p[c]? = some M) (hx : p[x]? = some X) :
    Run (par a b c x n m) ⟨p, L⟩ t ↔ ∃ R S T, ParFig A B M X R S T ∧
      t = ⟨p ++ [R, S, T], L ++ [(A, X), (R, B), (R, M), (X, B), (A, S), (X, T)]⟩ := by
  subst hn hm
  rw [par, run_join (P := A) (Q := X) (by look) (by look), run_freeOn (l := (A, X)) (by look)]
  simp only [ParFig, and_assoc, exists_and_left]
  refine and_congr_right fun _ => exists_congr fun R => and_congr_right fun _ => ?_
  rw [run_join (P := R) (Q := B) (by look) (by look), run_join (P := R) (Q := M) (by look) (by look),
    run_join (P := X) (Q := B) (by look) (by look),
    run_meet (k := (R, M)) (l := (X, B)) (by look) (by look)]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  refine exists_congr fun S => and_congr_right fun _ => ?_
  rw [run_join (P := A) (Q := S) (by look) (by look),
    run_meet (k := (A, S)) (l := (R, B)) (by look) (by look)]
  refine and_congr_right fun _ => exists_congr fun T => and_congr_right fun _ => ?_
  rw [run_join (P := X) (Q := T) (by look) (by look)]
  refine and_congr_right fun _ => ?_
  simp [Run]

/-! ### Maps that keep the ruler -/

/-- On the set `W` of points, the map `f` keeps different points different, and it keeps whether three
points are on one line. -/
structure Keeps (f : Pt → Pt) (W : Set Pt) : Prop where
  inj : ∀ P ∈ W, ∀ Q ∈ W, f P = f Q → P = Q
  on : ∀ P ∈ W, ∀ Q ∈ W, ∀ R ∈ W, On (f P, f Q) (f R) ↔ On (P, Q) R

/-- The image of a sheet. -/
def Sheet.map (f : Pt → Pt) (s : Sheet) : Sheet := ⟨s.pts.map f, s.lines.map (Prod.map f f)⟩

theorem run_sub {ps : List Step} {s t : Sheet} (h : Run ps s t) :
    s.pts ⊆ t.pts ∧ s.lines ⊆ t.lines := by
  induction ps generalizing s with
  | nil => obtain rfl : t = s := h; simp
  | cons a ps ih =>
    cases a with
    | free => obtain ⟨R, h⟩ := h; have := ih h; grind
    | freeOn i => obtain ⟨l, R, -, -, h⟩ := h; have := ih h; grind
    | join i j => obtain ⟨P, Q, -, -, -, h⟩ := h; have := ih h; grind
    | meet i j => obtain ⟨k, l, R, -, -, -, h⟩ := h; have := ih h; grind

/-- A photograph on which all marked points can be seen shows the same steps, carried out on the
photograph of the sheet at the start. -/
theorem run_map {f : Pt → Pt} {W : Set Pt} (hf : Keeps f W) {ps : List Step} {s t : Sheet}
    (h : Run ps s t) (hs : ∀ l ∈ s.lines, l.1 ≠ l.2 ∧ l.1 ∈ W ∧ l.2 ∈ W) (ht : ∀ P ∈ t.pts, P ∈ W) :
    Run ps (s.map f) (t.map f) := by
  induction ps generalizing s with
  | nil => obtain rfl : t = s := h; rfl
  | cons a ps ih =>
    cases a with
    | free =>
      obtain ⟨R, h⟩ := h
      exact ⟨f R, by simpa [Sheet.map] using ih h hs⟩
    | freeOn i =>
      obtain ⟨l, R, hl, hR, h⟩ := h
      have hl' := hs l (List.mem_of_getElem? hl)
      have hRW := ht R ((run_sub h).1 (by simp))
      exact ⟨(f l.1, f l.2), f R, by simp [Sheet.map, hl, Prod.map],
        (hf.on _ hl'.2.1 _ hl'.2.2 _ hRW).2 hR, by simpa [Sheet.map] using ih h hs⟩
    | join i j =>
      obtain ⟨P, Q, hP, hQ, hPQ, h⟩ := h
      have hPW := ht P ((run_sub h).1 (List.mem_of_getElem? hP))
      have hQW := ht Q ((run_sub h).1 (List.mem_of_getElem? hQ))
      refine ⟨f P, f Q, by simp [Sheet.map, hP], by simp [Sheet.map, hQ],
        fun e => hPQ (hf.inj _ hPW _ hQW e), ?_⟩
      have := ih h (by
        intro l hl
        rcases List.mem_append.1 hl with hl | hl
        · exact hs l hl
        · obtain rfl := List.mem_singleton.1 hl
          exact ⟨hPQ, hPW, hQW⟩)
      simpa [Sheet.map] using this
    | meet i j =>
      obtain ⟨k, l, R, hk, hl, hR, h⟩ := h
      have hk' := hs k (List.mem_of_getElem? hk)
      have hl' := hs l (List.mem_of_getElem? hl)
      have hRW := ht R ((run_sub h).1 (by simp))
      refine ⟨(f k.1, f k.2), (f l.1, f l.2), f R, by simp [Sheet.map, hk, Prod.map],
        by simp [Sheet.map, hl, Prod.map], ?_, by simpa [Sheet.map] using ih h hs⟩
      rw [meets_iff hk'.1] at hR
      rw [meets_iff fun e => hk'.1 (hf.inj _ hk'.2.1 _ hk'.2.2 e)]
      rw [hf.on _ hk'.2.1 _ hk'.2.2 _ hRW, hf.on _ hl'.2.1 _ hl'.2.2 _ hRW,
        hf.on _ hl'.2.1 _ hl'.2.2 _ hk'.2.1, hf.on _ hl'.2.1 _ hl'.2.2 _ hk'.2.2]
      exact hR

/-- The denominator of the photograph `photo A B c`. -/
noncomputable def den (A B : Pt) (c : ℝ) (X : Pt) : ℝ :=
  1 + (c - 1) * (((X.1 - A.1) * (B.1 - A.1) + (X.2 - A.2) * (B.2 - A.2)) *
    ((B.1 - A.1) ^ 2 + (B.2 - A.2) ^ 2)⁻¹)

/-- A projective map that keeps `A` and `B`: the shift from `A` to `X` is multiplied by `c` and divided
by a number that is `1` in `A` and `c` in `B`. -/
noncomputable def photo (A B : Pt) (c : ℝ) (X : Pt) : Pt :=
  (A.1 + c * (X.1 - A.1) / den A B c X, A.2 + c * (X.2 - A.2) / den A B c X)

section photo

variable {A B : Pt} {c : ℝ}

theorem sq_ne (hAB : A ≠ B) : (B.1 - A.1) ^ 2 + (B.2 - A.2) ^ 2 ≠ 0 := by
  intro h
  exact hAB (by ext <;> nlinarith [sq_nonneg (B.1 - A.1), sq_nonneg (B.2 - A.2)])

theorem den_right (hAB : A ≠ B) : den A B c B = c := by
  have := mul_inv_cancel₀ (sq_ne hAB)
  rw [den]; linear_combination (c - 1) * this

theorem den_mid (hAB : A ≠ B) : den A B c (midpoint ℝ A B) = (1 + c) / 2 := by
  have := mul_inv_cancel₀ (sq_ne hAB)
  rw [den, mid_eq]; linear_combination (c - 1) / 2 * this

theorem photo_left : photo A B c A = A := by simp [photo]

theorem photo_right (hAB : A ≠ B) (hc : 0 < c) : photo A B c B = B := by
  rw [photo, den_right hAB]
  ext <;> simp only <;> rw [mul_div_cancel_left₀ _ hc.ne'] <;> ring

theorem photo_mid (hAB : A ≠ B) (hc : 1 < c) : photo A B c (midpoint ℝ A B) ≠ midpoint ℝ A B := by
  intro h
  have h0 : (1 + c) / 2 ≠ 0 := by positivity
  rw [photo, den_mid hAB, mid_eq] at h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have e1 : c * ((A.1 + B.1) / 2 - A.1) = ((B.1 - A.1) / 2) * ((1 + c) / 2) := by
    rw [← div_eq_iff h0]; linear_combination h1
  have e2 : c * ((A.2 + B.2) / 2 - A.2) = ((B.2 - A.2) / 2) * ((1 + c) / 2) := by
    rw [← div_eq_iff h0]; linear_combination h2
  have hc' : c - 1 ≠ 0 := by linarith
  apply hAB
  ext <;> apply mul_left_cancel₀ hc'
  · linear_combination -4 * e1
  · linear_combination -4 * e2

/-- The photograph multiplies the areas of triangles by numbers that are positive where the denominator
is. -/
theorem side_photo {P Q R : Pt} (hP : den A B c P ≠ 0) (hQ : den A B c Q ≠ 0)
    (hR : den A B c R ≠ 0) : side (photo A B c P) (photo A B c Q) (photo A B c R) =
      c ^ 2 / (den A B c P * den A B c Q * den A B c R) * side P Q R := by
  simp only [side, photo]
  field_simp
  simp only [den]
  ring

theorem photo_keeps (hc : 0 < c) : Keeps (photo A B c) {X | 0 < den A B c X} := by
  constructor
  · intro P hP Q hQ h
    simp only [Set.mem_ofPred_eq] at hP hQ
    simp only [photo, Prod.mk.injEq, add_right_inj] at h
    obtain ⟨h1, h2⟩ := h
    rw [div_eq_div_iff hP.ne' hQ.ne'] at h1 h2
    have e1 : (P.1 - A.1) * den A B c Q = (Q.1 - A.1) * den A B c P :=
      mul_left_cancel₀ hc.ne' (by linear_combination h1)
    have e2 : (P.2 - A.2) * den A B c Q = (Q.2 - A.2) * den A B c P :=
      mul_left_cancel₀ hc.ne' (by linear_combination h2)
    have e3 : den A B c Q = den A B c P := by
      have h3 : den A B c P * den A B c Q - den A B c Q = den A B c Q * den A B c P - den A B c P := by
        generalize hq : den A B c Q = q at *
        generalize hp : den A B c P = p at *
        rw [den] at hp hq
        rw [show p * q - q = (p - 1) * q by ring, show q * p - p = (q - 1) * p by ring, ← hp, ← hq] at *
        linear_combination (c - 1) * ((B.1 - A.1) ^ 2 + (B.2 - A.2) ^ 2)⁻¹ *
          ((B.1 - A.1) * e1 + (B.2 - A.2) * e2)
      linarith
    rw [e3] at e1 e2
    have e1 := mul_right_cancel₀ hP.ne' e1
    have e2 := mul_right_cancel₀ hP.ne' e2
    ext <;> linarith
  · intro P hP Q hQ R hR
    simp only [Set.mem_ofPred_eq] at hP hQ hR
    have : c ^ 2 / (den A B c P * den A B c Q * den A B c R) ≠ 0 := by positivity
    simp [On, side_photo hP.ne' hQ.ne' hR.ne', this]

/-- Finitely many points can all be seen on a photograph that moves the middle. -/
theorem exists_photo (A B : Pt) (l : List Pt) : ∃ c, 1 < c ∧ ∀ X ∈ l, 0 < den A B c X := by
  suffices h : ∃ K : ℝ, 0 ≤ K ∧ ∀ X ∈ l, -K ≤ ((X.1 - A.1) * (B.1 - A.1) + (X.2 - A.2) *
      (B.2 - A.2)) * ((B.1 - A.1) ^ 2 + (B.2 - A.2) ^ 2)⁻¹ by
    obtain ⟨K, hK, h⟩ := h
    have h1 : (K + 1) * (K + 1)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    have h2 : 0 < (K + 1)⁻¹ := by positivity
    refine ⟨1 + (K + 1)⁻¹, by linarith, fun X hX => ?_⟩
    have := h X hX
    rw [den]
    nlinarith
  induction l with
  | nil => exact ⟨0, le_rfl, by simp⟩
  | cons Y l ih =>
    obtain ⟨K, hK, h⟩ := ih
    refine ⟨K + |((Y.1 - A.1) * (B.1 - A.1) + (Y.2 - A.2) * (B.2 - A.2)) *
      ((B.1 - A.1) ^ 2 + (B.2 - A.2) ^ 2)⁻¹|, by positivity, ?_⟩
    intro X hX
    rcases List.mem_cons.1 hX with rfl | hX
    · linarith [neg_abs_le (((X.1 - A.1) * (B.1 - A.1) + (X.2 - A.2) * (B.2 - A.2)) *
        ((B.1 - A.1) ^ 2 + (B.2 - A.2) ^ 2)⁻¹)]
    · linarith [h X hX, abs_nonneg (((Y.1 - A.1) * (B.1 - A.1) + (Y.2 - A.2) * (B.2 - A.2)) *
        ((B.1 - A.1) ^ 2 + (B.2 - A.2) ^ 2)⁻¹)]

end photo

/-! ### From a parallelogram -/

/-- `A B C D` is a parallelogram whose corners are not on one line. -/
def IsParallelogram (A B C D : Pt) : Prop := ¬ On (A, B) D ∧ C - B = D - A

/-- What the figure must fulfil that finds three points of the line `PQ` in equal steps. -/
def StripFig (A B C D O X Y E F E' F' : Pt) : Prop :=
  A ≠ C ∧ B ≠ D ∧ Meets (A, C) (B, D) O ∧ X ≠ Y ∧ Meets (X, Y) (A, B) E ∧ Meets (X, Y) (C, D) F ∧
    E ≠ O ∧ F ≠ O ∧ Meets (E, O) (C, D) E' ∧ Meets (F, O) (A, B) F' ∧ E' ≠ F'

/-- The rest of this figure. -/
def CutFig (P Q O X Y E' F' N U M V : Pt) : Prop :=
  O ≠ N ∧ P ≠ Q ∧ Meets (P, Q) (X, Y) U ∧ Meets (P, Q) (O, N) M ∧ Meets (P, Q) (E', F') V

theorem on_trans {k : Line} (hk : k.1 ≠ k.2) {P Q R : Pt} (hP : On k P) (hQ : On k Q)
    (hR : On k R) : On (P, Q) R := by
  obtain ⟨C, hC⟩ := exists_off hk
  obtain ⟨A, B⟩ := k
  obtain ⟨O, u, v, e, rfl, rfl, -⟩ := frame hC
  obtain ⟨⟨a, b⟩, rfl⟩ := aff_surj (O := O) e P
  obtain ⟨⟨a', b'⟩, rfl⟩ := aff_surj (O := O) e Q
  obtain ⟨⟨a'', b''⟩, rfl⟩ := aff_surj (O := O) e R
  rw [on_aff e] at *
  simp only [On, side, sub_zero, one_mul, zero_mul, sub_self] at *
  subst hP hQ hR
  ring

/-- Two lines with different directions meet in exactly one point. -/
theorem exists_meets {k l : Line} (h : ¬ Parallel k l) : ∃ R, Meets k l R := by
  have hk : k.1 ≠ k.2 := fun e => h (by simp [Parallel, e])
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := k
  obtain ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ := l
  have hD : (c - a) * (d' - b') - (d - b) * (c' - a') ≠ 0 := fun e => h (sub_eq_zero.1 e)
  obtain ⟨i, hi⟩ : ∃ i, ((c - a) * (d' - b') - (d - b) * (c' - a')) * i = 1 :=
    ⟨_, mul_inv_cancel₀ hD⟩
  have hs : ∃ s, s = ((a' - a) * (d' - b') - (b' - b) * (c' - a')) * i := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ := hs
  refine ⟨(a + s * (c - a), b + s * (d - b)), (meets_iff hk _).2 ⟨?_, ?_, ?_⟩⟩
  · simp only [On, side]; ring
  · simp only [On, side, hs]
    linear_combination -((a' - a) * (d' - b') - (b' - b) * (c' - a')) * hi
  · rintro ⟨h1, h2⟩
    simp only [On, side] at h1 h2
    exact hD (by linear_combination h1 - h2)

theorem square {A B C D : Pt} (h : IsParallelogram A B C D) : ∃ O u v : Pt,
    u.1 * v.2 - u.2 * v.1 ≠ 0 ∧ A = aff O u v (0, 0) ∧ B = aff O u v (1, 0) ∧
      C = aff O u v (1, 1) ∧ D = aff O u v (0, 1) := by
  obtain ⟨O, u, v, e, rfl, rfl, rfl⟩ := frame h.1
  refine ⟨O, u, v, e, rfl, rfl, ?_, rfl⟩
  rw [sub_eq_iff_eq_add.1 h.2]
  ext <;> simp [aff] <;> ring

theorem strip_sound {A B C D P Q O X Y E F E' F' U M V : Pt} (h : IsParallelogram A B C D)
    (h1 : StripFig A B C D O X Y E F E' F') (hE : E ≠ F')
    (h2 : CutFig P Q O X Y E' F' (midpoint ℝ E F') U M V) :
    M = midpoint ℝ U V ∧ U ≠ V ∧ On (P, Q) U ∧ On (P, Q) V := by
  obtain ⟨o, u, v, e, rfl, rfl, rfl, rfl⟩ := square h
  obtain ⟨-, -, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5⟩ := h2
  have c0 := ((b3 _).2 rfl).1
  have c1 := ((b4 _).2 rfl).1
  have c2 := ((b5 _).2 rfl).1
  have c3 := on_trans b2 c0 c2 c1
  have c4 := on_trans a2 ((a3 _).2 rfl).1 ((a4 _).2 rfl).1 ((b3 _).2 rfl).2
  have c5 := ((b4 _).2 rfl).2
  have c6 := ((b5 _).2 rfl).2
  suffices hm : M = midpoint ℝ U V ∧ U ≠ V from ⟨hm.1, hm.2, c0, c2⟩
  have d1 := (a1 _).2 rfl
  have d2 := ((a3 _).2 rfl).2
  have d3 := ((a4 _).2 rfl).2
  have d4 := (a7 _).2 rfl
  have d5 := (a8 _).2 rfl
  clear a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 b3 b4 b5 c0 c1 c2 h
  obtain ⟨⟨o1, o2⟩, rfl⟩ := aff_surj (O := o) e O
  obtain ⟨⟨e1, e2⟩, rfl⟩ := aff_surj (O := o) e E
  obtain ⟨⟨f1, f2⟩, rfl⟩ := aff_surj (O := o) e F
  obtain ⟨⟨e1', e2'⟩, rfl⟩ := aff_surj (O := o) e E'
  obtain ⟨⟨f1', f2'⟩, rfl⟩ := aff_surj (O := o) e F'
  obtain ⟨⟨u1, u2⟩, rfl⟩ := aff_surj (O := o) e U
  obtain ⟨⟨m1, m2⟩, rfl⟩ := aff_surj (O := o) e M
  obtain ⟨⟨v1, v2⟩, rfl⟩ := aff_surj (O := o) e V
  simp only [mid_aff, ne_eq, aff_inj e, on_aff e] at *
  simp only [On, side, mid_eq] at *
  obtain ⟨d1, d1'⟩ := d1
  obtain ⟨d4, d4'⟩ := d4
  obtain ⟨d5, d5'⟩ := d5
  obtain rfl : o1 = 1 / 2 := by linarith
  obtain rfl : o2 = 1 / 2 := by linarith
  obtain rfl : e2 = 0 := by linarith
  obtain rfl : f2 = 1 := by linarith
  obtain rfl : e2' = 1 := by linarith
  obtain rfl : f2' = 0 := by linarith
  obtain rfl : e1' = 1 - e1 := by linarith
  obtain rfl : f1' = 1 - f1 := by linarith
  have hne : 1 - f1 - e1 ≠ 0 := fun h => hE (by rw [show e1 = 1 - f1 by linarith])
  have hU : u1 - (f1 - e1) * u2 = e1 := by linear_combination -c4
  have hV : v1 - (f1 - e1) * v2 = 1 - f1 := by linear_combination c6
  have hM : 2 * (m1 - (f1 - e1) * m2) = e1 + 1 - f1 := by linear_combination 4 * c5
  have h2 : 2 * m2 - u2 - v2 = 0 := by
    apply mul_left_cancel₀ hne
    linear_combination 2 * c3 - (2 * m2 - u2 - v2) * (hV - hU) + (v2 - u2) * (hM - hU - hV)
  constructor
  · ext <;> simp only
    · linear_combination (1 / 2) * (hM - hU - hV) + (f1 - e1) / 2 * h2
    · linarith
  · rintro h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact hne (by linarith)

theorem strip_exists {A B C D P Q : Pt} (h : IsParallelogram A B C D) (hPQ : P ≠ Q) :
    ∃ O X Y E F E' F' U M V, StripFig A B C D O X Y E F E' F' ∧ E ≠ F' ∧
      CutFig P Q O X Y E' F' (midpoint ℝ E F') U M V := by
  obtain ⟨o, u, v, e, rfl, rfl, rfl, rfl⟩ := square h
  obtain ⟨⟨p, p'⟩, rfl⟩ := aff_surj (O := o) e P
  obtain ⟨⟨q, q'⟩, rfl⟩ := aff_surj (O := o) e Q
  rw [ne_eq, aff_inj e] at hPQ
  obtain ⟨f, hf1, hf⟩ : ∃ f : ℝ, 1 - f ≠ 0 ∧ q - p - f * (q' - p') ≠ 0 := by
    by_cases h0 : q - p = 0
    · refine ⟨2, by norm_num, fun h2 => hPQ ?_⟩
      ext <;> simp only <;> linarith
    · exact ⟨0, by norm_num, by simpa using h0⟩
  obtain ⟨U, hU⟩ : ∃ R, Meets ((p, p'), (q, q')) ((0, 0), (f, 1)) R :=
    exists_meets fun h => hf (by simp only [Parallel] at h; linear_combination h)
  obtain ⟨M, hM⟩ : ∃ R, Meets ((p, p'), (q, q')) ((1 / 2, 1 / 2), ((1 - f) / 2, 0)) R :=
    exists_meets fun h => hf (by simp only [Parallel] at h; linear_combination -2 * h)
  obtain ⟨V, hV⟩ : ∃ R, Meets ((p, p'), (q, q')) ((1, 1), (1 - f, 0)) R :=
    exists_meets fun h => hf (by simp only [Parallel] at h; linear_combination -h)
  refine ⟨aff o u v (1 / 2, 1 / 2), aff o u v (0, 0), aff o u v (f, 1), aff o u v (0, 0),
    aff o u v (f, 1), aff o u v (1, 1), aff o u v (1 - f, 0), aff o u v U, aff o u v M,
    aff o u v V, ?_⟩
  have hmid : midpoint ℝ ((0 : ℝ), (0 : ℝ)) (1 - f, 0) = ((1 - f) / 2, 0) := by simp [mid_eq]
  simp only [StripFig, CutFig, meets_aff e, ne_eq, aff_inj e, mid_aff, hmid]
  refine ⟨⟨by simp, by simp, ?_, by simp, ?_, ?_, by simp, ?_, ?_, ?_, by simp⟩,
    ?_, by simp, hPQ, hU, hM, hV⟩
  · rw [meets_iff (by simp)]; norm_num [On, side]
  · rw [meets_iff (by simp)]; norm_num [On, side]
  · rw [meets_iff (by simp)]; norm_num [On, side]
  · intro h; have := (Prod.mk.inj h).2; norm_num at this
  · rw [meets_iff (by simp)]; norm_num [On, side]
  · rw [meets_iff (by intro h; have := (Prod.mk.inj h).2; norm_num at this)]
    refine ⟨?_, ?_, ?_⟩ <;> simp only [On, side]
    · ring
    · ring
    · norm_num
  · intro h; exact hf1 (Prod.mk.inj h).1.symm

/-- The sheet with a parallelogram, its four sides and three more marked points. -/
def sheet (A B C D P Q Z : Pt) : Sheet :=
  ⟨[A, B, C, D, P, Q, Z], [(A, B), (B, C), (C, D), (D, A)]⟩

/-- The steps that find three points of the line `PQ` in equal steps. The diagonals of the
parallelogram meet in `O`. Join two free points `X` and `Y`. The line `XY` meets the lines `AB` and
`CD` in `E` and `F`. The lines `EO` and `FO` meet the lines `CD` and `AB` in `E'` and `F'`, so that
the line `E'F'` is parallel to `XY`. Halve the segment `EF'` with the help of its parallel `CD`, and
join `O` with the middle. This line is parallel to `XY` and `E'F'` and lies in the middle between them.
The three parallels cut the line `PQ` in equal steps. -/
def strip : List Step :=
  [.join 0 2, .join 1 3, .meet 4 5, .free, .free, .join 8 9, .meet 6 0, .meet 6 2, .join 10 7,
    .join 11 7, .meet 7 2, .meet 8 0, .join 12 13] ++ (half 10 13 2 14 10 ++
  [.join 7 18, .join 4 5, .meet 17 6, .meet 17 16, .meet 17 9])

/-- The parallel to the line `PQ` through `Z`: find three points of `PQ` in equal steps, and then use the
construction with the marked middle. -/
def parallelSteps : List Step := strip ++ par 19 21 20 6 22 18

/-- The middle of `P` and `Q`: take a free point `Z`, draw the parallel through it, and then use the
construction with the parallel. -/
def middleSteps : List Step := .free :: (parallelSteps ++ half 4 5 23 25 24)

theorem run_strip {A B C D P Q Z : Pt} {t : Sheet} :
    Run strip (sheet A B C D P Q Z) t ↔ ∃ O X Y E F E' F' : Pt,
      StripFig A B C D O X Y E F E' F' ∧
      ∃ P₁ D₁ C₁ Q₁ N, HalfFig E F' (C, D) P₁ D₁ C₁ Q₁ N ∧ ∃ U M V, CutFig P Q O X Y E' F' N U M V ∧
      t = ⟨[A, B, C, D, P, Q, Z, O, X, Y, E, F, E', F', P₁, D₁, C₁, Q₁, N, U, M, V],
        [(A, B), (B, C), (C, D), (D, A), (A, C), (B, D), (X, Y), (E, O), (F, O), (E', F'),
          (E, P₁), (F', P₁), (E, C₁), (F', D₁), (P₁, Q₁), (E, F'), (O, N), (P, Q)]⟩ := by
  rw [strip, sheet]
  simp only [List.cons_append, List.nil_append]
  rw [run_join (P := A) (Q := C) (by look) (by look), run_join (P := B) (Q := D) (by look) (by look),
    run_meet (k := (A, C)) (l := (B, D)) (by look) (by look)]
  simp only [StripFig, and_assoc, exists_and_left]
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun O => ?_
  refine and_congr_right fun _ => ?_
  rw [run_free]
  refine exists_congr fun X => ?_
  rw [run_free]
  refine exists_congr fun Y => ?_
  rw [run_join (P := X) (Q := Y) (by look) (by look),
    run_meet (k := (X, Y)) (l := (A, B)) (by look) (by look)]
  refine and_congr_right fun _ => exists_congr fun E => and_congr_right fun _ => ?_
  rw [run_meet (k := (X, Y)) (l := (C, D)) (by look) (by look)]
  refine exists_congr fun F => and_congr_right fun _ => ?_
  rw [run_join (P := E) (Q := O) (by look) (by look), run_join (P := F) (Q := O) (by look) (by look),
    run_meet (k := (E, O)) (l := (C, D)) (by look) (by look)]
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun E' => ?_
  refine and_congr_right fun _ => ?_
  rw [run_meet (k := (F, O)) (l := (A, B)) (by look) (by look)]
  refine exists_congr fun F' => and_congr_right fun _ => ?_
  rw [run_join (P := E') (Q := F') (by look) (by look)]
  refine and_congr_right fun _ => ?_
  rw [run_append]
  simp only [run_half (p := [A, B, C, D, P, Q, Z] ++ [O] ++ [X] ++ [Y] ++ [E] ++ [F] ++ [E'] ++ [F'])
    (a := 10) (b := 13) (l := 2) (n := 14) (m := 10)
    (L := [(A, B), (B, C), (C, D), (D, A)] ++ [(A, C)] ++ [(B, D)] ++ [(X, Y)] ++ [(E, O)] ++
      [(F, O)] ++ [(E', F')]) (A := E) (B := F') (k := (C, D)) rfl rfl rfl rfl rfl]
  constructor
  · rintro ⟨r, ⟨P₁, D₁, C₁, Q₁, N, h, rfl⟩, h'⟩
    refine ⟨P₁, D₁, C₁, Q₁, N, h, ?_⟩
    rw [run_join (P := O) (Q := N) rfl rfl, run_join (P := P) (Q := Q) rfl rfl,
      run_meet (k := (P, Q)) (l := (X, Y)) rfl rfl] at h'
    obtain ⟨h1, h2, U, h3, h'⟩ := h'
    rw [run_meet (k := (P, Q)) (l := (O, N)) rfl rfl] at h'
    obtain ⟨M, h4, h'⟩ := h'
    rw [run_meet (k := (P, Q)) (l := (E', F')) rfl rfl] at h'
    obtain ⟨V, h5, h'⟩ := h'
    exact ⟨U, M, V, ⟨h1, h2, h3, h4, h5⟩, h'⟩
  · rintro ⟨P₁, D₁, C₁, Q₁, N, h, U, M, V, ⟨h1, h2, h3, h4, h5⟩, rfl⟩
    refine ⟨_, ⟨P₁, D₁, C₁, Q₁, N, h, rfl⟩, ?_⟩
    rw [run_join (P := O) (Q := N) rfl rfl, run_join (P := P) (Q := Q) rfl rfl,
      run_meet (k := (P, Q)) (l := (X, Y)) rfl rfl]
    refine ⟨h1, h2, U, h3, ?_⟩
    rw [run_meet (k := (P, Q)) (l := (O, N)) rfl rfl]
    refine ⟨M, h4, ?_⟩
    rw [run_meet (k := (P, Q)) (l := (E', F')) rfl rfl]
    exact ⟨V, h5, rfl⟩

theorem parallel_run {A B C D P Q Z : Pt} (h : IsParallelogram A B C D) {t : Sheet}
    (ht : Run parallelSteps (sheet A B C D P Q Z) t) : ¬ On (P, Q) Z ∧ P ≠ Q ∧
      ∃ T, Z ≠ T ∧ Parallel (P, Q) (Z, T) ∧ t.pts.length = 25 ∧ t.lines.length = 24 ∧
        t.pts[4]? = some P ∧ t.pts[5]? = some Q ∧ t.lines[23]? = some (Z, T) := by
  rw [parallelSteps, run_append] at ht
  obtain ⟨r, hr, ht⟩ := ht
  obtain ⟨O, X, Y, E, F, E', F', h1, P₁, D₁, C₁, Q₁, N, h2, U, M, V, h3, rfl⟩ := run_strip.1 hr
  have hCD : C ≠ D := by
    rintro rfl
    obtain ⟨o, u, v, e, rfl, rfl, hC, hD⟩ := square h
    rw [hC, aff_inj e] at hD
    simp at hD
  have hp : Parallel (E, F') (C, D) := by
    obtain ⟨o, u, v, e, rfl, rfl, rfl, rfl⟩ := square h
    have e1 := ((h1.2.2.2.2.1 _).2 rfl).2
    have e2 := ((h1.2.2.2.2.2.2.2.2.2.1 _).2 rfl).2
    obtain ⟨⟨a, a'⟩, rfl⟩ := aff_surj (O := o) e E
    obtain ⟨⟨b, b'⟩, rfl⟩ := aff_surj (O := o) e F'
    rw [on_aff e] at e1 e2
    rw [parallel_aff e]
    simp only [On, side] at e1 e2
    simp only [Parallel]
    linear_combination e2 - e1
  have hE : ¬ On (C, D) E := by
    obtain ⟨o, u, v, e, rfl, rfl, rfl, rfl⟩ := square h
    have e1 := ((h1.2.2.2.2.1 _).2 rfl).2
    obtain ⟨⟨a, a'⟩, rfl⟩ := aff_surj (O := o) e E
    rw [on_aff e] at *
    simp only [On, side] at *
    intro h
    have : (1 : ℝ) = 0 := by linear_combination h + e1
    norm_num at this
  obtain rfl := (halfFig_iff hCD hp hE P₁).1 _ _ _ _ h2
  obtain ⟨hM, hUV, hU, hV⟩ := strip_sound h h1 h2.2.2.2.2.2.2.2.2.1 h3
  rw [run_par (a := 19) (b := 21) (c := 20) (x := 6) (n := 22) (m := 18) (A := U) (B := V) (M := M) (X := Z) rfl rfl rfl rfl rfl rfl] at ht
  obtain ⟨R, S, T, h4, rfl⟩ := ht
  have hZT : Z ≠ T := h4.2.2.2.2.2.2.2.2
  rw [hM] at h4
  obtain ⟨h5, h6, -⟩ := parFig_sound hUV h4
  have hPQ : P ≠ Q := h3.2.1
  refine ⟨fun hZ => h5 (on_trans hPQ hU hV hZ), hPQ, T, hZT, ?_, rfl, rfl, rfl, rfl, rfl⟩
  -- the line `PQ` has the direction of `UV`
  have hP : On (U, V) P := on_trans hPQ hU hV (by simp [On, side])
  have hQ : On (U, V) Q := on_trans hPQ hU hV (by simp only [On, side]; ring)
  obtain ⟨W, hW⟩ := exists_off hUV
  obtain ⟨o, u, v, e, rfl, rfl, -⟩ := frame hW
  obtain ⟨⟨a, a'⟩, rfl⟩ := aff_surj (O := o) e P
  obtain ⟨⟨b, b'⟩, rfl⟩ := aff_surj (O := o) e Q
  obtain ⟨⟨c, c'⟩, rfl⟩ := aff_surj (O := o) e Z
  obtain ⟨⟨d, d'⟩, rfl⟩ := aff_surj (O := o) e T
  rw [on_aff e] at hP hQ
  rw [parallel_aff e] at h6 ⊢
  simp only [On, side, Parallel] at *
  linear_combination (b - a) * h6 - (d - c) * (hQ - hP)

theorem parallel_exists {A B C D P Q Z : Pt} (h : IsParallelogram A B C D) (hPQ : P ≠ Q)
    (hZ : ¬ On (P, Q) Z) : ∃ t, Run parallelSteps (sheet A B C D P Q Z) t := by
  obtain ⟨O, X, Y, E, F, E', F', U, M, V, h1, hE, h3⟩ := strip_exists h hPQ
  obtain ⟨hM, hUV, hU, hV⟩ := strip_sound h h1 hE h3
  have hEF : ∃ P₁ D₁ C₁ Q₁, HalfFig E F' (C, D) P₁ D₁ C₁ Q₁ (midpoint ℝ E F') := by
    obtain ⟨o, u, v, e, rfl, rfl, rfl, rfl⟩ := square h
    have e1 := ((h1.2.2.2.2.1 _).2 rfl).2
    have e2 := ((h1.2.2.2.2.2.2.2.2.2.1 _).2 rfl).2
    obtain ⟨⟨a, a'⟩, rfl⟩ := aff_surj (O := o) e E
    obtain ⟨⟨b, b'⟩, rfl⟩ := aff_surj (O := o) e F'
    rw [on_aff e] at e1 e2
    obtain rfl : a' = 0 := by simpa [On, side] using e1
    obtain rfl : b' = 0 := by simpa [On, side] using e2
    have hab : a ≠ b := fun h => hE (by rw [h])
    have key := halfFig_iff (A := aff o u v (a, 0)) (B := aff o u v (b, 0))
      (l := (aff o u v (1, 1), aff o u v (0, 1))) (by simp [aff_inj e])
      (by rw [parallel_aff e]; simp [Parallel]) (by rw [on_aff e]; norm_num [On, side])
      (aff o u v (0, 2))
    obtain ⟨D₁, C₁, Q₁, N, h⟩ := key.2.2 ⟨hE, by
      rw [on_aff e]; simp [On, side, sub_eq_zero, hab.symm], by
      rw [on_aff e]; norm_num [On, side], by
      rw [side_aff, side_aff]
      simp only [side]
      intro h
      have := mul_left_cancel₀ e (b := 4 * (b - a)) (c := b - a) (by linear_combination h)
      exact hab (by linarith)⟩
    have hN := key.1 _ _ _ _ h
    exact ⟨_, D₁, C₁, Q₁, hN ▸ h⟩
  obtain ⟨P₁, D₁, C₁, Q₁, h2⟩ := hEF
  have hZ' : ¬ On (U, V) Z := fun h => by
    have hP : On (U, V) P := on_trans hPQ hU hV (by simp [On, side])
    have hQ : On (U, V) Q := on_trans hPQ hU hV (by simp only [On, side]; ring)
    exact hZ (on_trans hUV hP hQ h)
  have hUZ : U ≠ Z := by rintro rfl; exact hZ' (by simp [On, side])
  obtain ⟨S, T, h4⟩ := parFig_exists (R := aff U (Z - U) (Z - U) (2, 0)) hZ'
    (by simp [On, side, aff]; ring)
    (fun h => hUZ (by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2
      ext <;> linarith))
    (fun h => hUZ (by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2
      ext <;> linarith))
    (fun h => hUZ (by
      rw [mid_eq] at h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2
      ext <;> linarith))
  rw [← hM] at h4
  refine ⟨_, (run_append _ _ _ _).2 ⟨_, run_strip.2
    ⟨O, X, Y, E, F, E', F', h1, P₁, D₁, C₁, Q₁, _, h2, U, M, V, h3, rfl⟩,
    (run_par (a := 19) (b := 21) (c := 20) (x := 6) (n := 22) (m := 18) (A := U) (B := V) (M := M) (X := Z) rfl rfl rfl rfl rfl rfl).2 ⟨_, S, T, h4, rfl⟩⟩⟩

/-! ### The answers -/

/-- Assignment `only-a-ruler`, first part. One instruction, `half 0 1 1 2 2`, finds the middle of every
segment `AB` from every line `UV` that is parallel to `AB` and is not the line `AB` itself. It can
be carried out, and whenever it can be carried out, the last marked point is the middle. The point
`P` that is chosen freely at the beginning may be every point of the sheet that lies neither on one of
the two parallels nor in the middle between them, and no other. In these other cases two of the lines do not
meet in exactly one point, or two points that are to be joined are the same. -/
theorem middle_from_parallel {A B U V : Pt} (hAB : A ≠ B) (hUV : U ≠ V)
    (hp : Parallel (A, B) (U, V)) (hA : ¬ On (U, V) A) :
    Leads (half 0 1 1 2 2) ⟨[A, B], [(A, B), (U, V)]⟩
      (fun t => t.pts[6]? = some (midpoint ℝ A B)) ∧
    ∀ P, (∃ t, Run (half 0 1 1 2 2) ⟨[A, B], [(A, B), (U, V)]⟩ t ∧ t.pts[2]? = some P) ↔
      ¬ On (A, B) P ∧ ¬ On (U, V) P ∧ 2 * side A B P ≠ side A B U := by
  have hr : ∀ t, Run (half 0 1 1 2 2) ⟨[A, B], [(A, B), (U, V)]⟩ t ↔ _ := fun t =>
    run_half (A := A) (B := B) (k := (U, V)) rfl rfl rfl rfl rfl
  have hP : ∀ P, (∃ t, Run (half 0 1 1 2 2) ⟨[A, B], [(A, B), (U, V)]⟩ t ∧ t.pts[2]? = some P) ↔
      ¬ On (A, B) P ∧ ¬ On (U, V) P ∧ 2 * side A B P ≠ side A B U := by
    intro P
    have key := (halfFig_iff (l := (U, V)) hUV hp hA P).2
    simp only [hAB, ne_eq, not_false_eq_true, true_and] at key
    rw [ne_eq, ← key]
    constructor
    · rintro ⟨t, ht, h⟩
      obtain ⟨P', D, C, Q, M, hf, rfl⟩ := (hr t).1 ht
      obtain rfl : P' = P := by simpa using h
      exact ⟨D, C, Q, M, hf⟩
    · rintro ⟨D, C, Q, M, hf⟩
      exact ⟨_, (hr _).2 ⟨P, D, C, Q, M, hf, rfl⟩, rfl⟩
  refine ⟨⟨?_, fun t ht => ?_⟩, hP⟩
  · -- the point that lies as far beyond `U` as the line `AB` lies on this side
    have hs : side A B U ≠ 0 := by
      intro h
      apply hA
      have h1 : On (A, B) V := by
        simp only [On, side, Parallel] at *
        linear_combination h + hp
      exact on_trans (k := (A, B)) hAB h h1 (by simp [On, side])
    have h2 : side A B (aff A (U - A) (U - A) (2, 0)) = 2 * side A B U := by
      simp only [side, aff, Prod.fst_sub, Prod.snd_sub]; ring
    have h3 : On (U, V) (aff A (U - A) (U - A) (2, 0)) ↔ On (U, V) A := by
      simp only [On, side, aff, Prod.fst_sub, Prod.snd_sub]
      constructor <;> intro h <;> linear_combination -h
    obtain ⟨t, ht, -⟩ := (hP (aff A (U - A) (U - A) (2, 0))).2
      ⟨by rw [On, h2]; simpa using hs, h3.not.2 hA, by
        rw [h2]; intro h; exact hs (by linarith)⟩
    exact ⟨t, ht⟩
  · obtain ⟨P, D, C, Q, M, hf, rfl⟩ := (hr t).1 ht
    rw [← (halfFig_iff (l := (U, V)) hUV hp hA P).1 _ _ _ _ hf]
    rfl

/-- Assignment `only-a-ruler`, second part. One instruction, `par 0 1 2 3 4 1`, draws the parallel to
every segment `AB` whose middle is marked through every point `X` outside of its line. It can be
carried out, and whenever it can be carried out, the last line goes through `X` and is parallel to
`AB`. The point `R` that is chosen freely on the line `AX` may be every point of this line but `A`,
`X` and the middle of `A` and `X`. -/
theorem parallel_from_middle {A B X : Pt} (hAB : A ≠ B) (hX : ¬ On (A, B) X) :
    Leads (par 0 1 2 3 4 1) ⟨[A, B, midpoint ℝ A B, X], [(A, B)]⟩
      (fun t => ∃ T, t.lines[6]? = some (X, T) ∧ X ≠ T ∧ Parallel (A, B) (X, T)) ∧
    ∀ R, (∃ t, Run (par 0 1 2 3 4 1) ⟨[A, B, midpoint ℝ A B, X], [(A, B)]⟩ t ∧
        t.pts[4]? = some R) ↔ On (A, X) R ∧ R ≠ A ∧ R ≠ X ∧ R ≠ midpoint ℝ A X := by
  have hr : ∀ t, Run (par 0 1 2 3 4 1) ⟨[A, B, midpoint ℝ A B, X], [(A, B)]⟩ t ↔ _ := fun t =>
    run_par (A := A) (B := B) (M := midpoint ℝ A B) (X := X) rfl rfl rfl rfl rfl rfl
  have hR : ∀ R, (∃ t, Run (par 0 1 2 3 4 1) ⟨[A, B, midpoint ℝ A B, X], [(A, B)]⟩ t ∧
      t.pts[4]? = some R) ↔ On (A, X) R ∧ R ≠ A ∧ R ≠ X ∧ R ≠ midpoint ℝ A X := by
    intro R
    constructor
    · rintro ⟨t, ht, h⟩
      obtain ⟨R', S, T, hf, rfl⟩ := (hr t).1 ht
      obtain rfl : R' = R := by simpa using h
      exact ⟨hf.2.1, (parFig_sound hAB hf).2.2⟩
    · rintro ⟨h1, h2, h3, h4⟩
      obtain ⟨S, T, hf⟩ := parFig_exists hX h1 h2 h3 h4
      exact ⟨_, (hr _).2 ⟨R, S, T, hf, rfl⟩, rfl⟩
  refine ⟨⟨?_, fun t ht => ?_⟩, hR⟩
  · have hAX : A ≠ X := by rintro rfl; exact hX (by simp [On, side])
    obtain ⟨t, ht, -⟩ := (hR (aff A (X - A) (X - A) (2, 0))).2 ⟨by simp [On, side, aff]; ring,
      fun h => hAX (by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2
        ext <;> linarith),
      fun h => hAX (by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2
        ext <;> linarith),
      fun h => hAX (by
        rw [mid_eq] at h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2
        ext <;> linarith)⟩
    exact ⟨t, ht⟩
  · obtain ⟨R, S, T, hf, rfl⟩ := (hr t).1 ht
    exact ⟨T, rfl, hf.2.2.2.2.2.2.2.2, (parFig_sound hAB hf).2.1⟩

/-- Assignment `only-a-ruler`, third part. Only two points `A` and `B` are marked and their line is
drawn. No instruction leads to the middle for certain, for no segment `AB`: whichever steps `ps` and
whichever marked point, number `o`, one takes for the answer. The reason: for each way to carry out
the instruction there is a map `f` that keeps `A` and `B` and moves the middle, such that the images of
all marked points and lines come from carrying out the same instruction on the same segment with other free
points. All marked points keep their places on this side or on that side of the lines through two
marked points. So it does not help if the instruction also says on which side of a line a free point
is to be chosen. -/
theorem no_middle {A B : Pt} (hAB : A ≠ B) (ps : List Step) :
    (∀ t, Run ps ⟨[A, B], [(A, B)]⟩ t → ∃ f : Pt → Pt, f A = A ∧ f B = B ∧
      f (midpoint ℝ A B) ≠ midpoint ℝ A B ∧ Run ps ⟨[A, B], [(A, B)]⟩ (t.map f) ∧
      (∀ P ∈ t.pts, ∀ Q ∈ t.pts, f P = f Q → P = Q) ∧
      ∀ P ∈ t.pts, ∀ Q ∈ t.pts, ∀ R ∈ t.pts, (0 < side (f P) (f Q) (f R) ↔ 0 < side P Q R) ∧
        (side (f P) (f Q) (f R) = 0 ↔ side P Q R = 0)) ∧
    ∀ o : ℕ, ¬ Leads ps ⟨[A, B], [(A, B)]⟩ (fun t => t.pts[o]? = some (midpoint ℝ A B)) := by
  have key : ∀ t, Run ps ⟨[A, B], [(A, B)]⟩ t → ∃ f : Pt → Pt, f A = A ∧ f B = B ∧
      f (midpoint ℝ A B) ≠ midpoint ℝ A B ∧ Run ps ⟨[A, B], [(A, B)]⟩ (t.map f) ∧
      (∀ P ∈ t.pts, ∀ Q ∈ t.pts, f P = f Q → P = Q) ∧
      ∀ P ∈ t.pts, ∀ Q ∈ t.pts, ∀ R ∈ t.pts, (0 < side (f P) (f Q) (f R) ↔ 0 < side P Q R) ∧
        (side (f P) (f Q) (f R) = 0 ↔ side P Q R = 0) := by
    intro t ht
    obtain ⟨c, hc, hden⟩ := exists_photo A B t.pts
    have hc0 : 0 < c := by linarith
    have hA := hden A ((run_sub ht).1 (by simp))
    have hB := hden B ((run_sub ht).1 (by simp))
    refine ⟨photo A B c, photo_left, photo_right hAB hc0, photo_mid hAB hc, ?_,
      fun P hP Q hQ => (photo_keeps hc0).inj P (hden P hP) Q (hden Q hQ), fun P hP Q hQ R hR => ?_⟩
    · have := run_map (photo_keeps hc0) ht (by simpa using ⟨hAB, hA, hB⟩) hden
      simpa [Sheet.map, photo_left, photo_right hAB hc0] using this
    · have hP := hden P hP
      have hQ := hden Q hQ
      have hR := hden R hR
      have h : 0 < c ^ 2 / (den A B c P * den A B c Q * den A B c R) := by positivity
      rw [side_photo hP.ne' hQ.ne' hR.ne']
      exact ⟨mul_pos_iff_of_pos_left h, by simp [h.ne']⟩
  refine ⟨key, ?_⟩
  rintro o ⟨⟨t, ht⟩, h⟩
  obtain ⟨f, -, -, hf, ht', -⟩ := key t ht
  have h1 := h t ht
  have h2 := h _ ht'
  simp only [Sheet.map, List.getElem?_map, h1, Option.map_some, Option.some.injEq] at h2
  exact hf h2

/-- Assignment `only-a-ruler`, fourth part, the two tasks with the answer yes. One instruction finds the
middle of every segment `PQ` from every parallelogram `A B C D` whose sides are drawn. One instruction
draws the parallel to every line `PQ` through every point `Z` outside of it. Both can be carried
out in every such case, and whenever they can be carried out, they are successful. -/
theorem from_parallelogram {A B C D : Pt} (h : IsParallelogram A B C D) {P Q : Pt} (hPQ : P ≠ Q) :
    Leads middleSteps ⟨[A, B, C, D, P, Q], [(A, B), (B, C), (C, D), (D, A)]⟩
      (fun t => t.pts[29]? = some (midpoint ℝ P Q)) ∧
    ∀ Z, ¬ On (P, Q) Z →
      Leads parallelSteps ⟨[A, B, C, D, P, Q, Z], [(A, B), (B, C), (C, D), (D, A)]⟩
        (fun t => ∃ T, t.lines[23]? = some (Z, T) ∧ Z ≠ T ∧ Parallel (P, Q) (Z, T)) := by
  have hoff : ∀ {Z T : Pt}, Z ≠ T → Parallel (P, Q) (Z, T) → ¬ On (P, Q) Z → ¬ On (Z, T) P := by
    intro Z T hZT hp hZ hP
    have h2 : On (P, Q) Z ∨ T = Z := by
      by_contra hcon
      obtain ⟨O, u, v, e, rfl, rfl, rfl⟩ := frame hZ
      obtain ⟨⟨a, b⟩, rfl⟩ := aff_surj (O := O) e T
      rw [parallel_aff e] at hp
      rw [on_aff e] at hP
      simp only [Parallel, On, side] at hp hP
      apply hcon
      right
      rw [aff_inj e]
      ext <;> simp only <;> linarith
    exact h2.elim hZ fun e => hZT e.symm
  refine ⟨⟨?_, ?_⟩, fun Z hZ => ⟨parallel_exists h hPQ hZ, fun t ht => ?_⟩⟩
  · obtain ⟨Z, hZ⟩ := exists_off hPQ
    obtain ⟨r, hr⟩ := parallel_exists h hPQ hZ
    obtain ⟨-, -, T, hZT, hp, hn, hm, h4, h5, hl⟩ := parallel_run h hr
    obtain ⟨p, L⟩ := r
    have hP := hoff hZT hp hZ
    have hs : side P Q Z ≠ 0 := hZ
    have e1 : side P Q (aff P (Z - P) (Z - P) (2, 0)) = 2 * side P Q Z := by
      simp only [side, aff, Prod.fst_sub, Prod.snd_sub]; ring
    have e2 : On (Z, T) (aff P (Z - P) (Z - P) (2, 0)) ↔ On (Z, T) P := by
      simp only [On, side, aff, Prod.fst_sub, Prod.snd_sub]
      constructor <;> intro h <;> linear_combination -h
    obtain ⟨D', C', Q', M', hf⟩ := (halfFig_iff (l := (Z, T)) hZT hp hP
      (aff P (Z - P) (Z - P) (2, 0))).2.2 ⟨hPQ, by rw [On, e1]; simpa using hs, e2.not.2 hP, by
        rw [e1]; intro h; exact hs (by linarith)⟩
    exact ⟨_, Z, (run_append _ _ _ _).2 ⟨⟨p, L⟩, hr,
      (run_half hn hm h4 h5 hl).2 ⟨_, D', C', Q', M', hf, rfl⟩⟩⟩
  · rintro t ⟨Z, ht⟩
    obtain ⟨r, hr, ht⟩ := (run_append _ _ _ _).1 ht
    obtain ⟨hZ, -, T, hZT, hp, hn, hm, h4, h5, hl⟩ := parallel_run h hr
    obtain ⟨p, L⟩ := r
    obtain ⟨P', D', C', Q', M', hf, rfl⟩ := (run_half hn hm h4 h5 hl).1 ht
    rw [← (halfFig_iff (l := (Z, T)) hZT hp (hoff hZT hp hZ) P').1 _ _ _ _ hf]
    simp only at hn
    simp [hn]
  · obtain ⟨-, -, T, hZT, hp, -, -, -, -, hl⟩ := parallel_run h ht
    exact ⟨T, hl, hZT, hp⟩

/-- The lines number `i` and `j` of the sheet `t` go through `Z` and are at a right angle there. -/
def RightAngleAt (Z : Pt) (i j : ℕ) (t : Sheet) : Prop :=
  ∃ k l, t.lines[i]? = some k ∧ t.lines[j]? = some l ∧ On k Z ∧ On l Z ∧
    (k.2.1 - k.1.1) * (l.2.1 - l.1.1) + (k.2.2 - k.1.2) * (l.2.2 - l.1.2) = 0

theorem lines_ne {ps : List Step} {s t : Sheet} (h : Run ps s t) (hs : ∀ l ∈ s.lines, l.1 ≠ l.2) :
    ∀ l ∈ t.lines, l.1 ≠ l.2 := by
  induction ps generalizing s with
  | nil => obtain rfl : t = s := h; exact hs
  | cons a ps ih =>
    cases a with
    | free => obtain ⟨R, h⟩ := h; exact ih h hs
    | freeOn i => obtain ⟨l, R, -, -, h⟩ := h; exact ih h hs
    | join i j => obtain ⟨P, Q, -, -, hPQ, h⟩ := h; exact ih h (by simp; grind)
    | meet i j => obtain ⟨k, l, R, -, -, -, h⟩ := h; exact ih h hs

theorem aff_keeps {O u v : Pt} (e : u.1 * v.2 - u.2 * v.1 ≠ 0) (W : Set Pt) :
    Keeps (aff O u v) W :=
  ⟨fun _ _ _ _ h => (aff_inj e).1 h, fun P _ Q _ R _ => on_aff e P Q R⟩

/-- Assignment `only-a-ruler`, fourth part, the task with the answer no. No instruction draws a right
angle in a marked point `Z` for certain, if all that one knows is that the figure `A B C D` on the
sheet is a parallelogram: if the instruction can be carried out for at least one parallelogram and one
point, then there are a parallelogram and a point for which it can be carried out and gives no right
angle. In fact, whenever it does give a right angle, an affine map leads to such a case. For one given
parallelogram this may be different: if `A B C D` is a square, or any parallelogram with equal sides,
the two diagonals are at a right angle. -/
theorem no_right_angle :
    (∀ (ps : List Step) (i j : ℕ), ∀ A B C D Z t, IsParallelogram A B C D →
      Run ps ⟨[A, B, C, D, Z], [(A, B), (B, C), (C, D), (D, A)]⟩ t → RightAngleAt Z i j t →
      ∃ O u v : Pt, u.1 * v.2 - u.2 * v.1 ≠ 0 ∧
        IsParallelogram (aff O u v A) (aff O u v B) (aff O u v C) (aff O u v D) ∧
        Run ps ⟨[aff O u v A, aff O u v B, aff O u v C, aff O u v D, aff O u v Z],
          [(aff O u v A, aff O u v B), (aff O u v B, aff O u v C), (aff O u v C, aff O u v D),
            (aff O u v D, aff O u v A)]⟩ (t.map (aff O u v)) ∧
        ¬ RightAngleAt (aff O u v Z) i j (t.map (aff O u v))) ∧
    (¬ ∃ (ps : List Step) (i j : ℕ),
      (∃ A B C D Z t, IsParallelogram A B C D ∧
        Run ps ⟨[A, B, C, D, Z], [(A, B), (B, C), (C, D), (D, A)]⟩ t) ∧
      ∀ A B C D Z t, IsParallelogram A B C D →
        Run ps ⟨[A, B, C, D, Z], [(A, B), (B, C), (C, D), (D, A)]⟩ t → RightAngleAt Z i j t) ∧
    (∀ A B C D : Pt, IsParallelogram A B C D →
      (B.1 - A.1) ^ 2 + (B.2 - A.2) ^ 2 = (D.1 - A.1) ^ 2 + (D.2 - A.2) ^ 2 →
      Leads [.join 0 2, .join 1 3, .meet 4 5] ⟨[A, B, C, D], [(A, B), (B, C), (C, D), (D, A)]⟩
        (fun t => ∃ O, t.pts[4]? = some O ∧ RightAngleAt O 4 5 t)) := by
  have key : ∀ (ps : List Step) (i j : ℕ), ∀ A B C D Z t, IsParallelogram A B C D →
      Run ps ⟨[A, B, C, D, Z], [(A, B), (B, C), (C, D), (D, A)]⟩ t → RightAngleAt Z i j t →
      ∃ O u v : Pt, u.1 * v.2 - u.2 * v.1 ≠ 0 ∧
        IsParallelogram (aff O u v A) (aff O u v B) (aff O u v C) (aff O u v D) ∧
        Run ps ⟨[aff O u v A, aff O u v B, aff O u v C, aff O u v D, aff O u v Z],
          [(aff O u v A, aff O u v B), (aff O u v B, aff O u v C), (aff O u v C, aff O u v D),
            (aff O u v D, aff O u v A)]⟩ (t.map (aff O u v)) ∧
        ¬ RightAngleAt (aff O u v Z) i j (t.map (aff O u v)) := by
    rintro ps i j A B C D Z t h ht ⟨k, l, hk, hl, -, -, hkl⟩
    have hs : ∀ l ∈ [(A, B), (B, C), (C, D), (D, A)], l.1 ≠ l.2 := by
      obtain ⟨o, u, v, e, rfl, rfl, rfl, rfl⟩ := square h
      simp [aff_inj e]
    have hne := lines_ne ht hs
    have hk0 := hne k (List.mem_of_getElem? hk)
    have hl0 := hne l (List.mem_of_getElem? hl)
    -- a stretching or a shearing that changes this right angle
    obtain ⟨u, v, e, huv⟩ : ∃ u v : Pt, u.1 * v.2 - u.2 * v.1 ≠ 0 ∧
        (((k.2.1 - k.1.1) * u.1 + (k.2.2 - k.1.2) * v.1) *
          ((l.2.1 - l.1.1) * u.1 + (l.2.2 - l.1.2) * v.1) +
        ((k.2.1 - k.1.1) * u.2 + (k.2.2 - k.1.2) * v.2) *
          ((l.2.1 - l.1.1) * u.2 + (l.2.2 - l.1.2) * v.2)) ≠ 0 := by
      obtain ⟨⟨a, b⟩, ⟨a', b'⟩⟩ := k
      obtain ⟨⟨c, d⟩, ⟨c', d'⟩⟩ := l
      simp only [ne_eq, Prod.mk.injEq] at hk0 hl0 hkl ⊢
      by_cases h0 : (b' - b) * (d' - d) = 0
      · refine ⟨(1, 0), (1, 1), by norm_num, fun h1 => ?_⟩
        have h2 : (a' - a) * (c' - c) = 0 := by linear_combination hkl - h0
        have h3 : (a' - a) * (d' - d) + (b' - b) * (c' - c) = 0 := by
          linear_combination h1 - h2 - 2 * h0
        rcases mul_eq_zero.1 h0 with h4 | h4
        · have h5 : a' - a ≠ 0 := fun h5 => hk0 ⟨by linarith, by linarith⟩
          have h6 := (mul_eq_zero.1 h2).resolve_left h5
          rw [h4, zero_mul, add_zero] at h3
          have h7 := (mul_eq_zero.1 h3).resolve_left h5
          exact hl0 ⟨by linarith, by linarith⟩
        · have h5 : c' - c ≠ 0 := fun h5 => hl0 ⟨by linarith, by linarith⟩
          have h6 := (mul_eq_zero.1 h2).resolve_right h5
          rw [h4, mul_zero, zero_add] at h3
          have h7 := (mul_eq_zero.1 h3).resolve_right h5
          exact hk0 ⟨by linarith, by linarith⟩
      · exact ⟨(1, 0), (0, 2), by norm_num, fun h1 => h0 (by linear_combination (h1 - hkl) / 3)⟩
    refine ⟨0, u, v, e, ⟨(on_aff e _ _ _).not.2 h.1, ?_⟩, ?_, ?_⟩
    · have h1 := congrArg Prod.fst h.2
      have h2 := congrArg Prod.snd h.2
      simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2
      ext <;> simp only [aff, Prod.fst_sub, Prod.snd_sub]
      · linear_combination u.1 * h1 + v.1 * h2
      · linear_combination u.2 * h1 + v.2 * h2
    · exact run_map (aff_keeps (O := 0) e Set.univ) ht
        (fun l hl => ⟨hs l hl, trivial, trivial⟩) fun _ _ => trivial
    · rintro ⟨k', l', hk', hl', -, -, h1⟩
      simp only [Sheet.map, List.getElem?_map, hk, hl, Option.map_some, Option.some.injEq] at hk' hl'
      subst hk' hl'
      apply huv
      simp only [Prod.map, aff] at h1
      linear_combination h1
  refine ⟨key, ?_, ?_⟩
  · rintro ⟨ps, i, j, ⟨A, B, C, D, Z, t, h, ht⟩, hall⟩
    obtain ⟨O, u, v, -, h1, h2, h3⟩ := key ps i j A B C D Z t h ht (hall A B C D Z t h ht)
    exact h3 (hall _ _ _ _ _ _ h1 h2)
  · intro A B C D h hs
    have hr : ∀ t, Run [.join 0 2, .join 1 3, .meet 4 5]
        ⟨[A, B, C, D], [(A, B), (B, C), (C, D), (D, A)]⟩ t ↔ A ≠ C ∧ B ≠ D ∧
          ∃ O, Meets (A, C) (B, D) O ∧ t = ⟨[A, B, C, D, O],
            [(A, B), (B, C), (C, D), (D, A), (A, C), (B, D)]⟩ := by
      intro t
      rw [run_join (P := A) (Q := C) rfl rfl, run_join (P := B) (Q := D) rfl rfl,
        run_meet (k := (A, C)) (l := (B, D)) rfl rfl]
      rfl
    refine ⟨?_, fun t ht => ?_⟩
    · have : A ≠ C ∧ B ≠ D ∧ ∃ O, Meets (A, C) (B, D) O := by
        obtain ⟨o, u, v, e, rfl, rfl, rfl, rfl⟩ := square h
        exact ⟨by simp [aff_inj e], by simp [aff_inj e], exists_meets
          (by rw [parallel_aff e]; norm_num [Parallel])⟩
      obtain ⟨h1, h2, O, h3⟩ := this
      exact ⟨_, (hr _).2 ⟨h1, h2, O, h3, rfl⟩⟩
    · obtain ⟨-, -, O, hO, rfl⟩ := (hr t).1 ht
      refine ⟨O, rfl, (A, C), (B, D), rfl, rfl, ((hO O).2 rfl).1, ((hO O).2 rfl).2, ?_⟩
      have h1 := congrArg Prod.fst h.2
      have h2 := congrArg Prod.snd h.2
      simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2
      simp only
      linear_combination (D.1 - B.1) * h1 + (D.2 - B.2) * h2 - hs

end Arche.Drills.Claims.OnlyARuler
