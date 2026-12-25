import Arche.Developments.HalfOfGlass.Claim6

set_option autoImplicit false

/-!
Certificate for the claim `m7` of `dev.geo.projective.moulton.half-of-glass`: the problem "Pappus in
the glass". The words `Col`, `Meet` and `Pappus` are those of `Claim5.lean` and `Claim6.lean`, and
the glass plane `Moulton.Inc` is that of `geo.projective.moulton`.
-/

namespace Arche.Developments.HalfOfGlass.Claim7

open Module Projectivization Claim5 Claim6
open scoped Matrix
open Arche.Lessons.ProjectivePlanes

/-- The usual plane over `F`: the point `(x, y)` lies on the line `(none, c)` if `x = c`, and on the
line `(some m, b)` if `y = b + m x`. Every line has exactly one such name. -/
def Usual {F : Type*} [Field F] (p : F × F) (l : Option F × F) : Prop :=
  match l.1 with
  | none => p.1 = l.2
  | some m => p.2 = l.2 + m * p.1

section Affine
variable {F : Type*} [Field F]

theorem point_ne (p : F × F) : (![p.1, p.2, 1] : Fin 3 → F) ≠ 0 := fun h =>
  one_ne_zero (congrFun h 2)

/-- The point `[x : y : 1]`. -/
def point (p : F × F) : Pt F := mk F _ (point_ne p)

theorem point_inj {p q : F × F} (h : point p = point q) : p = q := by
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' F _ _ _ _).1 h
  have h2 : c = 1 := by simpa using congrFun hc 2
  subst h2
  exact Prod.ext (by simpa using (congrFun hc 0).symm) (by simpa using (congrFun hc 1).symm)

/-- The coefficients of a line of the usual plane. -/
def coeff (l : Option F × F) : Fin 3 → F :=
  match l.1 with
  | none => ![1, 0, -l.2]
  | some m => ![m, -1, l.2]

theorem coeff_ne (l : Option F × F) : coeff l ≠ 0 := by
  obtain ⟨_ | m, b⟩ := l
  · exact fun h => one_ne_zero (congrFun h 0)
  · exact fun h => one_ne_zero (neg_eq_zero.1 (congrFun h 1))

/-- The projective line that belongs to a line of the usual plane. -/
def line (l : Option F × F) : Ln F := ⟨eqn (coeff l), finrank_eqn (coeff_ne l)⟩

theorem on_line (p : F × F) (l : Option F × F) : On (point p) (line l) ↔ Usual p l := by
  refine ((isPt_mk (point_ne p)).on_iff _).trans (mem_eqn.trans ?_)
  obtain ⟨_ | m, b⟩ := l
  · simp [coeff, Usual, dotProduct, Fin.sum_univ_three, add_neg_eq_zero]
  · simp only [coeff, Usual, dotProduct, Fin.sum_univ_three, Matrix.cons_val]
    constructor <;> intro h <;> linear_combination -h

/-- Points of the usual plane on a projective line lie on a line of the usual plane. -/
theorem col_point {p q r : F × F} : Col On (point p) (point q) (point r) ↔ Col Usual p q r := by
  constructor
  · rintro ⟨k, h1, h2, h3⟩
    obtain ⟨u, hu, rfl⟩ := exists_eq_eqn k
    have key : ∀ p, On (point p) (⟨eqn u, finrank_eqn hu⟩ : Ln F) →
        u 0 * p.1 + u 1 * p.2 + u 2 = 0 := by
      intro p h
      have := mem_eqn.1 (((isPt_mk (point_ne p)).on_iff _).1 h)
      simpa [dotProduct, Fin.sum_univ_three] using this
    by_cases h4 : u 1 = 0
    · by_cases h5 : u 0 = 0
      · have h6 := key p h1
        rw [h4, h5] at h6
        refine absurd ?_ hu
        funext i
        fin_cases i
        exacts [h5, h4, by simpa using h6]
      · have h6 : ∀ p, On (point p) (⟨eqn u, finrank_eqn hu⟩ : Ln F) →
            Usual p (none, -u 2 / u 0) := by
          intro p h
          have := key p h
          rw [h4] at this
          change p.1 = -u 2 / u 0
          rw [eq_div_iff h5]
          linear_combination this
        exact ⟨_, h6 p h1, h6 q h2, h6 r h3⟩
    · have h6 : ∀ p, On (point p) (⟨eqn u, finrank_eqn hu⟩ : Ln F) →
          Usual p (some (-u 0 / u 1), -u 2 / u 1) := by
        intro p h
        have := key p h
        change p.2 = -u 2 / u 1 + -u 0 / u 1 * p.1
        field_simp
        linear_combination this
      exact ⟨_, h6 p h1, h6 q h2, h6 r h3⟩
  · rintro ⟨l, h1, h2, h3⟩
    exact ⟨line l, (on_line p l).2 h1, (on_line q l).2 h2, (on_line r l).2 h3⟩

/-- The theorem of Pappus in the usual plane over every field. -/
theorem pappus_usual : Pappus (Usual (F := F)) := by
  intro l m A B C A' B' C' P Q R _ hA hB hC hA' hB' hC' n1 n2 n3 n4 n5 n6 a1 a2 a3 a4 a5 a6 hP hQ hR
  rw [← col_point]
  simp only [Meet, ← col_point] at hP hQ hR
  simp only [← on_line] at hA hB hC hA' hB' hC' a1 a2 a3 a4 a5 a6
  exact pappus_field (line l) (line m) (point A) (point B) (point C) (point A') (point B')
    (point C') (point P) (point Q) (point R) (fun h => a1 (h ▸ hA)) hA hB hC hA' hB' hC'
    (fun h => n1 (point_inj h)) (fun h => n2 (point_inj h)) (fun h => n3 (point_inj h))
    (fun h => n4 (point_inj h)) (fun h => n5 (point_inj h)) (fun h => n6 (point_inj h))
    a1 a2 a3 a4 a5 a6 hP hQ hR

end Affine

/-- The lines `ab` and `cd` have the only common point `x`. -/
theorem meet_unique {X L : Type*} {I : X → L → Prop} (h : Completion.Join I) {a b c d x : X}
    (k k' : L) (hab : a ≠ b) (hcd : c ≠ d) (hk : k ≠ k') (h1 : I a k ∧ I b k ∧ I x k)
    (h2 : I c k' ∧ I d k' ∧ I x k') (y : X) : Meet I a b c d y ↔ y = x := by
  constructor
  · rintro ⟨⟨l, h3, h4, h5⟩, l', h6, h7, h8⟩
    obtain rfl := (h a b hab).unique ⟨h3, h4⟩ ⟨h1.1, h1.2.1⟩
    obtain rfl := (h c d hcd).unique ⟨h6, h7⟩ ⟨h2.1, h2.2.1⟩
    by_contra hy
    exact hk ((h y x hy).unique ⟨h5, h1.2.2⟩ ⟨h8, h2.2.2⟩)
  · rintro rfl
    exact ⟨⟨k, h1⟩, k', h2⟩

/-- Where there is no glass, a glass line and the usual line of the same name have the same points. -/
theorem inc_iff_usual {p : ℝ × ℝ} (h : p.1 ≤ 0) (l : Option ℝ × ℝ) :
    Moulton.Inc p l ↔ Usual p l := by
  obtain ⟨_ | m, b⟩ := l
  · exact Iff.rfl
  · simp [Moulton.Inc, Usual, Moulton.g, h]

/-- The six points satisfy the hypotheses of the theorem of Pappus: three different points on each of
two different lines `l`, `m`, none on both lines. -/
def Hexagon {X L : Type*} (I : X → L → Prop) (l m : L) (A B C A' B' C' : X) : Prop :=
  l ≠ m ∧ (I A l ∧ I B l ∧ I C l) ∧ (I A' m ∧ I B' m ∧ I C' m) ∧
    (A ≠ B ∧ A ≠ C ∧ B ≠ C) ∧ (A' ≠ B' ∧ A' ≠ C' ∧ B' ≠ C') ∧
    (¬ I A m ∧ ¬ I B m ∧ ¬ I C m) ∧ ¬ I A' l ∧ ¬ I B' l ∧ ¬ I C' l

/-- The claim `m7`. -/
theorem certificate :
    -- the theorem of Pappus over a field, in the projective plane and in the usual plane
    (∀ (F : Type*) [Field F], Pappus (On (K := F)) ∧ Pappus (Usual (F := F))) ∧
    -- the figure in the glass plane
    (Hexagon Moulton.Inc (some (-1), -5) (some (-1), 0)
        (-5, 0) (-1, -4) (-3, -2) (-1, 1) (-3, 3) (-2, 2) ∧
      (∀ X, Meet Moulton.Inc (-5, 0) (-3, 3) (-1, 1) (-1, -4) X ↔ X = (-1, 6)) ∧
      (∀ X, Meet Moulton.Inc (-1, -4) (-2, 2) (-3, 3) (-3, -2) X ↔ X = (-3, 8)) ∧
      (∀ X, Meet Moulton.Inc (-3, -2) (-1, 1) (-2, 2) (-5, 0) X ↔ X = (1, 4)) ∧
      -- `P`, `Q`, `R` lie on `x + y = 5`, a line of the usual plane, and on no glass line
      (∀ p : ℝ × ℝ, Usual p (some (-1), 5) ↔ p.1 + p.2 = 5) ∧
      (Usual (-1, 6) (some (-1 : ℝ), 5) ∧ Usual (-3, 8) (some (-1 : ℝ), 5) ∧
        Usual (1, 4) (some (-1 : ℝ), 5)) ∧
      ¬ Col Moulton.Inc (-1, 6) (-3, 8) (1, 4) ∧
      -- the heights of the glass line `PQ`
      ∀ l, Moulton.Inc (-1, 6) l → Moulton.Inc (-3, 8) l →
        ∀ y, (Moulton.Inc (0, y) l ↔ y = 5) ∧ (Moulton.Inc (1, y) l ↔ y = 3)) ∧
    -- three points with `x ≤ 0` lie on a glass line iff they lie on a line of the usual plane
    (∀ p q r : ℝ × ℝ, p.1 ≤ 0 → q.1 ≤ 0 → r.1 ≤ 0 →
      (Col Moulton.Inc p q r ↔ Col Usual p q r)) ∧
    -- the figure moved to the left by `2`: the nine points have `x < 0`, and the figure closes
    (Hexagon Moulton.Inc (some (-1), -7) (some (-1), -2)
        (-7, 0) (-3, -4) (-5, -2) (-3, 1) (-5, 3) (-4, 2) ∧
      (∀ X, Meet Moulton.Inc (-7, 0) (-5, 3) (-3, 1) (-3, -4) X ↔ X = (-3, 6)) ∧
      (∀ X, Meet Moulton.Inc (-3, -4) (-4, 2) (-5, 3) (-5, -2) X ↔ X = (-5, 8)) ∧
      (∀ X, Meet Moulton.Inc (-5, -2) (-3, 1) (-4, 2) (-7, 0) X ↔ X = (-1, 4)) ∧
      (∀ p ∈ ([(-7, 0), (-3, -4), (-5, -2), (-3, 1), (-5, 3), (-4, 2), (-3, 6), (-5, 8), (-1, 4)] :
        List (ℝ × ℝ)), p.1 < 0) ∧
      Col Moulton.Inc (-3, 6) (-5, 8) (-1, 4) ∧
      -- its line `PQ` is bent: it leaves the usual line of the same name inside the glass
      Moulton.Inc (-3, 6) (some (-1), 3) ∧ Moulton.Inc (-5, 8) (some (-1), 3) ∧
      Moulton.Inc (1, 1) (some (-1), 3) ∧ ¬ Usual (1, 1) (some (-1 : ℝ), 3)) := by
  have hj : Completion.Join Moulton.Inc := Moulton.join
  refine ⟨fun F _ => ⟨pappus_field, pappus_usual⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · norm_num [Hexagon, Moulton.Inc, Moulton.g, Moulton.bend]
  · apply meet_unique hj (some (3 / 2), 15 / 2) (none, -1) <;>
      norm_num [Moulton.Inc, Moulton.g, Moulton.bend]
  · apply meet_unique hj (some (-6), -10) (none, -3) <;>
      norm_num [Moulton.Inc, Moulton.g, Moulton.bend]
  · apply meet_unique hj (some (3 / 2), 5 / 2) (some (2 / 3), 10 / 3) <;>
      norm_num [Moulton.Inc, Moulton.g, Moulton.bend]
  · intro p
    change p.2 = 5 + -1 * p.1 ↔ _
    constructor <;> intro h <;> linarith
  · norm_num [Usual]
  · apply not_col hj (l := (some (-1), 5)) <;> norm_num [Moulton.Inc, Moulton.g, Moulton.bend]
  · intro l h1 h2 y
    obtain rfl := (hj (-1, 6) (-3, 8) (by norm_num)).unique ⟨h1, h2⟩
      (y₂ := (some (-1), 5)) (by norm_num [Moulton.Inc, Moulton.g])
    norm_num [Moulton.Inc, Moulton.g, Moulton.bend]
  · intro p q r hp hq hr
    simp only [Col, inc_iff_usual hp, inc_iff_usual hq, inc_iff_usual hr]
  · norm_num [Hexagon, Moulton.Inc, Moulton.g, Moulton.bend]
  · apply meet_unique hj (some (3 / 2), 21 / 2) (none, -3) <;>
      norm_num [Moulton.Inc, Moulton.g, Moulton.bend]
  · apply meet_unique hj (some (-6), -22) (none, -5) <;>
      norm_num [Moulton.Inc, Moulton.g, Moulton.bend]
  · apply meet_unique hj (some (3 / 2), 11 / 2) (some (2 / 3), 14 / 3) <;>
      norm_num [Moulton.Inc, Moulton.g, Moulton.bend]
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · exact ⟨(some (-1), 3), by norm_num [Moulton.Inc, Moulton.g]⟩
  · norm_num [Moulton.Inc, Moulton.g, Moulton.bend, Usual]

end Arche.Developments.HalfOfGlass.Claim7
