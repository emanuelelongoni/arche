import Arche.Lessons.PlaneCurves.Conics
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
x.geo.plane-curves.three-conics.solution: three conics through two common points have three common
chords through one point; for circles this is the theorem on the three common chords.
-/

namespace Arche.Lessons.PlaneCurves.ThreeConics
open MvPolynomial Basic Forms Lines Matrix Rules NinePoints Conics
noncomputable section
variable {k : Type*} [Field k]

lemma not_dvd {Q : Hom k} (hQ : Q.IsHomogeneous 2) (irr : Irreducible Q) {a : Fin 3 → k} :
    ¬ lin a ∣ Q := by
  intro h
  obtain ⟨L, M, hL, hM, rfl⟩ := lin_dvd_factor hQ irr.ne_zero h
  rcases irr.isUnit_or_isUnit rfl with h | h
  · exact not_isUnit_of_form hL le_rfl h
  · exact not_isUnit_of_form hM le_rfl h

/-- The solution. The common points of two of the conics are `A`, `B` and `Pᵢ`, `Pᵢ'`. -/
theorem threeConics [IsAlgClosed k] {C1 C2 C3 : Hom k} (h1 : C1.IsHomogeneous 2)
    (h2 : C2.IsHomogeneous 2) (h3 : C3.IsHomogeneous 2) (i1 : Irreducible C1)
    (i2 : Irreducible C2) (i3 : Irreducible C3) {A B P1 P1' P2 P2' P3 P3' : Plane k}
    (c23 : ∀ X, Vanishes C2 X ∧ Vanishes C3 X ↔ X = A ∨ X = B ∨ X = P1 ∨ X = P1')
    (c31 : ∀ X, Vanishes C3 X ∧ Vanishes C1 X ↔ X = A ∨ X = B ∨ X = P2 ∨ X = P2')
    (c12 : ∀ X, Vanishes C1 X ∧ Vanishes C2 X ↔ X = A ∨ X = B ∨ X = P3 ∨ X = P3')
    (dis : [A, B, P1, P1', P2, P2', P3, P3'].Nodup) :
    ∃ X, Vanishes (lin (side P1 P1')) X ∧ Vanishes (lin (side P2 P2')) X ∧
      Vanishes (lin (side P3 P3')) X := by
  have hA := (c23 A).2 (by simp)
  have hA' := (c31 A).2 (by simp)
  have hB := (c23 B).2 (by simp)
  have hB' := (c31 B).2 (by simp)
  have p1 := (c23 P1).2 (by simp)
  have p1' := (c23 P1').2 (by simp)
  have p2 := (c31 P2).2 (by simp)
  have p2' := (c31 P2').2 (by simp)
  have p3 := (c12 P3).2 (by simp)
  have p3' := (c12 P3').2 (by simp)
  have dis' := dis
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, not_false_eq_true,
    List.nodup_nil, and_true] at dis'
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, ⟨b2, b3, b4, b5, b6, b7⟩, ⟨n1, d2, d3, d4, d5⟩,
    ⟨e2, e3, e4, e5⟩, ⟨n2, f4, f5⟩, ⟨g4, g5⟩, n3⟩ := dis'
  have l1 := cross_vanishes P1 P1'
  have l2 := cross_vanishes P2 P2'
  have s1 : side P1 P1' ≠ 0 := cross_rep_ne_zero n1
  have s2 : side P2 P2' ≠ 0 := cross_rep_ne_zero n2
  -- the points of the chords on the conics
  have on12 {X} (h : Vanishes (lin (side P1 P1')) X) (h' : Vanishes C2 X) : X = P1 ∨ X = P1' :=
    two_points h2 s1 (not_dvd h2 i2) n1 ⟨l1.1, p1.1⟩ ⟨l1.2, p1'.1⟩ h h'
  have on13 {X} (h : Vanishes (lin (side P1 P1')) X) (h' : Vanishes C3 X) : X = P1 ∨ X = P1' :=
    two_points h3 s1 (not_dvd h3 i3) n1 ⟨l1.1, p1.2⟩ ⟨l1.2, p1'.2⟩ h h'
  have on21 {X} (h : Vanishes (lin (side P2 P2')) X) (h' : Vanishes C1 X) : X = P2 ∨ X = P2' :=
    two_points h1 s2 (not_dvd h1 i1) n2 ⟨l2.1, p2.2⟩ ⟨l2.2, p2'.2⟩ h h'
  have on23 {X} (h : Vanishes (lin (side P2 P2')) X) (h' : Vanishes C3 X) : X = P2 ∨ X = P2' :=
    two_points h3 s2 (not_dvd h3 i3) n2 ⟨l2.1, p2.1⟩ ⟨l2.2, p2'.1⟩ h h'
  -- the first two chords are different lines
  have hc : side P1 P1' ⨯₃ side P2 P2' ≠ 0 := by
    intro hc
    rcases on13 (same_line s2 hc l2.1) p2.1 with h | h
    · exact d2 h.symm
    · exact e2 h.symm
  obtain ⟨X, ⟨x1, x2⟩, uX⟩ := exists_meet hc
  -- `X` is not on the third conic, and it is none of the eight points
  have x3 : ¬ Vanishes C3 X := by
    intro h
    rcases on13 x1 h with r | r <;> rcases on23 x2 h with r' | r'
    · exact d2 (r.symm.trans r')
    · exact d3 (r.symm.trans r')
    · exact e2 (r.symm.trans r')
    · exact e3 (r.symm.trans r')
  have xA : A ≠ X := by rintro rfl; exact x3 hA.2
  have xB : B ≠ X := by rintro rfl; exact x3 hB.2
  have xP1 : P1 ≠ X := by rintro rfl; exact x3 p1.2
  have xP1' : P1' ≠ X := by rintro rfl; exact x3 p1'.2
  have xP2 : P2 ≠ X := by rintro rfl; exact x3 p2.1
  have xP2' : P2' ≠ X := by rintro rfl; exact x3 p2'.1
  have xP3 : P3 ≠ X := by
    rintro rfl
    rcases on21 x2 p3.1 with h | h
    · exact f4 h.symm
    · exact g4 h.symm
  have xP3' : P3' ≠ X := by
    rintro rfl
    rcases on21 x2 p3'.1 with h | h
    · exact f5 h.symm
    · exact g5 h.symm
  let P : Fin 9 → Plane k := ![A, B, P1, P1', P2, P2', P3, P3', X]
  have inj : Function.Injective P := by
    have : [A, B, P1, P1', P2, P2', P3, P3', X].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨a1, a2, a3, a4, a5, a6, a7, xA⟩, ⟨b2, b3, b4, b5, b6, b7, xB⟩,
        ⟨n1, d2, d3, d4, d5, xP1⟩, ⟨e2, e3, e4, e5, xP1'⟩, ⟨n2, f4, f5, xP2⟩, ⟨g4, g5, xP2'⟩,
        ⟨n3, xP3⟩, xP3'⟩
    have := List.nodup_iff_injective_get.1 this
    intro i j hij
    refine this ?_
    fin_cases i <;> fin_cases j <;> exact hij
  -- step 1: the nine common points
  have common : ∀ W, Vanishes (C1 * lin (side P1 P1')) W ∧ Vanishes (C2 * lin (side P2 P2')) W ↔
      ∃ i, P i = W := by
    intro W
    simp only [vanishes_mul]
    constructor
    · rintro ⟨h | h, h' | h'⟩
      · rcases (c12 W).1 ⟨h, h'⟩ with rfl | rfl | rfl | rfl
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨6, rfl⟩, ⟨7, rfl⟩]
      · rcases on21 h' h with rfl | rfl
        exacts [⟨4, rfl⟩, ⟨5, rfl⟩]
      · rcases on12 h h' with rfl | rfl
        exacts [⟨2, rfl⟩, ⟨3, rfl⟩]
      · exact ⟨8, (uX W h h').symm⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact ⟨.inl hA'.2, .inl hA.1⟩
      · exact ⟨.inl hB'.2, .inl hB.1⟩
      · exact ⟨.inr l1.1, .inl p1.1⟩
      · exact ⟨.inr l1.2, .inl p1'.1⟩
      · exact ⟨.inl p2.2, .inr l2.1⟩
      · exact ⟨.inl p2'.2, .inr l2.2⟩
      · exact ⟨.inl p3.1, .inl p3.2⟩
      · exact ⟨.inl p3'.1, .inl p3'.2⟩
      · exact ⟨.inr x1, .inr x2⟩
  -- step 2: the third cubic
  have l3 := cross_vanishes P3 P3'
  have := (eight_points (H := C3 * lin (side P3 P3')) (h1.mul (lin_homogeneous _))
    (h2.mul (lin_homogeneous _)) (h3.mul (lin_homogeneous _)) inj common 8 (by
      intro i hi
      rw [vanishes_mul]
      fin_cases i
      · exact .inl hA.2
      · exact .inl hB.2
      · exact .inl p1.2
      · exact .inl p1'.2
      · exact .inl p2.1
      · exact .inl p2'.1
      · exact .inr l3.1
      · exact .inr l3.2
      · exact absurd rfl hi)).2
  exact ⟨X, x1, x2, (vanishes_mul.1 this).resolve_left x3⟩

/-! ### Circles -/

/-- The form of the circle `x² + y² + a x + b y + c = 0`. -/
def circle (a b c : ℂ) : Hom ℂ :=
  X 0 ^ 2 + X 1 ^ 2 + C a * X 0 * X 2 + C b * X 1 * X 2 + C c * X 2 ^ 2

/-- The points `(1 : ± i : 0)`. -/
def circPlus : Plane ℂ := Projectivization.mk ℂ ![1, Complex.I, 0] fun h => one_ne_zero (congrFun h 0)
def circMinus : Plane ℂ := Projectivization.mk ℂ ![1, -Complex.I, 0] fun h => one_ne_zero (congrFun h 0)

lemma circle_homogeneous (a b c : ℂ) : (circle a b c).IsHomogeneous 2 := by
  have x (i : Fin 3) := isHomogeneous_X ℂ i
  have t (a : ℂ) (i : Fin 3) : (C a * X i * X 2 : Hom ℂ).IsHomogeneous 2 :=
    ((x i).C_mul a).mul (x 2)
  exact ((((isHomogeneous_X_pow 0 2).add (isHomogeneous_X_pow 1 2)).add (t a 0)).add (t b 1)).add
    ((isHomogeneous_X_pow 2 2).C_mul c)

/-- Every circle passes through `(1 : i : 0)` and `(1 : -i : 0)`. -/
theorem circular_points (a b c : ℂ) :
    circPlus ≠ circMinus ∧ Vanishes (circle a b c) circPlus ∧ Vanishes (circle a b c) circMinus := by
  refine ⟨fun h => ?_, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 h
    have h0 := congrFun ht 0
    have h1 := congrFun ht 1
    simp at h0 h1
    rw [h0, one_mul] at h1
    exact Complex.I_ne_zero (self_eq_neg.1 h1.symm)
  · rw [circPlus, vanishes_mk (circle_homogeneous a b c)]; simp [circle]
  · rw [circMinus, vanishes_mk (circle_homogeneous a b c)]; simp [circle]

/-- The point `(x, y)` of the plane over `ℂ`. -/
def pt (p : Fin 2 → ℂ) : Plane ℂ := Projectivization.mk ℂ (up p) (up_ne_zero p)

/-- `x` is on the line through `p` and `q`. -/
def OnChord (p q x : Fin 2 → ℂ) : Prop :=
  (q 0 - p 0) * (x 1 - p 1) = (q 1 - p 1) * (x 0 - p 0)

lemma side_pt {p q : Fin 2 → ℂ} {v : Fin 3 → ℂ} {hv : v ≠ 0}
    (h : Vanishes (lin (side (pt p) (pt q))) (Projectivization.mk ℂ v hv)) :
    (q 0 - p 0) * (v 1 - v 2 * p 1) = (q 1 - p 1) * (v 0 - v 2 * p 0) := by
  obtain ⟨s, hs⟩ := Projectivization.exists_smul_eq_mk_rep ℂ (up p) (up_ne_zero p)
  obtain ⟨t, ht⟩ := Projectivization.exists_smul_eq_mk_rep ℂ (up q) (up_ne_zero q)
  rw [vanishes_mk (lin_homogeneous _), eval_lin, side, pt, pt, ← hs, ← ht, Units.smul_def,
    Units.smul_def, LinearMap.map_smul₂, map_smul, smul_dotProduct, smul_dotProduct,
    smul_eq_zero, smul_eq_zero] at h
  have := (h.resolve_left s.ne_zero).resolve_left t.ne_zero
  simp [cross_apply, dotProduct, Fin.sum_univ_three, up_eq] at this
  linear_combination this

/-- The special case of circles: the three common chords meet in one point or are parallel. -/
theorem circles {a b c : Fin 3 → ℂ} (irr : ∀ i, Irreducible (circle (a i) (b i) (c i)))
    {p p' : Fin 3 → Fin 2 → ℂ}
    (meet : ∀ i, ∀ X, Vanishes (circle (a (i + 1)) (b (i + 1)) (c (i + 1))) X ∧
      Vanishes (circle (a (i + 2)) (b (i + 2)) (c (i + 2))) X ↔
        X = circPlus ∨ X = circMinus ∨ X = pt (p i) ∨ X = pt (p' i))
    (dis : [circPlus, circMinus, pt (p 0), pt (p' 0), pt (p 1), pt (p' 1), pt (p 2), pt (p' 2)].Nodup) :
    (∃ x, ∀ i, OnChord (p i) (p' i) x) ∨
      ∃ d : Fin 2 → ℂ, d ≠ 0 ∧ ∀ i, (p' i 0 - p i 0) * d 1 = (p' i 1 - p i 1) * d 0 := by
  obtain ⟨X, h0, h1, h2⟩ := threeConics (circle_homogeneous _ _ _) (circle_homogeneous _ _ _)
    (circle_homogeneous _ _ _) (irr 0) (irr 1) (irr 2) (meet 0) (meet 1) (meet 2) dis
  have all : ∀ i, Vanishes (lin (side (pt (p i)) (pt (p' i)))) X := by
    intro i; fin_cases i
    exacts [h0, h1, h2]
  induction X using Projectivization.ind with
  | h v hv =>
    by_cases h : v 2 = 0
    · refine .inr ⟨![v 0, v 1], fun h' => hv ?_, fun i => ?_⟩
      · have e0 := congrFun h' 0; have e1 := congrFun h' 1
        simp at e0 e1
        ext l; fin_cases l <;> simp [e0, e1, h]
      · have := side_pt (all i)
        simpa [h] using this
    · refine .inl ⟨![v 0 / v 2, v 1 / v 2], fun i => ?_⟩
      have := side_pt (all i)
      simp only [OnChord, cons_val_zero, cons_val_one]
      field_simp
      linear_combination this

end
end Arche.Lessons.PlaneCurves.ThreeConics
