import Arche.Lessons.PlaneCurves.Gradient
import Arche.Lessons.PlaneCurves.Local
import Mathlib.Algebra.MvPolynomial.Funext

/-!
The rules for intersection numbers of forms at a projective point, and the third common point of a
smooth cubic with a line.
-/

namespace Arche.Lessons.PlaneCurves.ThirdPoint

open MvPolynomial Basic Matrix Lines Gradient
open scoped Classical

variable {k : Type*} [Field k]

lemma dehom_subst_ne_zero {F : Hom k} {m : ℕ} (hF : F.IsHomogeneous m) (h0 : F ≠ 0)
    [Infinite k] {M : Matrix (Fin 3) (Fin 3) k} (hM : IsUnit M.det) : dehom (subst M F) ≠ 0 := by
  intro h
  apply h0
  -- the form vanishes at all vectors with last coordinate different from zero, so `z F` is zero
  have hz : (X 2 * subst M F : Hom k) = 0 := by
    apply MvPolynomial.funext
    intro v
    rw [map_mul, eval_X, map_zero]
    by_cases hv : v 2 = 0
    · rw [hv, zero_mul]
    · have e : v = v 2 • up ![v 0 / v 2, v 1 / v 2] := by
        rw [up_eq]; ext i; fin_cases i <;> simp <;> field_simp
      rw [e, (subst_isHomogeneous M hF).eval_smul, ← eval_dehom, h, map_zero, mul_zero, mul_zero]
  have h1 := (mul_eq_zero.1 hz).resolve_left (X_ne_zero _)
  have := congrArg (subst M⁻¹) h1
  rwa [subst_mul, Matrix.mul_nonsing_inv _ hM, subst_one, map_zero] at this

lemma projInt_eq_zero {F G : Hom k} {m n : ℕ} (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n)
    {P : Plane k} : projInt F G P = 0 ↔ ¬ (Vanishes F P ∧ Vanishes G P) := by
  rw [projInt, Local.interNum_eq_zero, vanishes_chart hF (chart_spec P),
    vanishes_chart hG (chart_spec P)]
  tauto

lemma projInt_mul [Infinite k] {F G H : Hom k} {m : ℕ} (hF : F.IsHomogeneous m) (h0 : F ≠ 0)
    (P : Plane k) : projInt F (G * H) P = projInt F G P + projInt F H P := by
  simp only [projInt, map_mul]
  exact Local.interNum_mul (dehom_subst_ne_zero hF h0 (chart_spec P).1) _

lemma projInt_eq_one {F G : Hom k} {m n : ℕ} (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n)
    {P : Plane k} : projInt F G P = 1 ↔
      (Vanishes F P ∧ Vanishes G P) ∧ Indep (grad F P.rep) (grad G P.rep) := by
  rw [projInt, Local.interNum_eq_one, vanishes_chart hF (chart_spec P),
    vanishes_chart hG (chart_spec P), LinearIndependent.pair_iff]
  refine and_congr_right fun h => ?_
  rw [← vanishes_chart hF (chart_spec P), ← vanishes_chart hG (chart_spec P)] at h
  exact indep_chart (chart_spec P) hF hG h.1 h.2

lemma projInt_smul [Infinite k] {F G : Hom k} {m : ℕ} (hF : F.IsHomogeneous m) (h0 : F ≠ 0)
    {c : k} (hc : c ≠ 0) (P : Plane k) : projInt F (C c * G) P = projInt F G P := by
  have : projInt F (C c) P = 0 := by
    rw [projInt_eq_zero hF (isHomogeneous_C _ c)]
    simp [Vanishes, hc]
  rw [projInt_mul hF h0, this, zero_add]

/-- The list `D` contains each point `X` exactly `I_X(F, G)` times. -/
def IsList (F G : Hom k) (D : Multiset (Plane k)) : Prop :=
  ∀ X, projInt F G X = Multiset.count X D

lemma IsList.unique {F G : Hom k} {D E : Multiset (Plane k)} (h : IsList F G D)
    (h' : IsList F G E) : D = E := by
  ext X
  exact_mod_cast (h X).symm.trans (h' X)

lemma IsList.mem_iff {F G : Hom k} {m n : ℕ} (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n)
    {D : Multiset (Plane k)} (h : IsList F G D) {P : Plane k} :
    P ∈ D ↔ Vanishes F P ∧ Vanishes G P := by
  rw [← not_iff_not, ← projInt_eq_zero hF hG, h P, Nat.cast_eq_zero, Multiset.count_eq_zero]

lemma IsList.mul [Infinite k] {F G H : Hom k} {m : ℕ} (hF : F.IsHomogeneous m) (h0 : F ≠ 0)
    {D E : Multiset (Plane k)} (h : IsList F G D) (h' : IsList F H E) :
    IsList F (G * H) (D + E) := by
  intro X
  rw [projInt_mul hF h0, h X, h' X, Multiset.count_add, Nat.cast_add]

/-! ### The line through two points of the curve, and the tangent -/

/-- The coefficients of the line through `P` and `Q`; for `P = Q` those of the tangent at `P`. -/
noncomputable def lineOf (F : Hom k) (P Q : Plane k) : Fin 3 → k :=
  if P = Q then grad F P.rep else P.rep ⨯₃ Q.rep

section cubic
variable [IsAlgClosed k] {F : Hom k} (hF : F.IsHomogeneous 3) (hs : Smooth F)

omit [IsAlgClosed k] in
include hs in
lemma lineOf_ne_zero (P Q : Plane k) : lineOf F P Q ≠ 0 := by
  rw [lineOf]
  split_ifs with h
  · intro hc
    exact P.rep_ne_zero (hs _ fun i => congrFun hc i)
  · exact cross_rep_ne_zero h

omit [IsAlgClosed k] in
include hF in
lemma lineOf_vanishes {P : Plane k} (hP : Vanishes F P) (Q : Plane k) :
    Vanishes (lin (lineOf F P Q)) P ∧ Vanishes (lin (lineOf F P Q)) Q := by
  rw [lineOf]
  split_ifs with h
  · subst h
    have : Vanishes (lin (grad F P.rep)) P := by rw [Vanishes, eval_lin]; exact grad_dot hF hP
    exact ⟨this, this⟩
  · exact cross_vanishes P Q

omit [IsAlgClosed k] in
/-- The tangent meets the curve at least twice in the point of contact. -/
lemma two_le_tangent {P : Plane k} (hP : Vanishes F P)
    (hF : F.IsHomogeneous 3) : 2 ≤ projInt F (lin (grad F P.rep)) P := by
  have hv : Vanishes (lin (grad F P.rep)) P := by rw [Vanishes, eval_lin]; exact grad_dot hF hP
  have h0 : projInt F (lin (grad F P.rep)) P ≠ 0 := by
    rw [Ne, projInt_eq_zero hF (lin_homogeneous _)]; tauto
  have h1 : projInt F (lin (grad F P.rep)) P ≠ 1 := by
    rw [Ne, projInt_eq_one hF (lin_homogeneous _), grad_lin]
    rintro ⟨-, h⟩
    exact one_ne_zero (h 1 (-1) (by simp)).1
  rw [← one_add_one_eq_two]
  exact Order.add_one_le_of_lt (lt_of_le_of_ne (Order.one_le_iff_ne_zero.2 h0) h1.symm)

omit [IsAlgClosed k] in
include hF hs in
/-- A line that meets the curve at least twice in `P` is the tangent. -/
lemma eq_tangent {P : Plane k} {a : Fin 3 → k} (h : 2 ≤ projInt F (lin a) P) :
    ∃ c : k, a = c • grad F P.rep := by
  have h0 : projInt F (lin a) P ≠ 0 := by rintro h0; rw [h0] at h; exact absurd h (by decide)
  have h1 : projInt F (lin a) P ≠ 1 := by rintro h0; rw [h0] at h; exact absurd h (by decide)
  rw [Ne, projInt_eq_zero hF (lin_homogeneous _), not_not] at h0
  rw [Ne, projInt_eq_one hF (lin_homogeneous _), grad_lin, not_and] at h1
  have h2 := h1 h0
  simp only [Indep] at h2
  push Not at h2
  obtain ⟨s, t, e, hst⟩ := h2
  have ht : t ≠ 0 := by
    intro ht
    have hs0 : s ≠ 0 := fun h => hst h ht
    rw [ht, zero_smul, add_zero, smul_eq_zero] at e
    exact P.rep_ne_zero (hs _ fun i => congrFun (e.resolve_left hs0) i)
  refine ⟨-(s / t), ?_⟩
  have := congrArg (t⁻¹ • ·) e
  simp only [smul_add, smul_smul, inv_mul_cancel₀ ht, one_smul, smul_zero] at this
  rw [eq_neg_of_add_eq_zero_right this, neg_smul, div_eq_inv_mul]

omit [IsAlgClosed k] in
include hF hs in
/-- A line whose list of common points with the curve is `P, Q, R` is the line through `P`, `Q`. -/
lemma line_of_list {P Q R : Plane k} {a : Fin 3 → k} (ha : a ≠ 0)
    (h : IsList F (lin a) {P, Q, R}) : ∃ c : k, c ≠ 0 ∧ a = c • lineOf F P Q := by
  have key : ∃ c : k, a = c • lineOf F P Q := by
    rw [lineOf]
    split_ifs with hPQ
    · subst hPQ
      apply eq_tangent hF hs
      rw [h P]
      have : 2 ≤ Multiset.count P {P, P, R} := by
        simp only [Multiset.insert_eq_cons, Multiset.count_cons_self]; omega
      exact_mod_cast this
    · have hP := (h.mem_iff hF (lin_homogeneous a) (P := P)).1 (by simp)
      have hQ := (h.mem_iff hF (lin_homogeneous a) (P := Q)).1 (by simp)
      exact line_unique hPQ hP.2 hQ.2
  obtain ⟨c, hc⟩ := key
  exact ⟨c, by rintro rfl; exact ha (by simpa using hc), hc⟩

include hF hs in
/-- The third point is determined by the first two. -/
lemma third_unique {P Q R R' : Plane k} {a b : Fin 3 → k} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : IsList F (lin a) {P, Q, R}) (h' : IsList F (lin b) {P, Q, R'}) : R = R' := by
  obtain ⟨c, hc, rfl⟩ := line_of_list hF hs ha h
  obtain ⟨d, hd, rfl⟩ := line_of_list hF hs hb h'
  have h0 := smooth_ne_zero hF hs
  have e : IsList F (lin (lineOf F P Q)) {P, Q, R} := fun X => by
    rw [← h X, lin_smul, projInt_smul hF h0 hc]
  have e' : IsList F (lin (lineOf F P Q)) {P, Q, R'} := fun X => by
    rw [← h' X, lin_smul, projInt_smul hF h0 hd]
  simpa using e.unique e'

omit [IsAlgClosed k] in
/-- If a line has three common points with the curve, counted with multiplicity, the first two of
them may be any two points of the curve. -/
lemma third_of_list {P Q : Plane k} (hF : F.IsHomogeneous 3) (hP : Vanishes F P)
    (hQ : Vanishes F Q) {D : Multiset (Plane k)} (hD : IsList F (lin (lineOf F P Q)) D)
    (h3 : D.card = 3) : ∃ R, D = {P, Q, R} := by
  obtain ⟨v1, v2⟩ := lineOf_vanishes hF hP Q
  have hle : ({P, Q} : Multiset (Plane k)) ≤ D := by
    by_cases h : P = Q
    · subst h
      have h2 := two_le_tangent hP hF
      have : 2 ≤ Multiset.count P D := by
        have h' := hD P
        rw [lineOf, ite_eq_left rfl] at h'
        rw [h'] at h2
        exact_mod_cast h2
      exact Multiset.le_count_iff_replicate_le.1 this
    · have h1 := (hD.mem_iff hF (lin_homogeneous _)).2 ⟨hP, v1⟩
      have h2 := (hD.mem_iff hF (lin_homogeneous _)).2 ⟨hQ, v2⟩
      exact (Multiset.le_iff_subset (by simpa using h)).2 (by
        intro X hX
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hX
        rcases hX with rfl | rfl <;> assumption)
  obtain ⟨E, rfl⟩ := Multiset.le_iff_exists_add.1 hle
  have : E.card = 1 := by
    simp only [Multiset.card_add, Multiset.insert_eq_cons, Multiset.card_cons,
      Multiset.card_singleton] at h3
    omega
  obtain ⟨R, rfl⟩ := Multiset.card_eq_one.1 this
  exact ⟨R, rfl⟩

end cubic

end Arche.Lessons.PlaneCurves.ThirdPoint
