import Arche.Lessons.PlaneCurves.NinePoints

/-!
Lines and conics, for geo.projective.pascal.proof-by-cubics and
x.geo.plane-curves.three-conics.solution: the common point of two lines, and the fact that a line
with three points on a conic is a part of it.
-/

namespace Arche.Lessons.PlaneCurves.Conics
open MvPolynomial Basic Forms Lines Matrix Rules NinePoints
noncomputable section
variable {k : Type*} [Field k]

/-- The coefficients of the line through two points. -/
def side (P Q : Plane k) : Fin 3 → k := P.rep ⨯₃ Q.rep

/-- Two different lines have exactly one common point. -/
theorem exists_meet {a b : Fin 3 → k} (h : a ⨯₃ b ≠ 0) : ∃ X : Plane k,
    (Vanishes (lin a) X ∧ Vanishes (lin b) X) ∧
      ∀ Y, Vanishes (lin a) Y → Vanishes (lin b) Y → Y = X := by
  refine ⟨Projectivization.mk k _ h, ⟨?_, ?_⟩, fun Y h1 h2 => ?_⟩
  · rw [vanishes_mk (lin_homogeneous a), eval_lin]; exact dot_self_cross a b
  · rw [vanishes_mk (lin_homogeneous b), eval_lin]; exact dot_cross_self a b
  · rw [Vanishes, eval_lin] at h1 h2
    obtain ⟨c, hc⟩ := parallel (a := Y.rep) h (by
      have := cross_cross_eq_smul_sub_smul' Y.rep a b
      rw [this, dotProduct_comm Y.rep b, h2, h1, zero_smul, zero_smul, sub_zero])
    conv_lhs => rw [← Y.mk_rep]
    rw [Projectivization.mk_eq_mk_iff']
    exact ⟨c, hc.symm⟩

/-- Two proportional lines have the same points. -/
lemma same_line {a b : Fin 3 → k} (hb : b ≠ 0) (h : a ⨯₃ b = 0) {P : Plane k}
    (hP : Vanishes (lin b) P) : Vanishes (lin a) P := by
  obtain ⟨c, rfl⟩ := parallel hb h
  rw [Vanishes, eval_lin] at *
  rw [smul_dotProduct, hP, smul_zero]

lemma aff_factor {p r : Aff k} {m : ℕ} (h : (p * r).IsHomogeneous m) (h0 : p * r ≠ 0) :
    ∃ a b, a + b = m ∧ p.IsHomogeneous a ∧ r.IsHomogeneous b := by
  have hx (q : Aff k) {m : ℕ} (hq : q.IsHomogeneous m) : (Forms.ext q).IsHomogeneous m := by
    have := hq.aeval (![X 0, X 1] : Fin 2 → Hom k) (n := 1) (by
      intro i; fin_cases i <;> exact isHomogeneous_X _ _)
    rwa [one_mul] at this
  have hr {q : Aff k} {m : ℕ} (hq : (Forms.ext q).IsHomogeneous m) : q.IsHomogeneous m := by
    have := res_isHomogeneous hq
    rwa [res_ext] at this
  have h1 := hx _ h
  rw [map_mul] at h1
  obtain ⟨a, b, e, ha, hb⟩ := factor_homogeneous h1 (by
    rw [← map_mul]; intro h; exact h0 (by rw [← res_ext (p * r), h, map_zero]))
  exact ⟨a, b, e, hr ha, hr hb⟩

/-- A line with three points on a conic is a part of the conic. -/
theorem line_dvd_conic {Q : Hom k} (hQ : Q.IsHomogeneous 2) {a : Fin 3 → k} (ha : a ≠ 0)
    {P : Fin 3 → Plane k} (inj : Function.Injective P) (h1 : ∀ i, Vanishes (lin a) (P i))
    (h2 : ∀ i, Vanishes Q (P i)) : lin a ∣ Q := by
  obtain ⟨M, hM, eM⟩ := exists_line_coordinates ha
  have hM' : IsUnit M⁻¹.det := isUnit_nonsing_inv_det M hM
  have act1 (X : Plane k) : act hM (act hM' X) = X := act_act hM hM' (mul_nonsing_inv _ hM) X
  let R (i : Fin 3) := act hM' (P i)
  have Rinj : Function.Injective R := fun i j h => inj (by
    rw [← act1 (P i), ← act1 (P j)]; exact congrArg (act hM) h)
  have R2 (i : Fin 3) : (R i).rep 2 = 0 := by
    rw [rep_two, ← eM, vanishes_subst hM (lin_homogeneous a), act1]; exact h1 i
  let q (i : Fin 3) : Fin 2 → k := ![(R i).rep 0, (R i).rep 1]
  have hQ' := subst_isHomogeneous M hQ
  have zero (i : Fin 3) : eval (q i) (res (subst M Q)) = 0 := by
    rw [eval_res' _ (R2 i)]
    have := (vanishes_subst hM hQ (R i)).2 (by rw [act1]; exact h2 i)
    exact this
  have ne (i j : Fin 3) (h : i ≠ j) : eval (q j) (ell (q i)) ≠ 0 := by
    intro h0
    apply cross_rep_ne_zero (Rinj.ne h)
    simp only [ell, q, map_sub, map_mul, eval_C, eval_X, cons_val_zero, cons_val_one] at h0
    ext l; fin_cases l
    · simp [cross_apply, R2]
    · simp [cross_apply, R2]
    · simp [cross_apply]; linear_combination -h0
  have q0 (i : Fin 3) : q i ≠ 0 := fun h => (R i).rep_ne_zero (by
    have h0 := congrFun h 0; have h1 := congrFun h 1
    simp [q] at h0 h1
    ext l; fin_cases l <;> simp [h0, h1, R2])
  have r0 : res (subst M Q) = 0 := by
    by_contra hr
    obtain ⟨r1, e1⟩ := ell_dvd (q0 0) (res_isHomogeneous hQ') (zero 0)
    have z1 (j : Fin 3) (hj : 0 ≠ j) : eval (q j) r1 = 0 := by
      have := zero j
      rw [e1, map_mul] at this
      exact (mul_eq_zero.1 this).resolve_left (ne 0 j hj)
    have hh := res_isHomogeneous hQ'
    have lh (i : Fin 3) : (ell (q i)).IsHomogeneous 1 :=
      (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)
    obtain ⟨a, b, hab, ha', hb'⟩ := aff_factor (e1 ▸ hh) (e1 ▸ hr)
    have := ha'.inj_right (lh 0) (left_ne_zero_of_mul (e1 ▸ hr))
    have n1 : r1 ≠ 0 := right_ne_zero_of_mul (e1 ▸ hr)
    obtain ⟨r2, e2⟩ := ell_dvd (q0 1) hb' (z1 1 (by decide))
    have z2 : eval (q 2) r2 = 0 := by
      have := z1 2 (by decide)
      rw [e2, map_mul] at this
      exact (mul_eq_zero.1 this).resolve_left (ne 1 2 (by decide))
    obtain ⟨c, d, hcd, hc, hd⟩ := aff_factor (e2 ▸ hb') (e2 ▸ n1)
    have := hc.inj_right (lh 1) (left_ne_zero_of_mul (e2 ▸ n1))
    obtain rfl : d = 0 := by omega
    have e3 := totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hd.totalDegree_le)
    rw [e3, eval_C] at z2
    exact right_ne_zero_of_mul (e2 ▸ n1) (by rw [e3, z2, map_zero])
  have := map_dvd (subst M⁻¹) (z_dvd_iff.2 r0)
  rwa [subst_inv hM, ← eM, subst_inv hM] at this

/-- If a conic does not contain the line, then all its points on the line are among two of them. -/
lemma two_points {Q : Hom k} (hQ : Q.IsHomogeneous 2) {a : Fin 3 → k} (ha : a ≠ 0)
    (nd : ¬ lin a ∣ Q) {A B X : Plane k} (hAB : A ≠ B) (hA : Vanishes (lin a) A ∧ Vanishes Q A)
    (hB : Vanishes (lin a) B ∧ Vanishes Q B) (hX : Vanishes (lin a) X) (hX' : Vanishes Q X) :
    X = A ∨ X = B := by
  by_contra h
  rw [not_or] at h
  refine nd (line_dvd_conic hQ ha (P := ![A, B, X]) ?_ ?_ ?_)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · intro i; fin_cases i
    exacts [hA.1, hB.1, hX]
  · intro i; fin_cases i
    exacts [hA.2, hB.2, hX']

lemma lin_dvd_factor {Q : Hom k} (hQ : Q.IsHomogeneous 2) (h0 : Q ≠ 0) {a : Fin 3 → k}
    (h : lin a ∣ Q) : ∃ L M : Hom k, L.IsHomogeneous 1 ∧ M.IsHomogeneous 1 ∧ Q = L * M := by
  obtain ⟨M, rfl⟩ := h
  obtain ⟨p, q, e, h1, h2⟩ := factor_homogeneous hQ h0
  have := h1.inj_right (lin_homogeneous a) (left_ne_zero_of_mul h0)
  obtain rfl : q = 1 := by omega
  exact ⟨_, _, lin_homogeneous a, h2, rfl⟩

end
end Arche.Lessons.PlaneCurves.Conics
