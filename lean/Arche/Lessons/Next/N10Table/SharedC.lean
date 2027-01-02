import Arche.Lessons.PlaneCurves.Conics

/-!
Lines of the projective plane and linear factors of forms, for `PascalConverse`, `TwoTriangles` and
`TrianglesClose`. A line is given by a coefficient vector `a`, and `Vanishes (lin a) P` says that the
point `P` lies on it.
-/

namespace Arche.Lessons.Next.N10Table.SharedC
open MvPolynomial Matrix
open Arche.Lessons.PlaneCurves
open Basic Forms Lines Rules NinePoints Conics
noncomputable section
variable {k : Type*} [Field k]

/-- The point `P` lies on the line with the coefficients `a`. -/
abbrev On (a : Fin 3 → k) (P : Plane k) : Prop := Vanishes (lin a) P

lemma on_iff {a : Fin 3 → k} {P : Plane k} : On a P ↔ a ⬝ᵥ P.rep = 0 := by
  rw [On, Vanishes, eval_lin]

lemma on_mk {a v : Fin 3 → k} (hv : v ≠ 0) : On a (Projectivization.mk k v hv) ↔ a ⬝ᵥ v = 0 := by
  rw [On, vanishes_mk (lin_homogeneous a), eval_lin]

lemma on_left (P Q : Plane k) : On (side P Q) P := (cross_vanishes P Q).1
lemma on_right (P Q : Plane k) : On (side P Q) Q := (cross_vanishes P Q).2
lemma side_ne {P Q : Plane k} (h : P ≠ Q) : side P Q ≠ 0 := cross_rep_ne_zero h

/-- There is only one line through two different points. -/
lemma same {P Q : Plane k} (h : P ≠ Q) {a b : Fin 3 → k} (hb : b ≠ 0) (aP : On a P) (aQ : On a Q)
    (bP : On b P) (bQ : On b Q) : ∃ c : k, a = c • b := by
  obtain ⟨c, hc⟩ := line_unique h aP aQ
  obtain ⟨d, hd⟩ := line_unique h bP bQ
  have nd : d ≠ 0 := by rintro rfl; exact hb (by rw [hd, zero_smul])
  exact ⟨c * d⁻¹, by rw [hc, hd, smul_smul, inv_mul_cancel_right₀ nd]⟩

lemma On.of_same {P Q R : Plane k} (h : P ≠ Q) {a b : Fin 3 → k} (hb : b ≠ 0) (aP : On a P)
    (aQ : On a Q) (bP : On b P) (bQ : On b Q) (bR : On b R) : On a R := by
  obtain ⟨c, rfl⟩ := same h hb aP aQ bP bQ
  rw [on_iff] at *
  rw [smul_dotProduct, bR, smul_zero]

/-! ### Linear factors -/

/-- A linear form is a prime element. -/
lemma lin_prime {a : Fin 3 → k} (ha : a ≠ 0) {F G : Hom k} (h : lin a ∣ F * G) :
    lin a ∣ F ∨ lin a ∣ G := by
  obtain ⟨M, hM, eM⟩ := exists_line_coordinates ha
  have back {H : Hom k} (h : X 2 ∣ subst M H) : lin a ∣ H := by
    have := map_dvd (subst M⁻¹) h
    rwa [subst_inv hM, ← eM, subst_inv hM] at this
  have := map_dvd (subst M) h
  rw [eM, map_mul] at this
  exact ((MvPolynomial.prime_X (R := k) (i := (2 : Fin 3))).dvd_or_dvd this).imp back back

/-- A form of degree `m` in two variables with `m + 1` zeros is zero. -/
lemma binary (m : ℕ) : ∀ {p : Aff k}, p.IsHomogeneous m → ∀ q : Fin (m + 1) → Fin 2 → k,
    (∀ i, eval (q i) p = 0) → (∀ i j, i ≠ j → eval (q j) (ell (q i)) ≠ 0) →
    (∀ i, q i ≠ 0) → p = 0 := by
  induction m with
  | zero =>
    intro p hp q hq _ _
    have e := totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hp.totalDegree_le)
    have := hq 0
    rw [e, eval_C] at this
    rw [e, this, map_zero]
  | succ m ih =>
    intro p hp q hq ne q0
    by_contra hr
    obtain ⟨r, e⟩ := ell_dvd (q0 0) hp (hq 0)
    have lh : (ell (q 0)).IsHomogeneous 1 := (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)
    obtain ⟨a, b, hab, ha, hb⟩ := aff_factor (e ▸ hp) (e ▸ hr)
    have := ha.inj_right lh (left_ne_zero_of_mul (e ▸ hr))
    obtain rfl : b = m := by omega
    refine right_ne_zero_of_mul (e ▸ hr) (ih hb (fun i => q i.succ) (fun i => ?_)
      (fun i j h => ne _ _ (by simpa using h)) fun i => q0 _)
    have := hq i.succ
    rw [e, map_mul] at this
    exact (mul_eq_zero.1 this).resolve_left (ne 0 _ (Fin.succ_ne_zero i).symm)

/-- A form of degree `m` with `m + 1` zeros on a line is a multiple of the linear form of the line. -/
lemma line_dvd {m : ℕ} {F : Hom k} (hF : F.IsHomogeneous m) {a : Fin 3 → k} (ha : a ≠ 0)
    {P : Fin (m + 1) → Plane k} (inj : Function.Injective P) (h1 : ∀ i, On a (P i))
    (h2 : ∀ i, Vanishes F (P i)) : lin a ∣ F := by
  obtain ⟨M, hM, eM⟩ := exists_line_coordinates ha
  have hM' : IsUnit M⁻¹.det := isUnit_nonsing_inv_det M hM
  have act1 (X : Plane k) : act hM (act hM' X) = X := act_act hM hM' (mul_nonsing_inv _ hM) X
  let R (i) := act hM' (P i)
  have Rinj : Function.Injective R := fun i j h => inj (by
    rw [← act1 (P i), ← act1 (P j)]; exact congrArg (act hM) h)
  have R2 (i) : (R i).rep 2 = 0 := by
    rw [rep_two, ← eM, vanishes_subst hM (lin_homogeneous a), act1]; exact h1 i
  have r0 : res (subst M F) = 0 := by
    refine binary m (res_isHomogeneous (subst_isHomogeneous M hF))
      (fun i => ![(R i).rep 0, (R i).rep 1]) (fun i => ?_) (fun i j h h0 => ?_) (fun i h => ?_)
    · rw [eval_res' _ (R2 i)]
      exact (vanishes_subst hM hF (R i)).2 (by rw [act1]; exact h2 i)
    · apply cross_rep_ne_zero (Rinj.ne h)
      simp only [ell, map_sub, map_mul, eval_C, eval_X, cons_val_zero, cons_val_one] at h0
      ext l; fin_cases l
      · simp [cross_apply, R2]
      · simp [cross_apply, R2]
      · simp [cross_apply]; linear_combination -h0
    · refine (R i).rep_ne_zero ?_
      have h0 := congrFun h 0; have h1 := congrFun h 1
      simp at h0 h1
      ext l; fin_cases l <;> simp [h0, h1, R2]
  have := map_dvd (subst M⁻¹) (z_dvd_iff.2 r0)
  rwa [subst_inv hM, ← eM, subst_inv hM] at this

end
end Arche.Lessons.Next.N10Table.SharedC
