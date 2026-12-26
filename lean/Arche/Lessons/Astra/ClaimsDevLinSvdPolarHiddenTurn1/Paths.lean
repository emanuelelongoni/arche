import Arche.Lessons.LieGroups.Polar

namespace Arche.Lessons.Astra.ClaimsDevLinSvdPolarHiddenTurn1.Paths

open Matrix Arche.Lessons.LieGroups
open scoped unitInterval
noncomputable section

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
def gl : Set Mat := {A | A.det ≠ 0}

/-- Move the stretching factor linearly to the identity. -/
def shrink (U P : Mat) (t : ℝ) : Mat := U * ((1 - t) • P + t • (1 : Mat))

lemma removeStretch (U P : Mat) (hu : U ∈ gl) (hp : P.PosDef) :
    Continuous (shrink U P) ∧ shrink U P 0 = U * P ∧ shrink U P 1 = U ∧
    ∀ t ∈ I, shrink U P t ∈ gl := by
  refine ⟨by unfold shrink; fun_prop, by simp [shrink], by simp [shrink], ?_⟩
  intro t ht
  have pos : ((1 - t) • P + t • (1 : Mat)).PosDef := by
    rcases lt_or_eq_of_le ht.2 with lt | rfl
    · exact (hp.smul (sub_pos.mpr lt)).add_posSemidef (PosSemidef.one.smul ht.1)
    · simpa using (PosDef.one : (1 : Mat).PosDef)
  change (U * _).det ≠ 0
  rw [det_mul]
  exact mul_ne_zero hu pos.det_pos.ne'

lemma positive (A : Mat) (ha : 0 < A.det) : JoinedIn gl A 1 := by
  have h : IsUnit A := (isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr ha.ne')
  obtain ⟨⟨U, H⟩, he⟩ := (Polar.polarMap ℝ 2).surjective h.unit
  have e : U.val * NormedSpace.exp H.val = A :=
    (Polar.polarMap_val U H).symm.trans (congrArg Units.val he)
  have hp := Polar.exp_posDef H.property
  have hu : U.val.det = 1 := by
    rcases Rotations.det_pm U with hd | hd
    · exact hd
    · rw [← e, det_mul, hd, neg_one_mul] at ha
      exact False.elim ((neg_lt_zero.mpr hp.det_pos).not_ge ha.le)
  obtain ⟨hc, h0, h1, hall⟩ := removeStretch U.val _ (show U.val.det ≠ 0 by rw [hu]; norm_num) hp
  have j : JoinedIn gl A U.val := JoinedIn.ofLine hc.continuousOn (h0.trans e) h1
    (Set.image_subset_iff.mpr (fun {t} ht => hall t ht))
  apply j.trans
  obtain ⟨γ⟩ := Rotations.special U hu
  refine ⟨γ.map continuous_subtypeVal, fun t => ?_⟩
  change (γ t).val.det ≠ 0
  rcases Rotations.det_pm (γ t) with h | h <;> rw [h] <;> norm_num

def reflection : Mat := !![-1, 0; 0, 1]

lemma reflection_det : reflection.det = -1 := by
  simp [reflection, det_fin_two]

lemma negative (A : Mat) (ha : A.det < 0) : JoinedIn gl A reflection := by
  have h2 : reflection * reflection = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [reflection, Matrix.mul_apply, Fin.sum_univ_two]
  have j := positive (A * reflection) (by rw [det_mul, reflection_det, mul_neg_one]; exact neg_pos.mpr ha)
  have c : Continuous (fun X : Mat => X * reflection) := by fun_prop
  have jm := (j.map c.continuousOn).mono (V := gl) (by
    rintro _ ⟨X, hx, rfl⟩
    change (X * reflection).det ≠ 0
    rw [det_mul, reflection_det, mul_neg_one]
    exact neg_ne_zero.mpr hx)
  simpa only [mul_assoc, h2, mul_one, one_mul] using jm

lemma separated (A B : Mat) (ha : 0 < A.det) (hb : B.det < 0) : ¬JoinedIn gl A B := by
  rintro ⟨γ, hγ⟩
  have c : Continuous (fun t => (γ t).det) := γ.continuous.matrix_det
  have a : A.det ∈ Set.range (fun t => (γ t).det) := ⟨0, by simp⟩
  have b : B.det ∈ Set.range (fun t => (γ t).det) := ⟨1, by simp⟩
  obtain ⟨t, ht⟩ := (isPreconnected_range c).Icc_subset b a (show (0 : ℝ) ∈ Set.Icc B.det A.det from ⟨hb.le, ha.le⟩)
  exact hγ t ht

lemma count : Nat.card (ZerothHomotopy gl) = 2 := by
  have ho : 0 < (1 : Mat).det := by simp
  have hr : reflection.det < 0 := by rw [reflection_det]; norm_num
  let e : gl := ⟨1, ho.ne'⟩
  let f : gl := ⟨reflection, hr.ne⟩
  refine Nat.card_eq_two_iff.mpr
    ⟨Quotient.mk _ e, Quotient.mk _ f, fun h => ?_, Set.eq_univ_of_forall ?_⟩
  · have j : Joined e f := Quotient.exact h
    exact separated _ _ ho hr ((joinedIn_iff_joined e.property f.property).mpr j)
  · intro x
    induction x using Quotient.inductionOn with
    | h g =>
      rcases lt_or_gt_of_ne (show g.val.det ≠ 0 from g.property) with h | h
      · exact .inr (Quotient.sound (negative g.val h).joined_subtype)
      · exact .inl (Quotient.sound (positive g.val h).joined_subtype)

theorem m4 :
    (∀ U P : Mat, U ∈ gl → P.PosDef →
      Continuous (shrink U P) ∧ shrink U P 0 = U * P ∧ shrink U P 1 = U ∧
      ∀ t ∈ I, shrink U P t ∈ gl) ∧
    (∀ A : Mat, 0 < A.det → JoinedIn gl A 1) ∧
    (∀ A B : Mat, 0 < A.det → B.det < 0 → ¬JoinedIn gl A B) ∧
    reflection.det = -1 ∧ (∀ A : Mat, A.det < 0 → JoinedIn gl A reflection) ∧
    Nat.card (ZerothHomotopy gl) = 2 :=
  ⟨removeStretch, positive, separated, reflection_det, negative, count⟩

end
end Arche.Lessons.Astra.ClaimsDevLinSvdPolarHiddenTurn1.Paths
