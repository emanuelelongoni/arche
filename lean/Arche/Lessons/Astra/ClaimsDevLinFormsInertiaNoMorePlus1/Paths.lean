import Arche.Lessons.LieGroups.Polar
import Arche.Lessons.Forms.Inertia

namespace Arche.Lessons.Astra.ClaimsDevLinFormsInertiaNoMorePlus1.Paths
open Matrix Arche.Lessons.LieGroups Arche.Lessons.Forms.Inertia Filter
open scoped unitInterval Topology
noncomputable section

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Vec (n : ℕ) := Fin n → ℝ
variable {n : ℕ}
def space (n : ℕ) : Set (Mat n) := {A | A.IsSymm ∧ A.det ≠ 0}
def p (A : Mat n) := QuadraticForm.sigPos A.toQuadraticForm'
def m (A : Mat n) := QuadraticForm.sigNeg A.toQuadraticForm'
def gl (n : ℕ) : Set Mat n := {A | A.det ≠ 0}

/-- Move the stretching factor linearly to the identity. -/
def shrink (U P : Mat n) (t : ℝ) : Mat n := U * ((1 - t) • P + t • (1 : Mat n))

lemma removeStretch (U P : Mat n) (hu : U ∈ gl n) (hp : P.PosDef) :
    Continuous (shrink U P) ∧ shrink U P 0 = U * P ∧ shrink U P 1 = U ∧
    ∀ t ∈ I, shrink U P t ∈ gl n (n : ℕ) := by
  refine ⟨by unfold shrink; fun_prop, by simp [shrink], by simp [shrink], ?_⟩
  intro t ht
  have pos : ((1 - t) • P + t • (1 : Mat n)).PosDef := by
    rcases lt_or_eq_of_le ht.2 with lt | rfl
    · exact (hp.smul (sub_pos.mpr lt)).add_posSemidef (PosSemidef.one.smul ht.1)
    · simpa using (PosDef.one : (1 : Mat n).PosDef)
  change (U * _).det ≠ 0
  rw [det_mul]
  exact mul_ne_zero hu pos.det_pos.ne'

lemma positive (A : Mat n) (ha : 0 < A.det) : JoinedIn (gl n) A 1 := by
  have h : IsUnit A := (isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr ha.ne')
  obtain ⟨⟨U, H⟩, he⟩ := (Polar.polarMap ℝ n).surjective h.unit
  have e : U.val * NormedSpace.exp H.val = A :=
    (Polar.polarMap_val U H).symm.trans (congrArg Units.val he)
  have hp := Polar.exp_posDef H.property
  have hu : U.val.det = 1 := by
    rcases Rotations.det_pm U with hd | hd
    · exact hd
    · rw [← e, det_mul, hd, neg_one_mul] at ha
      exact False.elim ((neg_lt_zero.mpr hp.det_pos).not_ge ha.le)
  obtain ⟨hc, h0, h1, hall⟩ := removeStretch U.val _ (show U.val.det ≠ 0 by rw [hu]; norm_num) hp
  have j : JoinedIn (gl n) A U.val := JoinedIn.ofLine hc.continuousOn (h0.trans e) h1
    (Set.image_subset_iff.mpr (fun {t} ht => hall t ht))
  apply j.trans
  obtain ⟨γ⟩ := Rotations.special U hu
  refine ⟨γ.map continuous_subtypeVal, fun t => ?_⟩
  change (γ t).val.det ≠ 0
  rcases Rotations.det_pm (γ t) with h | h <;> rw [h] <;> norm_num

#check QuadraticForm.sigPos_of_equiv_weightedSumSquares
#check QuadraticMap.weightedSumSquares_apply
#check QuadraticMap.PosDef
#check Matrix.toLinearMap₂'_apply'
#check Matrix.dotProduct_mulVec
#check dotProduct_mulVec
#check Matrix.vecMul_transpose
#check IsLocallyConstant.apply_eq_of_preconnectedSpace
#check isLocallyConstant_iff_eventually_eq
#check Set.ncard_eq_toFinset_card
#check Finset.exists_subset_cardinality_eq
#check norm_smul_inv_norm
#check isCompact_sphere
#check Matrix.diagonal_mul_diagonal
#check Matrix.IsSymm.conjTranspose_mul_mul
#check QuadraticMap.map_smul
#check QuadraticForm.sigPos_isGreatest
#check QuadraticMap.posDef_iff
#check Matrix.IsSymm
#check Matrix.mulVec_single_one
#check dotProduct_single_one
