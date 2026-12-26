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
def p (A : Mat n) := sigPos A.toQuadraticForm'
def m (A : Mat n) := sigNeg A.toQuadraticForm'
def gl (n : ℕ) : Set (Mat n) := {A | A.det ≠ 0}

/-- Move the stretching factor linearly to the identity. -/
def shrink (U P : Mat n) (t : ℝ) : Mat n := U * ((1 - t) • P + t • (1 : Mat n))

lemma removeStretch (U P : Mat n) (hu : U ∈ gl n) (hp : P.PosDef) :
    Continuous (shrink U P) ∧ shrink U P 0 = U * P ∧ shrink U P 1 = U ∧
    ∀ t ∈ I, shrink U P t ∈ gl n := by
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

open QuadraticMap
lemma near (Q : I → QuadraticForm ℝ (Vec n))
    (hq : Continuous fun z : I × Vec n => Q z.1 z.2) (s : I)
    (U : Submodule ℝ (Vec n)) (hu : ((Q s).restrict U).PosDef) :
    ∀ᶠ t in 𝓝 s, ((Q t).restrict U).PosDef := by
  let c : I × U → ℝ := fun z => Q z.1 z.2.val
  have hc : Continuous c := hq.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  have h : ({s} : Set I) ×ˢ Metric.sphere (0 : U) 1 ⊆ {z | 0 < c z} := by
    rintro ⟨t,u⟩ ⟨rfl : t = s, hu'⟩
    apply hu u
    intro he
    simp [he] at hu'
  obtain ⟨T,W,hT,_,st,w,tw⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) (isOpen_lt continuous_const hc) h
  filter_upwards [hT.mem_nhds (st (Set.mem_singleton s))] with t ht
  intro u ne
  have hs : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : U) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr ne)]
  have hpos : 0 < (Q t).restrict U (‖u‖⁻¹ • u) := tw (show (t, _) ∈ T ×ˢ W from ⟨ht,w hs⟩)
  rw [QuadraticMap.map_smul, smul_eq_mul] at hpos
  exact pos_of_mul_pos_right hpos (by positivity)

lemma lower (Q : I → QuadraticForm ℝ (Vec n))
    (hq : Continuous fun z : I × Vec n => Q z.1 z.2) (s : I) :
    ∀ᶠ t in 𝓝 s, sigPos (Q s) ≤ sigPos (Q t) := by
  obtain ⟨U,hU,hu⟩ := (sigPos_isGreatest (Q s)).1
  filter_upwards [near Q hq s U hu] with t ht
  exact (sigPos_isGreatest (Q t)).2 ⟨U,hU,ht⟩

lemma eval (A : Mat n) (x : Vec n) : A.toQuadraticForm' x = x ⬝ᵥ A *ᵥ x := by
  simp [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply']

lemma diagQ (d : Vec n) : (diagonal d).toQuadraticForm' = weightedSumSquares ℝ d := by
  ext1 x
  rw [eval, weightedSumSquares_apply, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by simp [mulVec_diagonal]; ring

lemma uniqueM {A B : Mat n} (a : A.IsSymm) (b : B.IsSymm)
    (e : ∀ x, x ⬝ᵥ A *ᵥ x = x ⬝ᵥ B *ᵥ x) : A = B := by
  ext i j
  have E := e (Pi.single i 1 + Pi.single j 1)
  have F := e (Pi.single i 1)
  have G := e (Pi.single j 1)
  simp only [mulVec_add, add_dotProduct, dotProduct_add, single_one_dotProduct,
    mulVec_single_one, col_apply] at E F G
  linarith [a.apply i j,b.apply i j]

lemma congruence {A : Mat n} (ha : A.IsSymm) {d : Vec n}
    (e : Equivalent A.toQuadraticForm' (weightedSumSquares ℝ d)) :
    ∃ P : Mat n, A = Pᵀ * diagonal d * P := by
  obtain ⟨f⟩ := e
  let P := LinearMap.toMatrix' f.toLinearMap
  refine ⟨P, uniqueM ha ?_ ?_⟩
  · simp [Matrix.IsSymm, Matrix.mul_assoc]
  intro x
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x Pᵀ, vecMul_transpose, ← eval, ← eval,
    diagQ]
  unfold P
  rw [LinearMap.toMatrix'_mulVec]
  exact (f.map_app x).symm

lemma counts {A : Mat n} {d : Vec n} (e : Equivalent A.toQuadraticForm' (weightedSumSquares ℝ d)) :
    p A = (pos d).card ∧ m A = (negs d).card := by
  unfold p m
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares e, QuadraticForm.sigNeg_of_equiv_weightedSumSquares e]
  constructor <;> rw [Set.ncard_eq_toFinset_card] <;> congr 1 <;> ext <;> simp [pos, negs]

lemma normal {A : Mat n} (ha : A ∈ space n) :
    ∃ d : Vec n, (∀ i, d i ≠ 0) ∧ Equivalent A.toQuadraticForm' (weightedSumSquares ℝ d) := by
  have h := QuadraticForm.equivalent_one_zero_neg_one_weighted_sum_squared A.toQuadraticForm'
  rw [Module.finrank_fin_fun] at h
  obtain ⟨d,_,e⟩ := h
  obtain ⟨P,hP⟩ := congruence ha.1 e
  have nz := ha.2
  rw [hP, det_mul, det_mul, det_diagonal] at nz
  exact ⟨d,fun i hi => nz (by rw [Finset.prod_eq_zero (Finset.mem_univ i) hi]; simp),e⟩
