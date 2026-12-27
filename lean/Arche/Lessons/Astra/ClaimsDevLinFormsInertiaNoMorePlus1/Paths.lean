import Arche.Lessons.LieGroups.Polar
import Arche.Lessons.Astra.ClaimsDevLinFormsInertiaNoMorePlus1.Inertia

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

lemma pm {A : Mat n} (ha : A ∈ space n) : p A + m A = n := by
  obtain ⟨d,hn,e⟩ := normal ha
  have z : zeros d = ∅ := by ext; simp [zeros, hn]
  rw [(counts e).1, (counts e).2]
  simpa [z] using total d

lemma invariant (γ : I → Mat n) (hc : Continuous γ) (h : ∀ t, γ t ∈ space n) (a b : I) :
    p (γ a) = p (γ b) := by
  have c : Continuous fun z : I × Vec n => (γ z.1).toQuadraticForm' z.2 := by
    simp only [eval, dotProduct, mulVec]
    fun_prop
  apply IsLocallyConstant.apply_eq_of_preconnectedSpace (f := fun t => p (γ t)) _ a b
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro s
  have h1 : ∀ᶠ t in 𝓝 s, p (γ s) ≤ p (γ t) := lower (fun t => (γ t).toQuadraticForm') c s
  have h2 : ∀ᶠ t in 𝓝 s, m (γ s) ≤ m (γ t) :=
    lower (fun t => -(γ t).toQuadraticForm') c.neg s
  filter_upwards [h1,h2] with t ht ht'
  have := pm (h t)
  have := pm (h s)
  omega

lemma orientation (P : Mat n) (hP : P.det ≠ 0) (d : Vec n) :
    ∃ R : Mat n, 0 < R.det ∧ Rᵀ * diagonal d * R = Pᵀ * diagonal d * P := by
  rcases hP.lt_or_gt with ht | ht
  · cases isEmpty_or_nonempty (Fin n) with
    | inl h => norm_num at ht
    | inr h =>
      obtain ⟨i⟩ := h
      let r : Vec n := fun j => if j = i then -1 else 1
      have neg : (diagonal r).det = -1 := by simp [det_diagonal,r]
      have eq : (diagonal r)ᵀ * diagonal d * diagonal r = diagonal d := by
        rw [diagonal_transpose,diagonal_mul_diagonal,diagonal_mul_diagonal]
        congr 1
        ext j
        by_cases he : j = i <;> simp [r,he]
      refine ⟨diagonal r * P, by rw [det_mul,neg,neg_one_mul]; exact neg_pos.mpr ht, ?_⟩
      rw [transpose_mul, mul_assoc Pᵀ, ← mul_assoc _ (diagonal r), mul_assoc Pᵀ, eq]
  · exact ⟨P,ht,rfl⟩

lemma reduce {A : Mat n} (ha : A ∈ space n) {d : Vec n}
    (e : Equivalent A.toQuadraticForm' (weightedSumSquares ℝ d)) :
    JoinedIn (space n) A (diagonal d) := by
  obtain ⟨P,hP⟩ := congruence ha.1 e
  have ne := ha.2
  rw [hP,det_mul,det_mul] at ne
  obtain ⟨R,hR,eq⟩ := orientation P (right_ne_zero_of_mul ne) d
  have c : Continuous fun X : Mat n => Xᵀ * diagonal d * X := by fun_prop
  have j := ((positive R hR).map c.continuousOn).mono (V := space n) (by
    rintro _ ⟨X,hx,rfl⟩
    refine ⟨by simp [Matrix.IsSymm, Matrix.mul_assoc],?_⟩
    rw [det_mul,det_mul,det_transpose]
    exact mul_ne_zero (mul_ne_zero hx (right_ne_zero_of_mul (left_ne_zero_of_mul ne))) hx)
  simpa only [eq,← hP,transpose_one,one_mul,mul_one] using j

lemma classify {A B : Mat n} (ha : A ∈ space n) (hb : B ∈ space n) :
    JoinedIn (space n) A B ↔ p A = p B := by
  constructor
  · rintro ⟨γ,h⟩
    simpa using invariant γ γ.continuous h 0 1
  intro hp
  obtain ⟨d,_,e⟩ := normal ha
  obtain ⟨f,_,g⟩ := normal hb
  have hm : m A = m B := by
    have := pm ha
    have := pm hb
    omega
  have eq := Inertia.weighted d f ((counts e).1.symm.trans (hp.trans (counts g).1))
    ((counts e).2.symm.trans (hm.trans (counts g).2))
  exact (reduce ha (e.trans eq)).trans (reduce hb g).symm

lemma example_of (k : Fin (n+1)) : ∃ A : space n, p A.val = k.val := by
  obtain ⟨S,_,hS⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (n := k.val) (by simp; omega)
  let d : Vec n := fun i => if i ∈ S then 1 else -1
  have e : Equivalent (diagonal d).toQuadraticForm' (weightedSumSquares ℝ d) := by
    rw [diagQ]
    exact Equivalent.refl _
  have ep : pos d = S := by
    ext i
    by_cases hi : i ∈ S <;> simp [pos,d,hi]
  refine ⟨⟨diagonal d, by simp [Matrix.IsSymm], ?_⟩, (counts e).1.trans (by rw [ep,hS])⟩
  rw [det_diagonal]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  unfold d
  split <;> norm_num

lemma components (n : ℕ) : Nat.card (ZerothHomotopy (space n)) = n + 1 := by
  choose A h using (example_of (n := n))
  let f : Fin (n+1) → ZerothHomotopy (space n) := fun k => Quotient.mk _ (A k)
  have bij : Function.Bijective f := by
    constructor
    · intro i j he
      have hj : Joined (A i) (A j) := Quotient.exact he
      have hp := (classify (A i).property (A j).property).mp
        ((joinedIn_iff_joined (A i).property (A j).property).mpr hj)
      exact Fin.ext ((h i).symm.trans (hp.trans (h j)))
    · intro q
      induction q using Quotient.inductionOn with
      | h B =>
        have := pm B.property
        let i : Fin (n+1) := ⟨p B.val, by omega⟩
        refine ⟨i, Quotient.sound ?_⟩
        exact ((classify (A i).property B.property).mpr (h i)).joined_subtype
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_fin]

lemma nearby (γ : I → Mat n) (hc : Continuous γ) (s : I) (U : Submodule ℝ (Vec n))
    (hu : ((γ s).toQuadraticForm'.restrict U).PosDef) :
    ∀ᶠ t in 𝓝 s, ((γ t).toQuadraticForm'.restrict U).PosDef := by
  apply near (fun t => (γ t).toQuadraticForm') _ s U hu
  simp only [eval, dotProduct, mulVec]
  fun_prop

theorem certificate (n : ℕ) :
    (∀ γ : I → Mat n, Continuous γ → ∀ s (U : Submodule ℝ (Vec n)),
      ((γ s).toQuadraticForm'.restrict U).PosDef →
      ∀ᶠ t in 𝓝 s, ((γ t).toQuadraticForm'.restrict U).PosDef) ∧
    (∀ A : Mat n, ∀ d : Vec n, Equivalent A.toQuadraticForm' (weightedSumSquares ℝ d) →
      p A = (pos d).card) ∧
    (∀ γ : I → Mat n, Continuous γ → (∀ t, γ t ∈ space n) → ∀ s t, p (γ s) = p (γ t)) ∧
    (∀ A B : Mat n, A ∈ space n → B ∈ space n → (JoinedIn (space n) A B ↔ p A = p B)) ∧
    Nat.card (ZerothHomotopy (space n)) = n + 1 :=
  ⟨nearby, fun _ _ e => (counts e).1, invariant, fun _ _ => classify, components n⟩

end
end Arche.Lessons.Astra.ClaimsDevLinFormsInertiaNoMorePlus1.Paths
