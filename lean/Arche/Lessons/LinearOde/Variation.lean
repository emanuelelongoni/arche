import Mathlib
open Matrix NormedSpace
open scoped Matrix.Norms.Operator
noncomputable section
namespace Arche.Lessons.LinearOde.Variation
variable {n : ℕ}
abbrev M (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

abbrev V (d : ℕ) := Fin d → ℂ

private def action : M n →L[ℝ] V n →L[ℝ] V n :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp (Matrix.mulVecBilin ℝ ℝ)).toContinuousLinearMap

private lemma vectorD {T : ℝ → M n} {U : M n} {v : ℝ → V n} {w : V n}
    {t : ℝ} {J : Set ℝ} (h : HasDerivAt T U t) (k : HasDerivWithinAt v w J t) :
    HasDerivWithinAt (fun s => T s *ᵥ v s) (U *ᵥ v t + T t *ᵥ w) J t :=
  (action.hasFDerivAt.comp_hasDerivAt t h).hasDerivWithinAt.clm_apply k

open Set Filter MeasureTheory Topology

private lemma primitive {J : Set ℝ} (hJ : Convex ℝ J) {a : ℝ} (ha : a ∈ J)
    {f : ℝ → V n} (hf : ContinuousOn f J) (v : V n) (t : ℝ) (ht : t ∈ J) :
    HasDerivWithinAt (fun u => v + ∫ s in a..u, f s) (f t) J t := by
  have hm := hJ.ordConnected.measurableSet
  have : TendstoIxxClass Ioc (𝓟 J) (𝓟 J) :=
    tendstoIxxClass_principal.mpr fun _ hx _ hy => Ioc_subset_Icc_self.trans
      (hJ.ordConnected.out hx hy)
  have : intervalIntegral.FTCFilter t (𝓝[J] t) (𝓝[J] t) :=
    { toTendstoIxxClass := tendstoIxxClass_inf
      pure_le := pure_le_nhdsWithin ht
      le_nhds := inf_le_left
      meas_gen := hm.nhdsWithin_isMeasurablyGenerated _ }
  have hi : IntervalIntegrable f volume a t := (hf.mono (hJ.ordConnected.uIcc_subset ha ht)).intervalIntegrable
  exact (intervalIntegral.integral_hasDerivWithinAt_right hi
    (hf.stronglyMeasurableAtFilter_nhdsWithin hm t) (hf t ht)).const_add v

private def E (A : M n) (t : ℝ) := exp (t • A)

private lemma law (A : M n) (s t : ℝ) : E A s * E A t = E A (s+t) := by
  unfold E
  rw [add_smul, Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left s).smul_right t)]

private lemma forward (A : M n) (a t : ℝ) :
    HasDerivAt (fun s => E A (s-a)) (A * E A (t-a)) t := by
  have h := (hasDerivAt_exp_smul_const' A (t-a)).scomp t ((hasDerivAt_id' t).sub_const a)
  rw [one_smul] at h
  exact h

private lemma backward (A : M n) (a t : ℝ) :
    HasDerivAt (fun s => E A (a-s)) (-(E A (a-t) * A)) t := by
  have h := (hasDerivAt_exp_smul_const A (a-t)).scomp t ((hasDerivAt_id' t).const_sub a)
  rw [neg_smul, one_smul] at h
  exact h

/-- ana.ode.variation.proof. The interval solution and its uniqueness on the interval. -/
theorem variation (A : M n) {J : Set ℝ} (hJ : Convex ℝ J) {a : ℝ} (ha : a ∈ J)
    (g : ℝ → V n) (hg : ContinuousOn g J) (v : V n) :
    let x := fun t => E A (t-a) *ᵥ v + ∫ s in a..t, E A (t-s) *ᵥ g s
    x a = v ∧ (∀ t ∈ J, HasDerivWithinAt x (A *ᵥ x t + g t) J t) ∧
    ∀ y : ℝ → V n, y a = v → (∀ t ∈ J, HasDerivWithinAt y (A *ᵥ y t + g t) J t) →
      EqOn y x J := by
  intro x
  let f := fun s => E A (a-s) *ᵥ g s
  have transformed (y : ℝ → V n) (dy : ∀ t ∈ J, HasDerivWithinAt y (A *ᵥ y t + g t) J t)
      (t) (ht : t ∈ J) :
      HasDerivWithinAt (fun s => E A (a-s) *ᵥ y s) (f t) J t := by
    have d := vectorD (backward A a t) (dy t ht)
    rw [neg_mulVec, mulVec_add, mulVec_mulVec, neg_add_cancel_left] at d
    exact d
  have hf : ContinuousOn f J := by
    have he : Continuous (fun t => E A (a-t)) := continuous_iff_continuousAt.mpr
      fun t => (backward A a t).continuousAt
    exact (action.continuous.comp he).continuousOn.clm_apply hg
  let c := fun t => v + ∫ s in a..t, f s
  have dc : ∀ t ∈ J, HasDerivWithinAt c (f t) J t := primitive hJ ha hf v
  have unique (z : ℝ → V n) (hz : z a = v)
      (dz : ∀ t ∈ J, HasDerivWithinAt z (f t) J t) : EqOn z c J := by
    have init : z a = c a := by simp [hz,c]
    by_cases h : J.Nontrivial
    · have u := uniqueDiffOn_convex hJ (hJ.nontrivial_iff_nonempty_interior.mp h)
      exact hJ.eqOn_of_fderivWithin_eq (𝕜 := ℝ)
        (fun t ht => (dz t ht).differentiableWithinAt)
        (fun t ht => (dc t ht).differentiableWithinAt) u
        (fun t ht => by rw [(dz t ht).hasFDerivWithinAt.fderivWithin (u t ht),
          (dc t ht).hasFDerivWithinAt.fderivWithin (u t ht)]) ha init
    · intro t ht
      rwa [Set.not_nontrivial_iff.mp h ht ha]
  have atZero : E A 0 = 1 := by simp [E]
  have undo (t : ℝ) (w : V n) : E A (t-a) *ᵥ E A (a-t) *ᵥ w = w := by
    rw [mulVec_mulVec, law, sub_add_sub_cancel, sub_self, atZero, one_mulVec]
  have equiv (y : ℝ → V n) :
      (y a = v ∧ ∀ t ∈ J, HasDerivWithinAt y (A *ᵥ y t + g t) J t) ↔
      (E A (a-a) *ᵥ y a = v ∧ ∀ t ∈ J, HasDerivWithinAt
        (fun s => E A (a-s) *ᵥ y s) (f t) J t) := by
    constructor
    · rintro ⟨hy,dy⟩
      exact ⟨by simp [hy,atZero], transformed y dy⟩
    · rintro ⟨hy,dy⟩
      refine ⟨by simpa [atZero] using hy, fun t ht => ?_⟩
      have d := vectorD (forward A a t) (dy t ht)
      change HasDerivWithinAt (fun s => E A (s-a) *ᵥ E A (a-s) *ᵥ y s)
        ((A * E A (t-a)) *ᵥ E A (a-t) *ᵥ y t + E A (t-a) *ᵥ E A (a-t) *ᵥ g t) J t at d
      rw [← mulVec_mulVec] at d
      simp only [undo] at d
      exact d
  have formula : EqOn (fun t => E A (t-a) *ᵥ c t) x J := by
    intro t ht
    have hi : IntervalIntegrable f volume a t :=
      (hf.mono (hJ.ordConnected.uIcc_subset ha ht)).intervalIntegrable
    have e : (∫ s in a..t, E A (t-a) *ᵥ f s) = E A (t-a) *ᵥ (∫ s in a..t, f s) :=
      (action (E A (t-a))).intervalIntegral_comp_comm hi
    dsimp only [c,x]
    rw [mulVec_add, ← e]
    simp only [f, mulVec_mulVec, law, sub_add_sub_cancel]
  refine ⟨by simp [x,atZero], ?_, ?_⟩
  · have eq : EqOn (fun s => E A (a-s) *ᵥ x s) c J := by
      intro t ht
      dsimp only
      rw [← formula ht]
      dsimp only
      rw [mulVec_mulVec,law,sub_add_sub_cancel,sub_self,atZero,one_mulVec]
    exact ((equiv x).mpr ⟨by simp [x,atZero], fun t ht =>
      (dc t ht).congr eq (eq ht)⟩).2
  · intro y hy dy t ht
    have pair := (equiv y).mp ⟨hy,dy⟩
    have e := unique _ pair.1 pair.2
    rw [← formula ht]
    dsimp only
    rw [← e ht]
    exact (undo t _).symm
end Arche.Lessons.LinearOde.Variation
