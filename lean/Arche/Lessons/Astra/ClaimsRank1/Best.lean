import Arche.Lessons.SingularValues.Consequences

namespace Arche.Lessons.Astra.ClaimsRank1.Best
open Arche.Lessons.SingularValues Existence Consequences
open Module Matrix InnerProductSpace
open scoped RealInnerProductSpace
noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Table (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ
abbrev Frame (n : ℕ) := OrthonormalBasis (Fin n) ℝ (E n)
variable {m n : ℕ}

/-- Complete the supplied right basis to a singular value decomposition while
keeping that particular basis, including its choices in repeated eigenspaces. -/
lemma complete (A : E n →ₗ[ℝ] E m) (v : Frame n) (h : Good A v) :
    ∃ d : SVD A n m, d.v = v := by
  classical
  let s := fun i => ‖A (v i)‖
  let w := fun i => (s i)⁻¹ • A (v i)
  let J := {i : Fin n // s i ≠ 0}
  have on : Orthonormal ℝ (fun i : J => w i.val) := by
    constructor
    · intro i
      have hi := i.property
      simp only [w,norm_smul,norm_inv,Real.norm_eq_abs,abs_of_nonneg
        (show 0 ≤ s i.val from norm_nonneg _)]
      exact inv_mul_cancel₀ hi
    · intro i j hij
      simp [w, inner_smul_left, inner_smul_right, h.2 (show i.val ≠ j.val from
        fun e => hij (Subtype.ext e))]
  have fits (i : Fin n) (hi : s i ≠ 0) : i.val < m := by
    have pos : 0 < s i := lt_of_le_of_ne (norm_nonneg _) hi.symm
    let f : Fin (i.val+1) → J := fun j =>
      ⟨⟨j.val,lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) i.isLt⟩,
       (pos.trans_le (h.1 (Fin.le_def.mpr (Nat.le_of_lt_succ j.isLt)))).ne'⟩
    have inj : Function.Injective f := fun a b e => Fin.ext (congrArg (fun x : J => x.val.val) e)
    simpa [E] using (on.comp f inj).linearIndependent.fintype_card_le_finrank
  let f : J → Fin m := fun i => ⟨i.val.val,fits _ i.property⟩
  have inj : Function.Injective f := fun i j e =>
    Subtype.ext (Fin.ext (congrArg (fun j : Fin m => j.val) e))
  let g : Fin m → E m := Function.extend f (fun i => w i.val) 0
  have same (i : J) : g (f i) = w i.val := inj.extend_apply _ _ _
  have orth : Orthonormal ℝ ((Set.range f).domRestrict g) := by
    let r := Equiv.ofInjective f inj
    convert on.comp r.symm r.symm.injective using 1
    funext j
    obtain ⟨i,rfl⟩ := r.surjective j
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    exact same i
  obtain ⟨u,hu⟩ := orth.exists_orthonormalBasis_extension_of_card_eq (by simp [E])
  refine ⟨⟨v,u,s,h.1,fun i => norm_nonneg _,?_,?_⟩,rfl⟩
  · intro i j e
    by_cases hz : s i = 0
    · simp [hz,norm_eq_zero.mp hz]
    have eq : j = f ⟨i,hz⟩ := Fin.ext e.symm
    rw [eq,hu _ ⟨_,rfl⟩,same]
    simpa [w] using (smul_inv_smul₀ hz (A (v i))).symm
  · intro i hi
    have z := not_not.mp (mt (fits i) (not_lt.mpr hi))
    exact ⟨z,norm_eq_zero.mp z⟩

def take (A : Table m n) (v : Frame n) (k : ℕ) : Table m n :=
  ∑ i : Fin n with i.val < k, vecMulVec (A.toEuclideanLin (v i)) (v i)

lemma action (A : Table m n) (v : Frame n) (k : ℕ) (j : Fin n) :
    (take A v k).toEuclideanLin (v j) =
      if j.val < k then A.toEuclideanLin (v j) else 0 := by
  have one (u : E m) (w : E n) :
      toEuclideanLin (vecMulVec u w) = (rankOne ℝ u w).toLinearMap := by
    apply toEuclideanLin.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    simpa using (symm_toEuclideanLin_rankOne u w).symm
  simp only [take,map_sum,one,LinearMap.sum_apply,ContinuousLinearMap.coe_coe,
    rankOne_apply,v.inner_eq_ite]
  simp [ite_smul]

lemma rank (A : Table m n) :
    A.rank = finrank ℝ (LinearMap.range A.toEuclideanLin) :=
  A.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun _ _).toBasis
    (EuclideanSpace.basisFun _ _).toBasis

def stretch (A : Table m n) := ‖A.toEuclideanLin.toContinuousLinearMap‖

theorem certificate (A : Table m n) :
    (∃ v : Frame n, Good A.toEuclideanLin v) ∧
    ∀ v : Frame n, Good A.toEuclideanLin v → ∀ k : ℕ,
      (take A v k).rank ≤ k ∧
      stretch (A - take A v k) =
        (if h : k < n then ‖A.toEuclideanLin (v ⟨k,h⟩)‖ else 0) ∧
      ∀ B : Table m n, B.rank ≤ k → stretch (A - take A v k) ≤ stretch (A-B) := by
  refine ⟨longest A.toEuclideanLin (by simp),?_⟩
  intro v hv k
  obtain ⟨d,rfl⟩ := complete _ v hv
  obtain ⟨T,acts,bound,exactNorm,optimal⟩ := lowRank d k
  have eq : (take A d.v k).toEuclideanLin = T := by
    apply d.v.toBasis.ext
    intro i
    exact (action A d.v k i).trans (acts i).symm
  refine ⟨?_,?_,?_⟩
  · rw [rank,eq]; exact bound
  · unfold stretch
    rw [map_sub,eq,exactNorm]
    split <;> simp [attained d]
  · intro B hb
    unfold stretch
    rw [map_sub toEuclideanLin,map_sub toEuclideanLin,eq]
    rw [rank] at hb
    exact optimal B.toEuclideanLin hb

end
end Arche.Lessons.Astra.ClaimsRank1.Best
