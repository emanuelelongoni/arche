import Mathlib
namespace Arche.Lessons.Astra.ClaimsRank1.Rounds
open Matrix Finset
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V]

def side (A : I → Finset V) : Matrix I V ℝ :=
  of fun r i => if i ∈ A r then 1 else 0

omit [Fintype V] in
/-- Count each ordered pair by the two possible orientations of a game.
The diagonal, contributed by no game, is put back separately. -/
lemma games (A B : I → Finset V) (dis : ∀ r, Disjoint (A r) (B r))
    (once : ∀ i j, i ≠ j → ∃! r, (i ∈ A r ∧ j ∈ B r) ∨ (j ∈ A r ∧ i ∈ B r)) :
    (side A)ᵀ * side B + (side B)ᵀ * side A + 1 = Matrix.of (fun _ _ : V => (1 : ℝ)) := by
  classical
  ext i j
  simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply,
    Matrix.of_apply,← Finset.sum_add_distrib]
  by_cases e : i = j
  · subst j
    rw [ite_eq_left rfl,add_eq_right]
    apply Finset.sum_eq_zero
    intro r _
    by_cases h : i ∈ A r
    · simp [side,disjoint_left.mp (dis r) h]
    simp [side,h]
  obtain ⟨r,hr,uniq⟩ := once i j e
  rw [ite_eq_right e,add_zero,Finset.sum_eq_single_of_mem r (mem_univ _)]
  · rcases hr with ⟨a,b⟩|⟨a,b⟩
    · simp [side,a,b,disjoint_left.mp (dis r) a]
    simp [side,a,b,disjoint_left.mp (dis r) a]
  intro s _ ne
  have none := mt (uniq s) ne
  rw [not_or] at none
  simp only [side,Matrix.of_apply]
  split_ifs <;> simp_all

def totals (M : Matrix I V ℝ) : (V → ℝ) →ₗ[ℝ] (ℝ × (I → ℝ)) where
  toFun x := (∑ i, x i,M *ᵥ x)
  map_add' x y := by simp [sum_add_distrib,mulVec_add]
  map_smul' c x := by simp [mul_sum,mulVec_smul]

/-- The total and the sums on the first sides determine all weights. -/
theorem certificate (A B : I → Finset V) (dis : ∀ r, Disjoint (A r) (B r))
    (once : ∀ i j, i ≠ j → ∃! r, (i ∈ A r ∧ j ∈ B r) ∨ (j ∈ A r ∧ i ∈ B r)) :
    Fintype.card V - 1 ≤ Fintype.card I := by
  have inj : Function.Injective (totals (side A)) := by
    rw [injective_iff_map_eq_zero]
    intro x h
    have left : side A *ᵥ x = 0 := congrArg Prod.snd h
    have total : ∑ i, x i = 0 := congrArg Prod.fst h
    have row : Matrix.of (fun _ _ : V => (1 : ℝ)) *ᵥ x = 0 := by
      ext i
      simp [mulVec,dotProduct,total]
    rw [← games A B dis once,add_mulVec,add_mulVec,← mulVec_mulVec,← mulVec_mulVec,
      left,mulVec_zero,add_zero,one_mulVec] at row
    have e := congrArg (fun y => x ⬝ᵥ y) row
    simp only [dotProduct_add,dotProduct_mulVec,vecMul_transpose,left,zero_vecMul,zero_dotProduct,
      zero_add,dotProduct_zero] at e
    exact dotProduct_self_eq_zero.mp e
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  simp at bound
  omega

end
end Arche.Lessons.Astra.ClaimsRank1.Rounds
