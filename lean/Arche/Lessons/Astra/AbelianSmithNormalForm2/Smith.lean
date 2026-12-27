import Arche.Lessons.Astra.AbelianSmithNormalForm2.Aligned
import Arche.Lessons.Astra.AbelianSmithNormalForm1.Corner
import Arche.Lessons.Astra.AbelianSmithNormalForm1.Diagonal

namespace Arche.Lessons.Astra.AbelianSmithNormalForm2.Smith

open Module Aligned Arche.Lessons.Astra.AbelianSmithNormalForm1

variable {m n : ℕ}

private def Coordinates (N : Submodule ℤ (Fin n → ℤ)) : Prop :=
  ∃ (k : ℕ) (h : k ≤ n) (d : Fin k → ℕ), (∀ i, 0 < d i) ∧
    (∀ i j, i ≤ j → d i ∣ d j) ∧
    ∃ (B : Basis (Fin n) ℤ (Fin n → ℤ)) (C : Basis (Fin k) ℤ N),
      ∀ i, (C i).val = (d i : ℤ) • B (Fin.castLE h i)

/-- The diagonal support is an initial segment. Read off the rows of Q⁻¹
as the ambient basis and reindex the nonzero scaled rows by that segment. -/
private theorem rows (A : Matrix (Fin m) (Fin n) ℤ) :
    Coordinates (LinearMap.range A.vecMulLinear) := by
  obtain ⟨P,Q,D,k,hp,hq,_,_,e,_,s,_⟩ := Corner.smallestEntryToTheCorner A
  have hm : k ≤ m := le_trans s.size (min_le_left _ _)
  have hn : k ≤ n := le_trans s.size (min_le_right _ _)
  let d : Fin n → ℤ := fun j =>
    if h : j.val < k then D ⟨j.val,lt_of_lt_of_le h hm⟩ j else 0
  have supp (j : Fin n) : d j ≠ 0 ↔ j.val < k := by
    unfold d
    split
    · rw [s.support]; simp
    · simp [*]
  have tail (j : Fin n) (h : m ≤ j.val) : d j = 0 := by
    exact not_ne_iff.mp (mt (supp j).mp (by omega))
  have diag (i : Fin m) (j : Fin n) :
      (P*A*Q) i j = if i.val = j.val then d j else 0 := by
    rw [← e]
    by_cases h : i.val = j.val
    · rw [ite_eq_left h]
      by_cases hj : j.val < k
      · unfold d
        rw [dite_eq_left hj]
        exact congrArg (fun t => D t j) (Fin.ext h)
      · have z := not_ne_iff.mp (mt (s.support i j).mp (by omega))
        simp [z,d,hj]
    · rw [ite_eq_right h]
      exact not_ne_iff.mp (mt (s.support i j).mp (fun p => h p.1))
  obtain ⟨B,_,C,hC⟩ := (Diagonal.coordinates A P Q d hp hq tail diag).1
  let idx : Fin k ≃ {j // d j ≠ 0} :=
    { toFun := fun i => ⟨Fin.castLE hn i,(supp _).mpr i.isLt⟩
      invFun := fun j => ⟨j.val.val,(supp _).mp j.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have val (i : Fin k) : d (Fin.castLE hn i) = D (Fin.castLE hm i) (Fin.castLE hn i) := by
    unfold d
    rw [dite_eq_left (show (Fin.castLE hn i).val < k from i.isLt)]
    rfl
  refine ⟨k,hn,fun i => (d (Fin.castLE hn i)).natAbs,?_,?_,B,C.reindex idx.symm,?_⟩
  · intro i
    exact Int.natAbs_pos.mpr ((supp _).mpr i.isLt)
  · intro i j hij
    rw [Int.natAbs_dvd_natAbs,val,val]
    exact s.chain _ _ _ _ rfl rfl hij
  · intro i
    rw [Basis.reindex_apply,Equiv.symm_symm,hC]
    have pos : 0 ≤ d (Fin.castLE hn i) := by rw [val]; exact s.nonneg _ _
    rw [Int.natCast_natAbs,abs_of_nonneg pos]
    rfl

/-- Only this proof uses finite generation of the given subgroup. -/
theorem certificate {F : Type*} [AddCommGroup F] (b : Basis (Fin n) ℤ F)
    (H : AddSubgroup F) : Result n H := by
  let f := b.equivFun
  let N := H.toIntSubmodule.map f.toLinearMap
  obtain ⟨m,ψ,hψ⟩ := (Submodule.fg_iff_exists_fin_linearMap ℤ _).mp
    (show N.FG from .of_finite)
  let A := (LinearMap.toMatrix' ψ).transpose
  have rel : LinearMap.range A.vecMulLinear = N := by
    have e : A.vecMulLinear = ψ := by
      apply LinearMap.toMatrix'.injective
      rw [Matrix.toMatrix'_vecMulLinear, Matrix.transpose_transpose]
    rw [e,hψ]
  have c := rows A
  rw [rel] at c
  obtain ⟨k,h,d,pos,chain,B,C,diag⟩ := c
  let g : H ≃ₗ[ℤ] N := Submodule.equivMapOfInjective f.toLinearMap f.injective H.toIntSubmodule
  refine finish (h := h) (d := d) ⟨pos,chain,B.map f.symm,C.map g.symm,?_⟩
  intro i
  rw [Basis.map_apply,Basis.map_apply]
  apply f.injective
  change (g (g.symm (C i))).val = _
  rw [g.apply_symm_apply,diag,map_smul,f.apply_symm_apply]

end Arche.Lessons.Astra.AbelianSmithNormalForm2.Smith
