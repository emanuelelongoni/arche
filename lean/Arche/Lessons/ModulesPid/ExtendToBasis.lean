import Mathlib
namespace Arche.Lessons.ModulesPid.ExtendToBasis
open Matrix Module
variable {n : ℕ}
abbrev V (n : ℕ) := Fin (n+1) → ℤ
abbrev Mat (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℤ

lemma expand (M : Mat n) (h : IsUnit M.det) : Finset.univ.gcd (M 0) = 1 := by
  have hd : Finset.univ.gcd (M 0) ∣ M.det := by
    rw [det_succ_row_zero]
    apply Finset.dvd_sum
    intro j hj
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Finset.gcd_dvd hj) _) _
  rw [← Finset.normalize_gcd, normalize_eq_one]
  exact isUnit_of_dvd_unit hd h

-- Smith reduction of the row lattice. The ambient basis gives the
-- rows of the inverse column operation matrix.
lemma smithRow (a : V n) (ha : a ≠ 0) :
    ∃ (B : Basis (Fin (n+1)) ℤ (V n)) (c : ℤ), a = c • B 0 := by
  let S := Submodule.span ℤ {a}
  obtain ⟨r,D⟩ := S.smithNormalForm (Pi.basisFun ℤ _)
  let v : S := ⟨a,Submodule.mem_span_singleton_self _⟩
  have ex : Nonempty (Fin r) := by
    by_contra! h
    apply ha
    have e := D.bN.sum_repr v
    simp at e
    exact congrArg Subtype.val e.symm
  obtain ⟨i⟩ := ex
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (D.bN i).property
  have tn : t ≠ 0 := by
    intro h
    apply D.bN.ne_zero i
    apply Subtype.ext
    rw [← ht,h,zero_smul]
    rfl
  let j := D.f i
  let c := D.bM.coord j a
  have relation : t • a = D.a i • D.bM j := ht.trans (D.snf i)
  have hc : t*c = D.a i := by
    have eq := congrArg (D.bM.coord j) relation
    rw [map_smul,map_smul] at eq
    simpa [c,Basis.coord_apply] using eq
  refine ⟨D.bM.reindex (Equiv.swap j 0),c,?_⟩
  simp only [Basis.reindex_apply,Equiv.symm_swap,Equiv.swap_apply_right]
  apply smul_right_injective _ tn
  change t • a = t • (c • D.bM j)
  rw [relation,smul_smul,hc]

lemma complete (a : V n) (ha : a ≠ 0) (hg : Finset.univ.gcd a = 1) :
    ∃ M : Mat n, M 0 = a ∧ IsUnit M.det := by
  obtain ⟨B,c,e⟩ := smithRow a ha
  have hc : c ∣ Finset.univ.gcd a := by
    apply Finset.dvd_gcd
    intro j _
    rw [e]
    exact ⟨B 0 j,rfl⟩
  rw [hg] at hc
  let E := Pi.basisFun ℤ (Fin (n+1))
  let M := (E.toMatrix B)ᵀ
  have inv : IsUnit (E.toMatrix B) :=
    ⟨⟨_,_,E.toMatrix_mul_toMatrix_flip B,B.toMatrix_mul_toMatrix_flip E⟩,rfl⟩
  have row : M 0 = B 0 := by ext j; rfl
  refine ⟨M.updateRow 0 (c • M 0),?_,?_⟩
  · simp [row,← e]
  · rw [det_updateRow_smul,updateRow_eq_self]
    apply (isUnit_iff_dvd_one.mpr hc).mul
    unfold M
    rw [det_transpose]
    exact (isUnit_iff_isUnit_det _).mp inv

/-- x.mod.pid.extend-to-basis.solution -/
theorem extendRow (a : V n) (ha : a ≠ 0) :
    (∃ M : Mat n, M 0 = a ∧ (M.det = 1 ∨ M.det = -1)) ↔ Finset.univ.gcd a = 1 := by
  simp only [← Int.isUnit_iff]
  exact ⟨by rintro ⟨M,rfl,h⟩; exact expand M h, complete a ha⟩

/-- x.mod.pid.extend-to-basis.solution, the exhibited completion. -/
theorem concrete : (!![6,10,15;1,0,1;1,-1,0] : Mat 2).det = 1 := by
  rw [det_fin_three]
  norm_num
end Arche.Lessons.ModulesPid.ExtendToBasis
