import Mathlib
namespace Arche.Lessons.Astra.ClaimsDeterminant1.Flow
open Matrix Finset Equiv

theorem certificate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : ℝ → Matrix ι ι ℝ) (A : Matrix ι ι ℝ) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun s => X s i j) ((A * X t) i j) t) :
    HasDerivAt (fun s => (X s).det) (A.trace * (X t).det) t := by
  classical
  let term (σ : Perm ι) (s : ℝ) := Perm.sign σ • ∏ i, X s i (σ i)
  let M (i : ι) := (X t).updateRow i ((A * X t) i)
  have each (σ : Perm ι) :
      HasDerivAt (term σ) (∑ i, Perm.sign σ • ∏ j, M i j (σ j)) t := by
    have d := HasDerivAt.fun_finsetProd (u := univ)
      (f := fun i s => X s i (σ i)) (f' := fun i => (A * X t) i (σ i))
      (fun i _ => h i (σ i))
    rw [← Finset.smul_sum]
    convert d.const_smul (Perm.sign σ) using 2
    apply Finset.sum_congr rfl
    intro i hi
    rw [← mul_prod_erase _ _ hi]
    simp only [M,updateRow_self,smul_eq_mul]
    rw [mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [updateRow_ne (mem_erase.mp hj).1]
  have r := HasDerivAt.fun_sum (u := univ) (A := term)
    (A' := fun σ => ∑ i, Perm.sign σ • ∏ j, M i j (σ j)) (fun σ _ => each σ)
  have e (Y : Matrix ι ι ℝ) : (∑ σ : Perm ι, Perm.sign σ • ∏ i, Y i (σ i)) = Y.det :=
    (det_apply Yᵀ).symm.trans (det_transpose Y)
  have m (i : ι) : (M i).det = A i i * (X t).det := by
    have eq : (A * X t) i = ∑ j, A i j • X t j := by
      funext k
      simp [Matrix.mul_apply, Finset.sum_apply]
    unfold M
    rw [eq,det_updateRow_sum,smul_eq_mul]
  rw [Finset.sum_comm] at r
  simp only [term, e, m, ← Finset.sum_mul] at r
  exact r

end Arche.Lessons.Astra.ClaimsDeterminant1.Flow
