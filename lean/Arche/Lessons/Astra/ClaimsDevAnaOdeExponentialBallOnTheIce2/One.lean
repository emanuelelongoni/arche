import Arche.Lessons.Astra.ClaimsDevAnaOdeExponentialBallOnTheIce2.Triple

namespace Arche.Lessons.Astra.ClaimsDevAnaOdeExponentialBallOnTheIce2.One

open Matrix Real
noncomputable section

abbrev V := Fin 2 → ℝ
def A : Matrix (Fin 2) (Fin 2) ℝ := !![3,1;-1,1]
def v : V := ![1,0]
def trial (l b d t : ℝ) : V := ![exp (l*t)*(1+b*t), exp (l*t)*(d*t)]

def solves (u : ℝ → V) := u 0 = v ∧ ∀ t, HasDerivAt u (A *ᵥ u t) t

lemma derivTrial (l b d t : ℝ) : HasDerivAt (trial l b d)
    ![exp (l*t)*l*(1+b*t)+exp (l*t)*b,exp (l*t)*l*(d*t)+exp (l*t)*d] t := by
  have h : HasDerivAt (fun s => exp (l*s)) (exp (l*t)*l) t := by
    simpa using ((hasDerivAt_id' t).const_mul l).exp
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [trial] using! h.fun_mul (((hasDerivAt_id' t).const_mul b).const_add 1)
  · simpa [trial] using! h.fun_mul ((hasDerivAt_id' t).const_mul d)

lemma params (l b d : ℝ) : solves (trial l b d) ↔ l = 2 ∧ b = 1 ∧ d = -1 := by
  constructor
  · intro h
    have eq (t : ℝ) := (derivTrial l b d t).unique (h.2 t)
    have x := congrFun (eq 0) 0
    have y := congrFun (eq 0) 1
    have z := congrFun (eq 1) 1
    norm_num [A,trial,mulVec,dotProduct,Fin.sum_univ_succ] at x y z
    have hd : d = -1 := by linarith
    rw [hd] at z
    have e : l = b + 1 := by
      apply mul_left_cancel₀ (exp_pos l).ne'
      linarith
    exact ⟨by linarith,by linarith,hd⟩
  · rintro ⟨rfl,rfl,rfl⟩
    refine ⟨by simp [trial,v],fun t => ?_⟩
    convert derivTrial 2 1 (-1) t using 1
    funext i
    fin_cases i <;> norm_num [A,trial,mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

lemma unique (u : ℝ → V) : solves u ↔ u = trial 2 1 (-1) := by
  have s := (params 2 1 (-1)).mpr ⟨rfl,rfl,rfl⟩
  have eq := (Triple.initialValue A 0 v).2.2
  exact ⟨fun h => (eq u h.1 h.2).trans (eq _ s.1 s.2).symm,by rintro rfl; exact s⟩

open Polynomial in
theorem one_eigenvalue :
    A.charpoly = X^2-4*X+4 ∧ A.charpoly = (X-2)^2 ∧
    (A-(2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))^2 = 0 ∧
    (A-(2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ v = ![1,-1] ∧
    (∀ u, solves u ↔ u = trial 2 1 (-1)) ∧
    (∀ l b d, solves (trial l b d) ↔ l = 2 ∧ b = 1 ∧ d = -1) := by
  have cp : A.charpoly = X^2-4*X+4 := by
    simp [charpoly,charmatrix,det_fin_two,A, show C (3:ℝ) = (3:ℝ[X]) by exact map_ofNat C 3]
    ring
  refine ⟨cp,by rw [cp]; ring,?_,?_,unique,params⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [pow_two,Matrix.mul_apply,Matrix.sub_apply,Matrix.smul_apply] <;> norm_num [A,Fin.sum_univ_succ,Matrix.one_apply]
  · funext i
    fin_cases i <;> simp only [mulVec,dotProduct,Matrix.sub_apply,Matrix.smul_apply] <;> norm_num [A,v,Fin.sum_univ_succ,Matrix.one_apply]

end
end Arche.Lessons.Astra.ClaimsDevAnaOdeExponentialBallOnTheIce2.One
