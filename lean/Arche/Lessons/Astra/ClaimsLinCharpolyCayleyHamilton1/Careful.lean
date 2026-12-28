import Mathlib
namespace Arche.Lessons.Astra.ClaimsLinCharpolyCayleyHamilton1.Careful
open Matrix Polynomial
noncomputable section

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
variable {n : ℕ}

def conjBy (P : (Mat n)ˣ) : Mat n →ₐ[ℂ] Mat n where
  toFun M := ↑P * M * ↑P⁻¹
  map_zero' := by simp
  map_one' := by simp
  map_add' M N := by simp [mul_add, add_mul]
  map_mul' M N := by simp [mul_assoc]
  commutes' c := by rw [← Algebra.commutes c (P : Mat n), mul_assoc]; simp

lemma diag (d : Fin n → ℂ) :
    (∀ i, (diagonal d).charpoly.IsRoot (d i)) ∧
    aeval (diagonal d) (diagonal d).charpoly = 0 := by
  have hr (i : Fin n) : (diagonal d).charpoly.IsRoot (d i) := by
    rw [charpoly_diagonal, IsRoot.def, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  refine ⟨hr, ?_⟩
  rw [show aeval (diagonal d) (diagonal d).charpoly =
      diagonalAlgHom ℂ (aeval d (diagonal d).charpoly) from
    aeval_algHom_apply (diagonalAlgHom ℂ) d _, aeval_pi_apply]
  apply diagonal_eq_zero.mpr
  funext i
  simpa [aeval_def] using hr i

lemma similar (d : Fin n → ℂ) (P : (Mat n)ˣ) :
    let D := diagonal d
    let A := (P : Mat n) * D * ↑P⁻¹
    A.charpoly = D.charpoly ∧
    aeval A A.charpoly = (P : Mat n) * aeval D D.charpoly * (↑P⁻¹ : Mat n) ∧
    aeval A A.charpoly = 0 := by
  intro D A
  have hc : A.charpoly = D.charpoly := by
    unfold A
    rw [Matrix.coe_units_inv, Matrix.charpoly_units_conj]
  have hp : aeval A A.charpoly = conjBy P (aeval D D.charpoly) := by
    rw [hc]
    exact aeval_algHom_apply (conjBy P) D _
  exact ⟨hc,hp,by rw [hp,(diag d).2, map_zero]⟩

lemma eigen (hn : 1 ≤ n) (A : Mat n) :
    ∃ z : ℂ, A.charpoly.IsRoot z ∧ ∃ v : Fin n → ℂ, v ≠ 0 ∧ A *ᵥ v = z • v := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨z,hz⟩ := Module.End.exists_eigenvalue A.mulVecLin
  obtain ⟨v,hv⟩ := hz.exists_hasEigenvector
  exact ⟨z,by rw [← Matrix.charpoly_mulVecLin, ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
              exact hz, v, hv.2, hv.apply_eq_smul⟩

def J : Mat 2 := !![0,1;0,0]

lemma impossible : ¬ ∃ (P : (Mat 2)ˣ) (d : Fin 2 → ℂ),
    J = (P : Mat 2) * diagonal d * ↑P⁻¹ := by
  rintro ⟨P,d,h⟩
  have hj : J * J = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]
  change J = conjBy P (diagonal d) at h
  rw [h, ← map_mul, Matrix.diagonal_mul_diagonal, map_eq_zero_iff _ (by
    intro A B e
    have eq := congrArg (fun M : Mat 2 => (↑P⁻¹ : Mat 2) * M * (P : Mat 2)) e
    simpa [conjBy,mul_assoc] using eq), diagonal_eq_zero] at hj
  have hd : d = 0 := by
    funext i
    exact mul_self_eq_zero.mp (congrFun hj i)
  have hz : J = 0 := by rw [h,diagonal_eq_zero.mpr hd,map_zero]
  have he := congrArg (fun M : Mat 2 => M 0 1) hz
  simp [J] at he

theorem almost :
    (∀ (k : ℕ) (d : Fin k → ℂ),
      (∀ i, (diagonal d).charpoly.IsRoot (d i)) ∧
      aeval (diagonal d) (diagonal d).charpoly = 0) ∧
    (∀ (k : ℕ) (d : Fin k → ℂ) (P : (Mat k)ˣ),
      let D := diagonal d
      let A := (P : Mat k) * D * (↑P⁻¹ : Mat k)
      A.charpoly = D.charpoly ∧
      aeval A A.charpoly = (P : Mat k) * aeval D D.charpoly * (↑P⁻¹ : Mat k) ∧
      aeval A A.charpoly = 0) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ A : Mat k,
      ∃ z : ℂ, A.charpoly.IsRoot z ∧ ∃ v : Fin k → ℂ, v ≠ 0 ∧ A *ᵥ v = z • v) ∧
    (¬ ∃ (P : (Mat 2)ˣ) (d : Fin 2 → ℂ), J = (P : Mat 2) * diagonal d * (↑P⁻¹ : Mat 2)) ∧
    (∀ (k : ℕ) (A : Mat k), aeval A A.charpoly = 0) :=
  ⟨fun _ => diag, fun _ => similar, fun _ => eigen, impossible, fun _ => Matrix.aeval_self_charpoly⟩

theorem sameDegree :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let f : ℝ[X] := (X-1)*(X-5)
    f.Monic ∧ f.natDegree = 2 ∧ aeval A f = 0 ∧ A.charpoly = (X-1)^2 ∧ f ≠ A.charpoly := by
  intro A f
  have hc : A.charpoly = (X-1)^2 := by simp [A, charpoly_one]
  refine ⟨by unfold f; monicity!, by unfold f; compute_degree!, by simp [f,A], hc, ?_⟩
  rw [hc]
  intro h
  have he := congrArg (eval (5 : ℝ)) h
  norm_num [f] at he

end
end Arche.Lessons.Astra.ClaimsLinCharpolyCayleyHamilton1.Careful
