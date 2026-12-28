import Mathlib

namespace Arche.Lessons.Astra.ClaimsLinCharpolyCayleyHamilton2.Table

open Matrix Polynomial Module
noncomputable section

def turn (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ]

private theorem two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A^2 - A.trace • A + A.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  have h := A.aeval_self_charpoly
  rw [charpoly_fin_two, map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C, aeval_C,
    ← Algebra.smul_def, Algebra.algebraMap_eq_smul_one] at h
  exact h

theorem rotation (φ : ℝ) : turn φ ^ 2 = (2 * Real.cos φ) • turn φ - 1 := by
  have d : (turn φ).det = 1 := by
    simp [turn,det_fin_two]
    nlinarith [Real.sin_sq_add_cos_sq φ]
  have tr : (turn φ).trace = 2 * Real.cos φ := by simp [turn, trace, Fin.sum_univ_two, two_mul]
  have h := two (turn φ)
  rw [d,tr,one_smul] at h
  rw [← sub_eq_zero]
  convert h using 2
  abel

theorem reflection (A : Matrix (Fin 2) (Fin 2) ℝ) (tr : A.trace = 0) (d : A.det = -1) :
    A ^ 2 = 1 := by
  have h := two A
  rw [tr,d,zero_smul,sub_zero,neg_smul,one_smul,← sub_eq_add_neg] at h
  exact sub_eq_zero.mp h

theorem projection {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (dim : finrank ℝ V = 3) (P : Module.End ℝ V) (hp : P * P = P)
    (rank : finrank ℝ (LinearMap.range P) = 2) :
    P.charpoly = X*(X-1)^2 ∧ P*(P-1) = 0 ∧ P*(P-1)^2 = 0 := by
  have proj : LinearMap.IsProj (LinearMap.range P) P := by
    refine ⟨fun x => ⟨x,rfl⟩,?_⟩
    rintro _ ⟨x,rfl⟩
    exact DFunLike.congr_fun hp x
  have im : ∀ x ∈ LinearMap.range P, P x ∈ LinearMap.range P := fun x _ => proj.map_mem x
  have ker : ∀ x ∈ LinearMap.ker P, P x ∈ LinearMap.ker P := by
    intro x h
    rw [LinearMap.mem_ker.mp h]
    exact Submodule.zero_mem _
  have one : P.restrict im = 1 := by
    ext x
    exact proj.map_id x x.property
  have zero : P.restrict ker = 0 := by
    ext x
    exact LinearMap.mem_ker.mp x.property
  have d := P.finrank_range_add_finrank_ker
  rw [dim,rank] at d
  have k : finrank ℝ (LinearMap.ker P) = 1 := by omega
  have short : P*(P-1) = 0 := by rw [mul_sub,hp,mul_one,sub_self]
  refine ⟨?_,short,by rw [sq,← mul_assoc,short,zero_mul]⟩
  rw [LinearMap.charpoly_eq_charpoly_restrict_mul_of_isCompl proj.isCompl im ker,one,zero,
    LinearMap.charpoly_one, LinearMap.charpoly_zero,rank,k,pow_one,mul_comm]

def mult (a b : ℚ) : Matrix (Fin 2) (Fin 2) ℚ := !![a, 2*b; b, a]
def value (v : Fin 2 → ℚ) : ℝ := v 0 + v 1 * Real.sqrt 2

theorem quadratic :
    Function.Injective value ∧
    ∀ a b : ℚ, (∀ v, value (mult a b *ᵥ v) = (a + b * Real.sqrt 2) * value v) ∧
      (mult a b).charpoly = X^2 - C (2*a)*X + C (a^2 - 2*b^2) := by
  constructor
  · intro x y he
    unfold value at he
    have e : y 1 = x 1 := by
      by_contra h
      apply irrational_sqrt_two.ne_rat ((x 0-y 0)/(y 1-x 1))
      push_cast
      apply (eq_div_iff (sub_ne_zero.mpr (by exact_mod_cast h))).mpr
      linarith
    rw [e] at he
    have f : x 0 = y 0 := by exact_mod_cast add_right_cancel he
    funext i
    fin_cases i
    exacts [f,e.symm]
  intro a b
  constructor
  · intro v
    simp [value,mult,mulVec,dotProduct,Fin.sum_univ_two]
    ring_nf
    norm_num
  · rw [charpoly_fin_two]
    rw [show (mult a b).trace = 2*a by simp [mult,trace,Fin.sum_univ_two,two_mul]]
    congr 2
    simp [mult,det_fin_two]
    ring

theorem table :
    (∀ (φ : ℝ), turn φ ^ 2 = (2 * Real.cos φ) • turn φ - 1) ∧
    (∀ (A : Matrix (Fin 2) (Fin 2) ℝ), A.trace = 0 → A.det = -1 → A ^ 2 = 1) ∧
    (∀ {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (_dim : finrank ℝ V = 3) (P : Module.End ℝ V) (_hp : P * P = P)
    (_rank : finrank ℝ (LinearMap.range P) = 2), P.charpoly = X*(X-1)^2 ∧ P*(P-1) = 0 ∧ P*(P-1)^2 = 0) ∧
    (Function.Injective value ∧
    ∀ a b : ℚ, (∀ v, value (mult a b *ᵥ v) = (a + b * Real.sqrt 2) * value v) ∧
      (mult a b).charpoly = X^2 - C (2*a)*X + C (a^2 - 2*b^2)) :=
  ⟨rotation,reflection,projection,quadratic⟩

end
end Arche.Lessons.Astra.ClaimsLinCharpolyCayleyHamilton2.Table
