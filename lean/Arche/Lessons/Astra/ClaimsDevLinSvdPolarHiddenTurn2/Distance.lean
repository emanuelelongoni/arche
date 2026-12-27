import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinSvdPolarHiddenTurn2.Distance

open Matrix
noncomputable section
abbrev M := Matrix (Fin 3) (Fin 3) ℝ
def orth (B : M) := Bᵀ * B = 1
def D : M := !![4,0,0;0,1,0;0,0,0]
def J : M := !![1,0,0;0,1,0;0,0,-1]
def cost (A Q : M) := ∑ i, ∑ j, (A i j - Q i j)^2

lemma tr (A Q : M) : cost A Q = trace ((A-Q)ᵀ * (A-Q)) := by
  simp [cost,trace,Matrix.mul_apply,pow_two]
  exact Finset.sum_comm

lemma orth.flip {U : M} (h : orth U) : orth Uᵀ := by
  unfold orth at *
  rw [transpose_transpose]
  exact mul_eq_one_comm.mp h

lemma orth.prod {U V : M} (h : orth U) (g : orth V) : orth (U*V) := by
  unfold orth at *
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, h, one_mul, g]

lemma invariant (A Q U V : M) (hu : orth U) (hv : orth V) :
    cost (U*A*Vᵀ) (U*Q*Vᵀ) = cost A Q := by
  unfold orth at hu hv
  rw [tr,tr,← sub_mul,← mul_sub,transpose_mul,transpose_transpose,transpose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᵀ U,hu,one_mul,trace_mul_comm,Matrix.mul_assoc,
    Matrix.mul_assoc, hv,mul_one]

lemma column (R : M) (hr : orth R) (j : Fin 3) :
    R 0 j^2 + R 1 j^2 + R 2 j^2 = 1 := by
  have e := congrArg (fun N : M => N j j) (show Rᵀ * R = 1 from hr)
  simpa [Matrix.mul_apply,Fin.sum_univ_three,pow_two] using e

lemma reduced (R : M) (hr : orth R) :
    10 ≤ cost D R ∧ (cost D R = 10 ↔ R = 1 ∨ R = J) := by
  have a := column R hr 0
  have b := column R hr 1
  have c := column R hr 2
  have le {x y z : ℝ} (e : x^2+y^2+z^2=1) : x ≤ 1 := by
    nlinarith [sq_nonneg y,sq_nonneg z]
  have l := le a
  have r : R 1 1 ≤ 1 := le (y := R 0 1) (z := R 2 1) (by linarith)
  have e : cost D R = 20 - 8 * R 0 0 - 2 * R 1 1 := by
    simp [cost,D,Fin.sum_univ_three]
    linarith
  rw [e]
  refine ⟨by linarith, ?_⟩
  constructor
  · intro h
    have h0 : R 0 0 = 1 := by linarith
    have h1 : R 1 1 = 1 := by linarith
    have z10 : R 1 0 = 0 := by nlinarith [sq_nonneg (R 2 0)]
    have z20 : R 2 0 = 0 := by nlinarith [sq_nonneg (R 1 0)]
    have z01 : R 0 1 = 0 := by nlinarith [sq_nonneg (R 2 1)]
    have z21 : R 2 1 = 0 := by nlinarith [sq_nonneg (R 0 1)]
    have f := column Rᵀ hr.flip 0
    have g := column Rᵀ hr.flip 1
    simp only [transpose_apply,h0,h1,z01,z10] at f g
    have z02 : R 0 2 = 0 := by nlinarith
    have z12 : R 1 2 = 0 := by nlinarith
    have s : (R 2 2 - 1) * (R 2 2 + 1) = 0 := by rw [z02,z12] at c; linarith
    rcases mul_eq_zero.mp s with s|s
    · left
      have q : R 2 2 = 1 := by linarith
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h0,h1,q,z10,z20,z01,z21,z02,z12]
    · right
      have q : R 2 2 = -1 := by linarith
      ext i j
      fin_cases i <;> fin_cases j <;> simp [J,h0,h1,q,z10,z20,z01,z21,z02,z12]
  · rintro (rfl|rfl) <;> norm_num [J]

theorem least_distance (A U V : M) (hu : orth U) (hv : orth V) (svd : A = U * D * Vᵀ) :
    IsLeast {d : ℝ | ∃ Q, orth Q ∧ cost A Q = d} 10 ∧
    U * Vᵀ ≠ U * J * Vᵀ ∧
    ∀ Q, (orth Q ∧ cost A Q = 10) ↔ Q = U * Vᵀ ∨ Q = U * J * Vᵀ := by
  subst A
  have hj : orth J := by
    unfold orth
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [J,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply]
  have hi : orth 1 := by simp [orth]
  have u : U * Uᵀ = 1 := mul_eq_one_comm.mp hu
  have v : V * Vᵀ = 1 := mul_eq_one_comm.mp hv
  have pull (Q : M) : U * (Uᵀ * Q * V) * Vᵀ = Q := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,u,one_mul,Matrix.mul_assoc,v,mul_one]
  have one : cost (U*D*Vᵀ) (U*Vᵀ) = 10 := by
    simpa using (invariant D 1 U V hu hv).trans ((reduced 1 hi).2.mpr (Or.inl rfl))
  refine ⟨⟨⟨_,hu.prod hv.flip,one⟩,?_⟩,?_,?_⟩
  · rintro _ ⟨Q,hq,rfl⟩
    have e := invariant D (Uᵀ*Q*V) U V hu hv
    rw [pull] at e
    rw [e]
    exact (reduced _ ((hu.flip.prod hq).prod hv)).1
  · intro h
    have ne : (1 : M) ≠ J := fun eq => by
      have := congrArg (fun B : M => B 2 2) eq
      norm_num [J] at this
    apply ne
    have eq := congrArg (fun B : M => Uᵀ * B * V) h
    change Uᵀ * (U*Vᵀ) * V = Uᵀ * (U*J*Vᵀ) * V at eq
    unfold orth at hu hv
    simpa only [Matrix.mul_assoc,hv,mul_one,← Matrix.mul_assoc Uᵀ U,hu,one_mul] using eq
  · intro Q
    constructor
    · rintro ⟨hq,hc⟩
      have e := invariant D (Uᵀ*Q*V) U V hu hv
      rw [pull,hc] at e
      have p := pull Q
      rcases (reduced _ ((hu.flip.prod hq).prod hv)).2.mp e.symm with h|h
      · rw [h,mul_one] at p; exact Or.inl p.symm
      · rw [h] at p; exact Or.inr p.symm
    · rintro (rfl|rfl)
      · exact ⟨hu.prod hv.flip,one⟩
      · exact ⟨(hu.prod hj).prod hv.flip,(invariant D J U V hu hv).trans
          ((reduced J hj).2.mpr (Or.inr rfl))⟩

end
end Arche.Lessons.Astra.ClaimsDevLinSvdPolarHiddenTurn2.Distance

