import Mathlib
import Arche.Lessons.First.L2Tensors.Equation

namespace Arche.Lessons.Astra.ClaimsLinCharpolyCayleyHamilton2.Problems
open Arche.Lessons.First.L2Tensors.Equation Matrix Polynomial

def companion (s : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![s,-1;1,0]

lemma traceIdentity (x : ℂ) (hx : x ≠ 0) (s : ℤ) (hs : x+x⁻¹ = s) (m : ℕ) :
    x^m + (x⁻¹)^m = ((companion s ^ m).trace : ℂ) := by
  let A := companion s
  have sq : A^2 = s • A - 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A,companion,pow_two,Matrix.mul_apply,Fin.sum_univ_two]
    ring
  have recu (k : ℕ) : (A^(k+2)).trace = s*(A^(k+1)).trace - (A^k).trace := by
    rw [pow_add,sq,Matrix.mul_sub,Matrix.mul_smul,mul_one,← pow_succ,trace_sub,trace_smul]
    simp
  change _ = ((A ^ m).trace : ℂ)
  induction m using Nat.twoStepInduction with
  | zero => norm_num
  | one => simpa [A,companion,Matrix.trace,Fin.sum_univ_two] using hs
  | more k h₁ h₂ =>
    rw [recu]
    push_cast
    rw [← h₂,← h₁,← hs,pow_add,pow_add,pow_succ,pow_succ]
    linear_combination -(x^k+(x⁻¹)^k) * (mul_inv_cancel₀ hx)

lemma sylvester {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ)
    (Y : Matrix (Fin m) (Fin n) ℂ) (h : ¬∃ t, IsEigenvalue A t ∧ IsEigenvalue B t)
    (e : A * Y = Y * B) : Y = 0 := by
  have kill := poly_intertwine e A.charpoly
  rw [Matrix.aeval_self_charpoly,Matrix.zero_mul] at kill
  have unit : IsUnit (aeval B A.charpoly) := by
    by_contra bad
    rw [(IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic A.charpoly_monic] at bad
    obtain ⟨z,hz,r⟩ := spectrum.exists_mem_of_not_isUnit_aeval_prod bad
    exact h ⟨z,(isEigenvalue_iff_root A z).mpr r,(isEigenvalue_iff_root B z).mpr
      (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz)⟩
  obtain ⟨u,hu⟩ := unit
  calc
    Y = Y * ((u : Matrix (Fin n) (Fin n) ℂ) * (↑(u⁻¹) : Matrix (Fin n) (Fin n) ℂ)) := by rw [u.mul_inv, Matrix.mul_one]
    _ = 0 := by rw [← Matrix.mul_assoc,hu,← kill, Matrix.zero_mul]

theorem problems :
    (∀ (x : ℂ) (s : ℤ), x ≠ 0 → x + 1/x = s →
      (∀ m : ℕ, ∃ z : ℤ, x^m + 1/x^m = z) ∧ (s = 3 → x^6 + 1/x^6 = 322)) ∧
    (∀ {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (C : Matrix (Fin n) (Fin n) ℂ)
      (Y : Matrix (Fin m) (Fin n) ℂ), (¬∃ t, IsEigenvalue A t ∧ IsEigenvalue C t) →
      A * Y = Y * C → Y = 0) := by
  refine ⟨?_,fun A C Y => sylvester A C Y⟩
  intro x s hx h
  rw [one_div] at h
  constructor
  · intro m
    exact ⟨_,by simpa [one_div] using traceIdentity x hx s h m⟩
  rintro rfl
  have val : (companion 3 ^ 6).trace = 322 := by decide
  simpa [one_div,val] using traceIdentity x hx 3 h 6
end Arche.Lessons.Astra.ClaimsLinCharpolyCayleyHamilton2.Problems
