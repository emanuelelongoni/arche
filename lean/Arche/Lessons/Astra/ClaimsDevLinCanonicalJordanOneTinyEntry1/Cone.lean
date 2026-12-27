import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalJordanOneTinyEntry1.Cone

open Matrix

abbrev M (K : Type*) := Matrix (Fin 2) (Fin 2) K
def shear {K : Type*} [Field K] (e : K) : M K := !![1,e;0,1]
noncomputable section

def surface (x y z : ℝ) : M ℝ := !![x,y;z,-x]

private theorem via {K : Type*} [Field K] {A B : M K} (P : M K)
    (h : P.det ≠ 0) (e : P * A = B * P) : IsConj A B :=
  ⟨(P.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr h)).unit,e⟩

private theorem normal (x y z : ℝ) (h : surface x y z ≠ 0) :
    IsConj (surface 0 (x^2 + y*z) 1) (surface x y z) := by
  -- The columns are v and Av. Try each coordinate vector, then their sum.
  have pair (a b : ℝ) (d : a*(z*a-x*b) - (x*a+y*b)*b ≠ 0) :
      IsConj (surface 0 (x^2 + y*z) 1) (surface x y z) := by
    apply via !![a,x*a+y*b;b,z*a-x*b]
    · simpa [det_fin_two,mul_comm] using d
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [surface, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  by_cases hz : z = 0
  · subst z
    by_cases hy : y = 0
    · subst y
      have hx : x ≠ 0 := by
        intro e
        apply h
        ext i j
        fin_cases i <;> fin_cases j <;> simp [surface,e]
      apply pair 1 1
      intro e
      apply hx
      linarith
    exact pair 0 1 (by simpa using hy)
  exact pair 1 0 (by simpa using hz)

private theorem zero_test (A : M ℝ) : IsConj A 0 ↔ A = 0 := by
  constructor
  · rintro ⟨P,h⟩
    apply P.isUnit.mul_right_inj.mp
    rw [h.eq,zero_mul,mul_zero]
  · rintro rfl
    exact IsConj.refl _

theorem certificate :
    (∀ {K : Type*} [Field K] (e : K), e ≠ 0 → IsConj (shear e) (shear 1)) ∧
    (∀ x y z : ℝ, surface x y z ^ 2 = (x^2+y*z) • (1 : M ℝ)) ∧
    (∀ c : ℝ, ∃ A : M ℝ, A ≠ 0 ∧ ∀ B : M ℝ, IsConj A B ↔
      B ≠ 0 ∧ ∃ x y z, B = surface x y z ∧ x^2+y*z = c) ∧
    surface 0 0 0 = 0 ∧ ∀ B : M ℝ, IsConj B 0 ↔ B = 0 := by
  refine ⟨?_,?_,?_,?_,zero_test⟩
  · intro K _ e he
    apply IsConj.symm
    apply via !![e,0;0,1]
    · simpa [det_fin_two] using he
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [shear, Matrix.mul_apply, Fin.sum_univ_two]
  · intro x y z
    ext i j
    fin_cases i <;> fin_cases j <;> simp [surface,sq,Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · intro c
    have hn : surface 0 c 1 ≠ 0 := fun e => by
      simpa [surface] using congrFun (congrFun e 1) 0
    refine ⟨surface 0 c 1,hn,fun B => ⟨fun h => ?_,?_⟩⟩
    · have nz : B ≠ 0 := by rintro rfl; exact hn ((zero_test _).mp h)
      have hd := isConj_iff_eq.mp (Matrix.detMonoidHom.map_isConj h)
      obtain ⟨P,hp⟩ := h
      have tr : B.trace = (surface 0 c 1).trace := by
        have e : B = P.val * surface 0 c 1 * (↑P⁻¹ : M ℝ) := by
          rw [hp.eq,mul_assoc,P.mul_inv,mul_one]
        rw [e,trace_mul_comm,← mul_assoc,P.inv_mul,one_mul]
      simp [trace,Fin.sum_univ_two,surface] at tr
      refine ⟨nz,B 0 0,B 0 1,B 1 0,?_,?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [surface]
        linarith
      · change (surface 0 c 1).det = B.det at hd
        simp [surface,det_fin_two] at hd
        nlinarith [congrArg (fun t : ℝ => B 0 0 * t) tr]
    · rintro ⟨nz,x,y,z,rfl,rfl⟩
      exact normal _ _ _ nz
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [surface]

end
end Arche.Lessons.Astra.ClaimsDevLinCanonicalJordanOneTinyEntry1.Cone
