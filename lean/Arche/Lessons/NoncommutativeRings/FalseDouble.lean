import Mathlib

namespace Arche.Lessons.NoncommutativeRings.FalseDouble

open Module LinearMap Submodule
noncomputable section

variable (K : Type*) [Field K]
abbrev Mat := Matrix (Fin 2) (Fin 2) K

def upper : Subalgebra K (Mat K) where
  carrier := {A | A 1 0 = 0}
  add_mem' := by intro a b ha hb; exact (congrArg₂ (· + ·) ha hb).trans (zero_add _)
  mul_mem' := by
    intro a b ha hb
    change a 1 0 = 0 at ha
    change b 1 0 = 0 at hb
    change (a*b) 1 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  algebraMap_mem' := by intro x; simp [Algebra.algebraMap_eq_smul_one]

def comm (S : Set (Mat K)) : Set (Mat K) := {B | ∀ A ∈ S, B*A = A*B}

/-- ring.noncomm.false-double.witness -/
theorem witness :
    comm K (upper K) = Set.range (fun c : K => c • (1 : Mat K)) ∧
    comm K (comm K (upper K)) = Set.univ ∧ comm K (comm K (upper K)) ≠ ↑(upper K) := by
  have first : comm K (upper K) = Set.range (fun c : K => c • (1 : Mat K)) := by
    ext B
    constructor
    · intro h
      have d := h !![1,0;0,0] (show (0 : K) = 0 from rfl)
      have u := congrArg (fun A : Mat K => A 0 1) d
      have l := congrArg (fun A : Mat K => A 1 0) d
      simp [Matrix.mul_apply, Fin.sum_univ_two] at u l
      have e := congrArg (fun A : Mat K => A 0 1) (h !![0,1;0,0] rfl)
      simp [Matrix.mul_apply, Fin.sum_univ_two] at e
      refine ⟨B 0 0, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [← u,l,e]
    · rintro ⟨c,rfl⟩ A _
      rw [smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  have second : comm K (comm K (upper K)) = Set.univ := by
    rw [first]
    apply Set.eq_univ_of_forall
    rintro B _ ⟨c,rfl⟩
    rw [smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  refine ⟨first,second,fun eq => one_ne_zero (α := K) ?_⟩
  have hm : (!![0,0;1,0] : Mat K) ∈ (↑(upper K) : Set (Mat K)) := by rw [← eq,second]; trivial
  exact hm

end
end Arche.Lessons.NoncommutativeRings.FalseDouble
