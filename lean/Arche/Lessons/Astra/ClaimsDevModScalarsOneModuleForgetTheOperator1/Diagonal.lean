import Arche.Lessons.Astra.ClaimsDevModScalarsOneModuleForgetTheOperator1.Cyclic

namespace Arche.Lessons.Astra.ClaimsDevModScalarsOneModuleForgetTheOperator1.Diagonal

open Module Polynomial
noncomputable section

abbrev Mat := Matrix (Fin 3) (Fin 3) ℚ

def T : Mat := !![1, 0, 0; 0, 1, 0; 0, 0, 2]

def sheet : Submodule ℚ Mat where
  carrier := {A | A*T = T*A}
  zero_mem' := by simp
  add_mem' := by
    intro A B ha hb
    change A*T = T*A at ha
    change B*T = T*B at hb
    change (A+B)*T = T*(A+B)
    rw [add_mul, mul_add, ha, hb]
  smul_mem' := by
    intro c A ha
    change A*T = T*A at ha
    change (c • A)*T = T*(c • A)
    rw [smul_mul_assoc, mul_smul_comm, ha]

lemma block (A : Mat) :
    A ∈ sheet ↔ A 0 2 = 0 ∧ A 1 2 = 0 ∧ A 2 0 = 0 ∧ A 2 1 = 0 := by
  change A*T = T*A ↔ _
  constructor
  · intro e
    have cell (i j : Fin 3) := congrArg (fun M : Mat => M i j) e
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := cell 0 2
      norm_num [T, Matrix.mul_apply, Fin.sum_univ_three] at h
      linarith
    · have h := cell 1 2
      norm_num [T, Matrix.mul_apply, Fin.sum_univ_three] at h
      linarith
    · have h := cell 2 0
      norm_num [T, Matrix.mul_apply, Fin.sum_univ_three] at h
      linarith
    · have h := cell 2 1
      norm_num [T, Matrix.mul_apply, Fin.sum_univ_three] at h
      linarith
  · rintro ⟨a,b,c,d⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T, Matrix.mul_apply, Fin.sum_univ_three,a,b,c,d,mul_comm]

def fill (x : Fin 5 → ℚ) : Mat :=
  !![x 0, x 1, 0; x 2, x 3, 0; 0, 0, x 4]

def params : (Fin 5 → ℚ) ≃ₗ[ℚ] sheet where
  toFun x := ⟨fill x, (block _).mpr (by simp [fill])⟩
  invFun A := ![A.val 0 0, A.val 0 1, A.val 1 0, A.val 1 1, A.val 2 2]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv A := by
    obtain ⟨a,b,c,d⟩ := (block _).mp A.property
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [fill,a,b,c,d]
  map_add' x y := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [fill]
  map_smul' c x := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [fill]

lemma twice (S : Mat) :
    (∀ A : Mat, A*T = T*A → S*A = A*S) ↔
      ∃ a b : ℚ, S = !![a,0,0;0,a,0;0,0,b] := by
  constructor
  · intro h
    obtain ⟨a,b,c,d⟩ := (block _).mp (show S ∈ sheet from h T rfl)
    have h1 := h (fill ![0,1,0,0,0]) ((block _).mpr (by simp [fill]))
    have h2 := h (fill ![0,0,1,0,0]) ((block _).mpr (by simp [fill]))
    have e := congrArg (fun M : Mat => M 0 0) h1
    have f := congrArg (fun M : Mat => M 0 1) h1
    have g := congrArg (fun M : Mat => M 0 0) h2
    simp [fill,Matrix.mul_apply,Fin.sum_univ_three] at e f g
    refine ⟨S 0 0, S 2 2, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a,b,c,d,e,f,g]
  · rintro ⟨a,b,rfl⟩ A e
    obtain ⟨r,s,t,u⟩ := (block A).mp e
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_three,r,s,t,u,mul_comm]

/-- Claim m11. The cyclic case and the rational diagonal example. -/
theorem certificate :
    (∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (T S : End K V), (minpoly K T).natDegree = finrank K V →
      S*T = T*S → ∃ p : K[X], S = aeval T p) ∧
    (∀ A, A ∈ sheet ↔ A*T = T*A) ∧ finrank ℚ sheet = 5 ∧
    (∀ S : Mat, (∀ A : Mat, A*T = T*A → S*A = A*S) ↔
      ∃ a b : ℚ, S = !![a,0,0;0,a,0;0,0,b]) := by
  exact ⟨@Cyclic.certificate, fun _ => Iff.rfl,
    params.finrank_eq.symm.trans (finrank_fin_fun ℚ), twice⟩

end
end Arche.Lessons.Astra.ClaimsDevModScalarsOneModuleForgetTheOperator1.Diagonal
