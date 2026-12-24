import Arche.Lessons.CliffordAlgebras.Small
import Arche.Lessons.NoncommutativeRings.Wedderburn

/-! Certificate for `ring.clifford.modules.proof`: the real dimensions of the modules over `C_n`,
and the sizes of anticommuting real matrices with the square `-1`. -/

namespace Arche.Lessons.CliffordAlgebras.Modules

open CliffordAlgebra Module Universal SharedA Defs Periodicity CliffordAlgebras.Small
open scoped TensorProduct Quaternion Matrix.Module
open NoncommutativeRings.Wedderburn (Blocks)

/-- The numbers `d_n`. -/
def d : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 4
  | 4 => 8
  | 5 => 8
  | 6 => 8
  | 7 => 8
  | n + 8 => 16 * d n

/-- There is a module over `C_n` whose real dimension is `m`. -/
def HasModule (n m : ℕ) : Prop :=
  ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℝ M) (_ : Module (C n) M)
    (_ : IsScalarTower ℝ (C n) M), finrank ℝ M = m

/-- There are `n` anticommuting real `m × m` matrices with the square `-1`. -/
def HasMatrices (n m : ℕ) : Prop :=
  ∃ J : Fin n → Matrix (Fin m) (Fin m) ℝ, (∀ i, J i * J i = -1) ∧
    ∀ i l, i ≠ l → J i * J l = -(J l * J i)

/-! ### Step 1: modules and matrices -/

theorem module_iff_matrices {n m : ℕ} (hm : 1 ≤ m) : HasModule n m ↔ HasMatrices n m := by
  constructor
  · rintro ⟨M, _, _, _, _, h⟩
    have : FiniteDimensional ℝ M := FiniteDimensional.of_finrank_pos (by omega)
    let b : Basis (Fin m) ℝ M := finBasisOfFinrankEq ℝ M h
    let F : C n →ₐ[ℝ] Matrix (Fin m) (Fin m) ℝ :=
      (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp (Algebra.lsmul ℝ ℝ M)
    refine ⟨fun i => F (e i), fun i => ?_, fun i l hil => ?_⟩
    · rw [← map_mul, e_sq, map_neg, map_one]
    · rw [← map_mul, e_anticomm hil, map_neg, map_mul]
  · rintro ⟨J, sq, anti⟩
    obtain ⟨F, -⟩ := lift_C J sq anti
    let inst : Module (C n) (Fin m → ℝ) := Module.compHom (Fin m → ℝ) F.toRingHom
    have act : ∀ (x : C n) (v : Fin m → ℝ), x • v = Matrix.mulVec (F x) v := fun _ _ => rfl
    refine ⟨Fin m → ℝ, inferInstance, inferInstance, inst, ⟨fun r x v => ?_⟩, by simp⟩
    rw [act, act, map_smul, Matrix.smul_mulVec]

/-! ### Step 2: simple modules -/

section Blocks
variable {A D : Type} [Ring A] [Algebra ℝ A] [DivisionRing D] [Algebra ℝ D] {k l : ℕ}

/-- The Wedderburn decomposition given by an isomorphism with `M_l(D)ᵏ`. -/
def toBlocks (hl : 0 < l) (T : A ≃ₐ[ℝ] (Fin k → Mat l D)) : Blocks A where
  k := k
  D := fun _ => D
  d := fun _ => l
  div := fun _ => inferInstance
  pos := fun _ => ⟨hl.ne'⟩
  e := T.toRingEquiv

lemma scalar_mulVec (T : A ≃ₐ[ℝ] (Fin k → Mat l D)) (i : Fin k) (r : ℝ) (v : Fin l → D) :
    Matrix.mulVec (T (algebraMap ℝ A r) i) v = r • v := by
  rw [AlgEquiv.commutes, Pi.algebraMap_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
    Matrix.one_mulVec]

/-- Every simple module is a column space `Dˡ`, so its real dimension is `δ l`. -/
theorem finrank_simple [FiniteDimensional ℝ D] (hl : 0 < l) (T : A ≃ₐ[ℝ] (Fin k → Mat l D)) (M : Type*)
    [AddCommGroup M] [Module ℝ M] [Module A M] [IsScalarTower ℝ A M] [IsSimpleModule A M] :
    finrank ℝ M = finrank ℝ D * l := by
  obtain ⟨i, ⟨E⟩, -⟩ := (toBlocks hl T).classify M
  let i' : Fin k := i
  let E' : (Fin l → D) ≃ₗ[ℝ] M :=
    { toFun := fun v => E v
      invFun := fun m => E.symm m
      left_inv := fun v => E.symm_apply_apply v
      right_inv := fun m => E.apply_symm_apply m
      map_add' := fun v w => E.map_add v w
      map_smul' := fun r v => by
        have h := E.map_smul (algebraMap ℝ A r) v
        rw [algebraMap_smul] at h
        rw [RingHom.id_apply, ← h]
        congr 1
        exact (scalar_mulVec T i' r v).symm }
  rw [← E'.finrank_eq, finrank_pi_fintype]
  simp [mul_comm]

/-- Every module of finite dimension is a sum of simple ones, so `δ l` divides its dimension. -/
theorem dvd_finrank [FiniteDimensional ℝ D] (hl : 0 < l) (T : A ≃ₐ[ℝ] (Fin k → Mat l D)) (M : Type)
    [AddCommGroup M] [Module ℝ M] [Module A M] [IsScalarTower ℝ A M] [FiniteDimensional ℝ M] :
    finrank ℝ D * l ∣ finrank ℝ M := by
  have := (toBlocks hl T).allModules M
  have : Module.Finite A M := Module.Finite.of_restrictScalars_finite ℝ A M
  obtain ⟨N, S, E, hS⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp A M
  let E' : M ≃ₗ[A] ∀ i, S i := E.trans (DFinsupp.linearEquivFunOnFintype (R := A))
  have fin : ∀ i, FiniteDimensional ℝ (S i) := fun i =>
    FiniteDimensional.of_injective ((S i).subtype.restrictScalars ℝ) Subtype.val_injective
  rw [(E'.restrictScalars ℝ).finrank_eq, finrank_pi_fintype,
    Finset.sum_congr rfl fun i _ => finrank_simple hl T (S i)]
  simp

/-- A sum of `t` copies of a column space has the dimension `δ l t`. -/
theorem exists_module (T : A ≃ₐ[ℝ] (Fin k → Mat l D)) (i : Fin k) (t : ℕ)
    [FiniteDimensional ℝ D] :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℝ M) (_ : Module A M)
      (_ : IsScalarTower ℝ A M), finrank ℝ M = finrank ℝ D * l * t := by
  let inst : Module A (Fin l → D) :=
    Module.compHom (Fin l → D) ((Pi.evalRingHom (fun _ => Mat l D) i).comp T.toRingEquiv.toRingHom)
  have act : ∀ (x : A) (v : Fin l → D), x • v = Matrix.mulVec (T x i) v := fun _ _ => rfl
  have tow : IsScalarTower ℝ A (Fin l → D) := ⟨fun r x v => by
    rw [act, act, map_smul, Pi.smul_apply, Matrix.smul_mulVec]⟩
  refine ⟨Fin t → Fin l → D, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  rw [finrank_pi_fintype, finrank_pi_fintype]
  simp; ring

end Blocks

/-- `A` is `M_l(D)` or `M_l(D)²` for a division algebra `D` of real dimension `δ`, and `δ l = c`. -/
def HasForm (A : Type) [Ring A] [Algebra ℝ A] (c : ℕ) : Prop :=
  ∃ (D : Type) (_ : DivisionRing D) (_ : Algebra ℝ D) (_ : FiniteDimensional ℝ D) (l : ℕ),
    0 < l ∧ finrank ℝ D * l = c ∧
      (Nonempty (A ≃ₐ[ℝ] Mat l D) ∨ Nonempty (A ≃ₐ[ℝ] Mat l D × Mat l D))

/-- Both cases as a power `M_l(D)ᵏ` with `k ≥ 1`. -/
lemma HasForm.pow {A : Type} [Ring A] [Algebra ℝ A] {c : ℕ} (h : HasForm A c) :
    ∃ (D : Type) (_ : DivisionRing D) (_ : Algebra ℝ D) (_ : FiniteDimensional ℝ D) (l k : ℕ),
      0 < l ∧ finrank ℝ D * l = c ∧ ∃ _ : Fin k, Nonempty (A ≃ₐ[ℝ] (Fin k → Mat l D)) := by
  obtain ⟨D, _, _, _, l, hl, hc, T | T⟩ := h
  · obtain ⟨T⟩ := T
    exact ⟨D, _, _, ‹_›, l, 1, hl, hc, 0,
      ⟨T.trans (AlgEquiv.funUnique ℝ (Fin 1) (Mat l D)).symm⟩⟩
  · obtain ⟨T⟩ := T
    exact ⟨D, _, _, ‹_›, l, 2, hl, hc, 0, ⟨T.trans (AlgEquiv.ofCommutes
      (RingEquiv.piFinTwo fun _ => Mat l D).symm
      (fun r => by ext i : 1; fin_cases i <;> rfl))⟩⟩

/-- `D` as `M_1(D)`. -/
noncomputable def one (D : Type) [Ring D] [Algebra ℝ D] : D ≃ₐ[ℝ] Mat 1 D :=
  (Matrix.uniqueAlgEquiv (R := ℝ) (m := Fin 1) (A := D)).symm

/-- `C_n` has this form with `δ l = d_n`: the table, and `C_{n+8} ≅ M_16(C_n)`. -/
theorem hasForm : ∀ n, HasForm (C n) (d n)
  | 0 => by
    obtain ⟨T⟩ := small.1.1
    exact ⟨ℝ, inferInstance, inferInstance, inferInstance, 1, one_pos, by simp [d],
      .inl ⟨T.trans (one ℝ)⟩⟩
  | 1 => by
    obtain ⟨T⟩ := small.2.1.1
    exact ⟨ℂ, inferInstance, inferInstance, inferInstance, 1, one_pos,
      by simp [d, Complex.finrank_real_complex], .inl ⟨T.trans (one ℂ)⟩⟩
  | 2 => by
    obtain ⟨T⟩ := small.2.2.1.1
    exact ⟨ℍ[ℝ], inferInstance, inferInstance, inferInstance, 1, one_pos,
      by simp [d, Quaternion.finrank_eq_four], .inl ⟨T.trans (one ℍ[ℝ])⟩⟩
  | 3 => by
    obtain ⟨T⟩ := small.2.2.2.1.1
    exact ⟨ℍ[ℝ], inferInstance, inferInstance, inferInstance, 1, one_pos,
      by simp [d, Quaternion.finrank_eq_four],
      .inr ⟨T.trans (AlgEquiv.prodCongr (one ℍ[ℝ]) (one ℍ[ℝ]))⟩⟩
  | 4 => ⟨ℍ[ℝ], inferInstance, inferInstance, inferInstance, 2, two_pos,
      by simp [d, Quaternion.finrank_eq_four], .inl small.2.2.2.2.1.1⟩
  | 5 => ⟨ℂ, inferInstance, inferInstance, inferInstance, 4, four_pos,
      by simp [d, Complex.finrank_real_complex], .inl small.2.2.2.2.2.1.1⟩
  | 6 => ⟨ℝ, inferInstance, inferInstance, inferInstance, 8, by norm_num,
      by simp [d], .inl small.2.2.2.2.2.2.1.1⟩
  | 7 => ⟨ℝ, inferInstance, inferInstance, inferInstance, 8, by norm_num,
      by simp [d], .inr small.2.2.2.2.2.2.2.1.1⟩
  | n + 8 => by
    obtain ⟨T⟩ := (periodicity n).2.2.1
    obtain ⟨D, _, _, _, l, hl, hc, h⟩ := hasForm n
    refine ⟨D, _, _, ‹_›, 16 * l, by omega, by rw [d, ← hc]; ring, ?_⟩
    rcases h with S | S
    · obtain ⟨S⟩ := S
      exact .inl ⟨T.trans <| S.mapMatrix.trans (matMat D 16 l)⟩
    · obtain ⟨S⟩ := S
      let P : Mat 16 (Mat l D × Mat l D) ≃ₐ[ℝ] Mat 16 (Mat l D) × Mat 16 (Mat l D) :=
        (tensorMat (Mat l D × Mat l D) 16).symm.trans <|
          (prodTensor (Mat l D) (Mat l D) (Mat 16 ℝ)).trans <|
            AlgEquiv.prodCongr (tensorMat (Mat l D) 16) (tensorMat (Mat l D) 16)
      exact .inr ⟨T.trans <| S.mapMatrix.trans <| P.trans <|
        AlgEquiv.prodCongr (matMat D 16 l) (matMat D 16 l)⟩

/-- All simple modules over `C_n` have the real dimension `d_n`. -/
theorem finrank_simple_C (n : ℕ) (M : Type*) [AddCommGroup M] [Module ℝ M] [Module (C n) M]
    [IsScalarTower ℝ (C n) M] [IsSimpleModule (C n) M] : finrank ℝ M = d n := by
  obtain ⟨D, _, _, _, l, k, hl, hc, -, ⟨T⟩⟩ := (hasForm n).pow
  rw [finrank_simple hl T M, hc]

/-! ### Step 3: all dimensions -/

theorem dvd_iff_module {n m : ℕ} (hm : 1 ≤ m) : d n ∣ m ↔ HasModule n m := by
  obtain ⟨D, _, _, _, l, k, hl, hc, i, ⟨T⟩⟩ := (hasForm n).pow
  rw [← hc]
  constructor
  · rintro ⟨t, rfl⟩
    exact exists_module T i t
  · rintro ⟨M, _, _, _, _, rfl⟩
    have : FiniteDimensional ℝ M := FiniteDimensional.of_finrank_pos (by omega)
    exact dvd_finrank hl T M

/-- The criterion for matrices alone. -/
theorem matrices_iff {n m : ℕ} (hm : 1 ≤ m) : HasMatrices n m ↔ d n ∣ m :=
  (module_iff_matrices hm).symm.trans (dvd_iff_module hm).symm

/-- **`ring.clifford.modules.proof`**. For `m ≥ 1` and `n ≥ 0` the three statements are
equivalent: `d_n ∣ m`; there is a module over `C_n` of real dimension `m`; there are `n`
anticommuting real `m × m` matrices with the square `-1`. -/
theorem modules (n m : ℕ) (hm : 1 ≤ m) :
    [d n ∣ m,
     ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℝ M) (_ : Module (C n) M)
      (_ : IsScalarTower ℝ (C n) M), finrank ℝ M = m,
     ∃ J : Fin n → Matrix (Fin m) (Fin m) ℝ, (∀ i, J i * J i = -1) ∧
      ∀ i l, i ≠ l → J i * J l = -(J l * J i)].TFAE := by
  tfae_have 1 ↔ 2 := dvd_iff_module hm
  tfae_have 2 ↔ 3 := module_iff_matrices hm
  tfae_finish

end Arche.Lessons.CliffordAlgebras.Modules
