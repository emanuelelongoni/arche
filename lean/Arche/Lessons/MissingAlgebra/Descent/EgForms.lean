import Arche.Lessons.MissingAlgebra.Descent.EgFormsAlgebras
import Arche.Lessons.MissingAlgebra.Descent.EgFormsSpaces
import Arche.Lessons.NoncommutativeRings.Frobenius
import Mathlib.LinearAlgebra.QuadraticForm.AlgClosed

/-! The examples of forms: vector spaces, quadratic forms, matrix algebras and quaternions. -/

open scoped TensorProduct Matrix ComplexConjugate Quaternion
open Module PiTensorProduct Complex

namespace Arche.Lessons.MissingAlgebra.Descent.EgForms

set_option autoImplicit false

open VectorSpaces TensorPowers Descent.Forms EgFormsBase EgFormsSpaces EgFormsAlgebras EgConjugation

/-! ### The quaternions as matrices -/

/-- The matrix `a`. -/
def aMat : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]

/-- The matrix `a` as an invertible matrix. -/
def a : GL (Fin 2) ℂ where
  val := aMat
  inv := !![0, 1; -1, 0]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [aMat]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [aMat]

/-- `a ā = -1`. -/
theorem a_conj : a.1 * (conjAe • a : GL (Fin 2) ℂ).1 = -1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, gl_smul, gl_smul]
  fin_cases i <;> fin_cases j <;> simp [a, aMat]

/-- The quaternions as matrices with complex entries. -/
def basisQ : QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) ℂ) (-1 : ℝ) (0 : ℝ) (-1 : ℝ) where
  i := !![I, 0; 0, -I]
  j := aMat
  k := !![0, -I; -I, 0]
  i_mul_i := by ext i j; fin_cases i <;> fin_cases j <;> simp
  j_mul_j := by ext i j; fin_cases i <;> fin_cases j <;> simp [aMat]
  i_mul_j := by ext i j; fin_cases i <;> fin_cases j <;> simp [aMat]
  j_mul_i := by ext i j; fin_cases i <;> fin_cases j <;> simp [aMat]

noncomputable def rho : ℍ[ℝ] →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ := basisQ.liftHom

theorem rho_apply (q : ℍ[ℝ]) :
    rho q = !![(q.re : ℂ) + q.imI * I, -q.imJ - q.imK * I; q.imJ - q.imK * I, q.re - q.imI * I] := by
  change basisQ.lift q = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [QuaternionAlgebra.Basis.lift, basisQ, aMat, Matrix.algebraMap_matrix_apply] <;> ring

/-- The matrices of quaternions are fixed by `x ↦ a x̄ a⁻¹`. -/
theorem rho_fixed (q : ℍ[ℝ]) : a.1 * (rho q).map conjAe * a⁻¹.1 = rho q := by
  have hi : a⁻¹.1 = !![0, 1; -1, 0] := rfl
  rw [rho_apply, hi]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a, aMat, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Fin.sum_univ_two] <;> ring

/-- `ℂ ⊗ ℍ = M₂(ℂ)`. -/
noncomputable def psiHom : ℂ ⊗[ℝ] ℍ[ℝ] →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  Algebra.TensorProduct.lift (Algebra.ofId ℂ _) rho fun z q => Algebra.commutes z (rho q)

theorem psiHom_tmul (z : ℂ) (q : ℍ[ℝ]) : psiHom (z ⊗ₜ q) = z • rho q :=
  (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans (Algebra.smul_def z (rho q)).symm

theorem psiHom_bijective : Function.Bijective psiHom := by
  have h1 : Function.Injective psiHom.toLinearMap := psiHom.toRingHom.injective
  have h2 : finrank ℂ (ℂ ⊗[ℝ] ℍ[ℝ]) = finrank ℂ (Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [finrank_baseChange, Quaternion.finrank_eq_four, finrank_matrix]; simp
  exact ⟨h1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h2).1 h1⟩

noncomputable def psi : ℂ ⊗[ℝ] ℍ[ℝ] ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ := AlgEquiv.ofBijective psiHom psiHom_bijective

theorem psi_natural (x : ℂ ⊗[ℝ] ℍ[ℝ]) :
    psi (natural _ conjAe x) = a.1 * (psi x).map conjAe * a⁻¹.1 := by
  change psiHom _ = _ * (psiHom x).map _ * _
  induction x with
  | tmul z q =>
    rw [natural_tmul, psiHom_tmul, psiHom_tmul]
    have : (z • rho q).map conjAe = conjAe z • (rho q).map conjAe := by ext i j; simp
    rw [this, Matrix.mul_smul, Matrix.smul_mul, rho_fixed]
  | add x y hx hy =>
    have : (psiHom x + psiHom y).map conjAe = (psiHom x).map conjAe + (psiHom y).map conjAe := by
      ext i j; simp
    rw [map_add, map_add, map_add, hx, hy, this, mul_add, add_mul]

noncomputable def phiQ : ℂ ⊗[ℝ] Matrix (Fin 2) (Fin 2) ℝ ≃ₗ[ℂ] ℂ ⊗[ℝ] ℍ[ℝ] :=
  ((mat ℝ ℂ 2).trans psi.symm).toLinearEquiv

theorem phiQ_isIso : IsIso (extS (L := ℂ) (matStr ℝ 2)) (extS (alg ℝ ℍ[ℝ])) phiQ := by
  rw [ext_alg, ext_alg, isIso_alg]
  exact map_mul ((mat ℝ ℂ 2).trans psi.symm)

/-- The quaternions as a form of `M₂(ℝ)`. -/
noncomputable def quat : Form ℂ (matStr ℝ 2) := Form.of (alg ℝ ℍ[ℝ]) ⟨_, phiQ_isIso⟩

/-- The cocycle of the quaternions at the conjugation is the conjugation with `a`. -/
theorem cocycle_quat : (cocycle phiQ phiQ_isIso).1 conjAe = conjHom a := by
  refine Subtype.ext (LinearEquiv.ext fun x => ?_)
  obtain ⟨y, rfl⟩ : ∃ y, natural _ conjAe y = x := ⟨_, nat_inv' conjAe x⟩
  rw [cocycle_apply, nat_inv]
  apply (mat ℝ ℂ 2).injective
  change _ = mat ℝ ℂ 2 (conjFun a _)
  rw [mat_conjFun, mat_natural]
  change mat ℝ ℂ 2 ((mat ℝ ℂ 2).symm (psi (natural _ conjAe (psi.symm (mat ℝ ℂ 2 y))))) = _
  rw [AlgEquiv.apply_symm_apply, psi_natural, AlgEquiv.apply_symm_apply]

/-- An algebra of dimension four over `ℝ` that is simple is `M₂(ℝ)` or the quaternions. -/
theorem two_algebras (A : Type) [Ring A] [Algebra ℝ A] (hs : IsSimpleRing A) (hd : finrank ℝ A = 4) :
    Nonempty (Matrix (Fin 2) (Fin 2) ℝ ≃ₐ[ℝ] A) ∨ Nonempty (ℍ[ℝ] ≃ₐ[ℝ] A) := by
  have hf : FiniteDimensional ℝ A := Module.finite_of_finrank_pos (by omega)
  have : IsArtinianRing A := IsArtinianRing.of_finite ℝ A
  obtain ⟨n, hn, D, _, _, _, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite ℝ A
  have h1 := e.toLinearEquiv.finrank_eq
  rw [hd, finrank_matrix, Fintype.card_fin] at h1
  rcases NoncommutativeRings.Frobenius.classify D with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
  · rw [f.toLinearEquiv.finrank_eq, finrank_self] at h1
    have : n = 2 := by nlinarith [sq_nonneg ((n : ℤ) - 2)]
    subst this
    exact Or.inl ⟨(e.trans f.mapMatrix).symm⟩
  · rw [f.toLinearEquiv.finrank_eq, Complex.finrank_real_complex] at h1
    have : n < 2 := by nlinarith
    interval_cases n <;> omega
  · rw [f.toLinearEquiv.finrank_eq, Quaternion.finrank_eq_four] at h1
    have : n = 1 := by nlinarith
    subst this
    exact Or.inr ⟨((e.trans f.mapMatrix).trans Matrix.uniqueAlgEquiv).symm⟩

theorem matrices_ne_quaternions : ¬ Nonempty (Matrix (Fin 2) (Fin 2) ℝ ≃ₐ[ℝ] ℍ[ℝ]) := by
  rintro ⟨e⟩
  let x : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
  have hx : x * x = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [x]
  have h := (map_mul e x x).symm.trans ((congrArg e hx).trans (map_zero e))
  have h1 : x = 0 := e.injective ((mul_self_eq_zero.1 h).trans (map_zero e).symm)
  have := congrFun (congrFun h1 0) 1
  simp [x] at this

/-- There are two forms of `M₂(ℝ)`. -/
theorem two_forms : Quotient.mk (formSetoid (matStr ℝ 2)) (self (L := ℂ) _) ≠ Quotient.mk _ quat ∧
    ∀ x : Quotient (formSetoid (L := ℂ) (matStr ℝ 2)), x = Quotient.mk _ (self _) ∨ x = Quotient.mk _ quat := by
  constructor
  · intro h
    exact matrices_ne_quaternions (exists_isIso_alg.1 (Quotient.exact h))
  · intro x
    induction x using Quotient.inductionOn with
    | _ W =>
    obtain ⟨A, _, _, hA, e, he⟩ := form_algebra W
    obtain ⟨-, h2, h3, -⟩ := (isForm_iff A).1 hA
    rcases two_algebras A h2 h3 with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
    · exact Or.inl (Quotient.sound ⟨_, he.trans ((isIso_alg f.symm.toLinearEquiv).2 (map_mul f.symm))⟩)
    · exact Or.inr (Quotient.sound ⟨_, he.trans ((isIso_alg f.symm.toLinearEquiv).2 (map_mul f.symm))⟩)

theorem card_two : Nat.card (H1 (ℂ ≃ₐ[ℝ] ℂ) (PGL ℂ 2)) = 2 := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (pglClass_bijective (K := ℝ) (L := ℂ) (n := 2))), Nat.card_eq_two_iff]
  refine ⟨_, _, two_forms.1, ?_⟩
  ext x
  simpa using two_forms.2 x

/-- The cocycle of the quaternions in `PGL₂(ℂ)`. -/
theorem quat_class : ∃ c : Cocycle (ℂ ≃ₐ[ℝ] ℂ) (PGL ℂ 2), c.1 conjAe = (a : PGL ℂ 2) ∧
    pglClass (Quotient.mk _ quat) = Quotient.mk _ c ∧
    ¬ ∃ b : Cocycle (ℂ ≃ₐ[ℝ] ℂ) (GL (Fin 2) ℂ), ∀ σ, ((b.1 σ : GL (Fin 2) ℂ) : PGL ℂ 2) = c.1 σ := by
  have hsymm : ∀ (σ : ℂ ≃ₐ[ℝ] ℂ) x, (pgl (K := ℝ) (L := ℂ) (n := 2)).symm (σ • x) = σ • (pgl (K := ℝ)).symm x :=
    fun σ x => by rw [MulEquiv.symm_apply_eq, pgl_smul, MulEquiv.apply_symm_apply]
  have hc : (pgl (K := ℝ) (L := ℂ) (n := 2)).symm ((cocycle phiQ phiQ_isIso).1 conjAe) = (a : PGL ℂ 2) := by
    rw [MulEquiv.symm_apply_eq, pgl_mk, cocycle_quat]
  refine ⟨mapCocycle (pgl (K := ℝ)).symm.toMonoidHom hsymm (cocycle phiQ phiQ_isIso), hc, ?_, ?_⟩
  · rw [pglClass, classOf_eq (matStr ℝ 2) quat phiQ phiQ_isIso]
    rfl
  · rintro ⟨b, hb⟩
    have h1 := (hb conjAe).trans hc
    obtain ⟨z, hz⟩ := QuotientGroup.eq.1 h1.symm
    have h2 : b.1 conjAe = a * Matrix.GeneralLinearGroup.scalar (Fin 2) z := by rw [hz]; group
    have h3 : b.1 1 = 1 := by
      have := b.2 1 1
      rw [one_mul, one_smul] at this
      exact left_eq_mul.1 this
    have hcc : conjAe * conjAe = 1 := AlgEquiv.ext fun z => Complex.conj_conj z
    have h4 := b.2 conjAe conjAe
    rw [hcc, h3, h2, smul_mul'] at h4
    have h5 := congrArg (fun g : GL (Fin 2) ℂ => g.1 0 0) h4
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, gl_smul] at h5
    simp [a, aMat] at h5
    rw [Complex.mul_conj] at h5
    have h6 := congrArg Complex.re h5
    simp only [Complex.one_re, Complex.neg_re, Complex.ofReal_re] at h6
    linarith [Complex.normSq_nonneg (z : ℂ)]

/-! ### The claims -/

universe u

/-- `fld.descent.eg-forms`, first part: a space without a structure has one form. -/
theorem noStructure {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (n : ℕ) :
    (∀ W W' : Form L (none (K := K) (Fin n → K)),
      finrank K W.W = n ∧ ∃ g : W.W ≃ₗ[K] W'.W, IsIso W.s W'.s g) ∧
    Nat.card (H1 (L ≃ₐ[K] L) (GL (Fin n) L)) = 1 ∧
    ∀ a : Cocycle (L ≃ₐ[K] L) Lˣ, ∃ b : Lˣ, ∀ σ, a.1 σ = b⁻¹ * σ • b :=
  ⟨one_form n, card_none (K := K) n, hilbert⟩

/-- `fld.descent.eg-forms`, second part: the forms of `x₁² + ⋯ + xₙ²`. -/
theorem quadraticForms (n : ℕ) :
    -- the symmetries over `ℂ`
    (∀ α : ℂ ⊗[ℝ] (Fin n → ℝ) ≃ₗ[ℂ] ℂ ⊗[ℝ] (Fin n → ℝ),
      α ∈ Aut (extS (L := ℂ) (sq n)) ↔ (toGL α).1ᵀ * (toGL α).1 = 1) ∧
    -- over `ℂ` all nondegenerate forms are isometric
    (∀ Q Q' : QuadraticForm ℂ (Fin n → ℂ), (QuadraticMap.associated (R := ℂ) Q).SeparatingLeft →
      (QuadraticMap.associated (R := ℂ) Q').SeparatingLeft → QuadraticMap.Equivalent Q Q') ∧
    -- the forms are the nondegenerate real forms in `n` variables
    (∀ W : Form ℂ (sq n), finrank ℝ W.W = n ∧ ∃ B : W.W →ₗ[ℝ] W.W →ₗ[ℝ] ℝ,
      W.s = strB B ∧ (∀ x y, B x y = B y x) ∧ ∀ x, (∀ y, B x y = 0) → x = 0) ∧
    (∀ B : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ, (∀ x y, B x y = B y x) →
      (∀ x, (∀ y, B x y = 0) → x = 0) → ∃ φ, IsIso (extS (L := ℂ) (sq n)) (extS (strB B)) φ) ∧
    -- they are listed by the number of negative signs
    (Function.Bijective fun s : Fin (n + 1) => Quotient.mk (formSetoid (sq n)) (signForm n s)) ∧
    Function.Bijective (orthClass n) ∧ Nat.card (H1 (ℂ ≃ₐ[ℝ] ℂ) (orth n)) = n + 1 ∧
    -- the isomorphism `φ` and the cocycle
    ∀ s : ℕ, (∀ x i, coord ℝ ℂ n (phi n s x) i = (if i.val < s then I else 1) * coord ℝ ℂ n x i) ∧
      IsIso (extS (L := ℂ) (sq n)) (extS (signForm n s).s) (phi n s) ∧
      ∃ a : Cocycle (ℂ ≃ₐ[ℝ] ℂ) (orth n),
        (a.1 conjAe).1.1 = Matrix.diagonal (fun i => if i.val < s then -1 else 1) ∧
        orthClass n (Quotient.mk _ (signForm n s)) = Quotient.mk _ a := by
  refine ⟨symmetries, QuadraticForm.equivalent_of_isAlgClosed, form_nondegenerate,
    nondegenerate_form (finrank_fin_fun ℝ), list_forms n, orthClass_bijective n, card_orth n, fun s =>
    ⟨fun x i => ?_, phi_isIso s, ?_⟩⟩
  · rw [phi_coord, fac]; split_ifs <;> rfl
  · obtain ⟨a, h, h'⟩ := orthClass_sign (n := n) s
    refine ⟨a, h.trans (congrArg _ (funext fun i => ?_)), h'⟩
    rw [sgn]; split_ifs <;> simp

/-- `fld.descent.eg-forms`, third part: the forms of `Mₙ(K)`. -/
theorem matrixAlgebras {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] (n : ℕ) [NeZero n] :
    -- the automorphisms are the conjugations and the group is `PGLₙ(L)`
    (∀ e : Matrix (Fin n) (Fin n) L ≃ₐ[L] Matrix (Fin n) (Fin n) L,
      ∃ g : GL (Fin n) L, ∀ x, e x = g.1 * x * g⁻¹.1) ∧
    (∃ e : PGL L n ≃* Aut (extS (L := L) (matStr K n)), (∀ (σ : L ≃ₐ[K] L) x, e (σ • x) = σ • e x) ∧
      ∀ (g : GL (Fin n) L) x, mat K L n ((e (g : PGL L n)).1 x) = g.1 * mat K L n x * g⁻¹.1) ∧
    Function.Bijective (pglClass (K := K) (L := L) (n := n)) ∧
    -- the forms are the central simple algebras of dimension `n²` that are split by `L`
    (∀ W : Form L (matStr K n), ∃ (A : Type u) (_ : Ring A) (_ : Algebra K A),
      (∃ φ, IsIso (extS (L := L) (matStr K n)) (extS (alg K A)) φ) ∧
        ∃ e : W.W ≃ₗ[K] A, IsIso W.s (alg K A) e) ∧
    (∀ (A : Type u) [Ring A] [Algebra K A], (∃ φ, IsIso (extS (L := L) (matStr K n)) (extS (alg K A)) φ) ↔
      Algebra.IsCentral K A ∧ IsSimpleRing A ∧ finrank K A = n ^ 2 ∧
        ∃ m : ℕ, Nonempty (L ⊗[K] A ≃ₐ[L] Matrix (Fin m) (Fin m) L)) ∧
    ∀ (A B : Type u) [Ring A] [Algebra K A] [Ring B] [Algebra K B],
      (∃ e, IsIso (alg K A) (alg K B) e) ↔ Nonempty (A ≃ₐ[K] B) :=
  ⟨NoncommutativeRings.SkolemNoether.inner, ⟨pgl, pgl_smul, fun g x => mat_conjFun g x⟩, pglClass_bijective,
    form_algebra, fun A _ _ => isForm_iff A, fun _ _ _ _ _ _ => exists_isIso_alg⟩

/-- `fld.descent.eg-forms`, last part: `M₂(ℝ)` and the quaternions. -/
theorem quaternionForm :
    IsIso (extS (L := ℂ) (matStr ℝ 2)) (extS (alg ℝ ℍ[ℝ])) phiQ ∧
    (Quotient.mk (formSetoid (matStr ℝ 2)) (self (L := ℂ) _) ≠ Quotient.mk _ quat ∧
      ∀ x : Quotient (formSetoid (L := ℂ) (matStr ℝ 2)),
        x = Quotient.mk _ (self _) ∨ x = Quotient.mk _ quat) ∧
    Nat.card (H1 (ℂ ≃ₐ[ℝ] ℂ) (PGL ℂ 2)) = 2 ∧
    a.1 = !![0, -1; 1, 0] ∧ a.1 * a.1.map conjAe = -1 ∧
    ∃ c : Cocycle (ℂ ≃ₐ[ℝ] ℂ) (PGL ℂ 2), c.1 conjAe = (a : PGL ℂ 2) ∧
      pglClass (Quotient.mk _ quat) = Quotient.mk _ c ∧
      ¬ ∃ b : Cocycle (ℂ ≃ₐ[ℝ] ℂ) (GL (Fin 2) ℂ), ∀ σ, ((b.1 σ : GL (Fin 2) ℂ) : PGL ℂ 2) = c.1 σ :=
  ⟨phiQ_isIso, two_forms, card_two, rfl, a_conj, quat_class⟩

/-- `fld.descent.eg-forms`: the four parts together. -/
theorem egForms : type_of% @noStructure.{u} ∧ type_of% @quadraticForms ∧ type_of% @matrixAlgebras.{u} ∧
    type_of% quaternionForm :=
  ⟨@noStructure, @quadraticForms, @matrixAlgebras, quaternionForm⟩

end Arche.Lessons.MissingAlgebra.Descent.EgForms
