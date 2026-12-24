import TauCeti.Algebra.CrossedProduct.Injectivity
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.FieldTheory.Normal.Basic

/-! A crossed product keeps its class if the field is made larger. -/

open scoped TensorProduct MulOpposite
open Module TauCeti TauCeti.CrossedProduct

namespace Arche.Lessons.MissingAlgebra.Descent.LargerField

set_option autoImplicit false

universe u
variable {K L L' : Type u} [Field K] [Field L] [Algebra K L] [Field L'] [Algebra K L'] [Algebra L L']
  [IsScalarTower K L L']

/-- The factor set `c'(σ, τ) = c(σ|L, τ|L)` of the larger field. -/
noncomputable def inflate [Normal K L] (c : TwoCocycle K L) : TwoCocycle K L' :=
  c.comap (AlgEquiv.restrictNormalHom L) (algebraMap L L') fun g x => AlgEquiv.restrictNormal_commutes g L x

variable (L') in
/-- The module `P = L' ⊗_L A`, written with the factor `A` on the left. The left factor carries the
right action of `A`. -/
abbrev P (c : TwoCocycle K L) := CrossedProduct c ⊗[L] L'

variable (L') in
/-- The ring `B` of the endomorphisms of `P` as a right module over `A`. -/
abbrev B (c : TwoCocycle K L) := Module.End (CrossedProduct c)ᵐᵒᵖ (P L' c)

variable (c : TwoCocycle K L)

/-- The endomorphism `a ⊗ x ↦ α(a) ⊗ β(x)` of `P`. -/
noncomputable def endo (α : CrossedProduct c →+ CrossedProduct c) (β : L' →+ L')
    (h : ∀ (l : L) a x, (α (l • a) ⊗ₜ β x : P L' c) = α a ⊗ₜ β (l • x))
    (h' : ∀ a b, α (a * b) = α a * b) : B L' c where
  toFun := TensorProduct.liftAddHom
    { toFun := fun a =>
        { toFun := fun x => (α a ⊗ₜ β x : P L' c)
          map_zero' := by rw [map_zero, TensorProduct.tmul_zero]
          map_add' := fun x y => by rw [map_add, TensorProduct.tmul_add] }
      map_zero' := by ext x; change α 0 ⊗ₜ β x = 0; rw [map_zero, TensorProduct.zero_tmul]
      map_add' := fun a b => by
        ext x; change α (a + b) ⊗ₜ β x = α a ⊗ₜ β x + α b ⊗ₜ β x
        rw [map_add, TensorProduct.add_tmul] } h
  map_add' := map_add _
  map_smul' b x := by
    induction x using TensorProduct.inductionOn with
    | tmul a x => exact congrArg (· ⊗ₜ β x) (h' a b.unop)
    | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]

omit [Algebra K L'] [IsScalarTower K L L'] in
theorem endo_tmul (α : CrossedProduct c →+ CrossedProduct c) (β : L' →+ L') (h h') (a : CrossedProduct c)
    (x : L') : endo c α β h h' (a ⊗ₜ x) = α a ⊗ₜ β x := rfl

omit [Algebra K L'] [IsScalarTower K L L'] in
theorem B_ext {f g : B L' c} (h : ∀ a x, f (a ⊗ₜ x) = g (a ⊗ₜ x)) : f = g := LinearMap.ext fun z => by
  induction z using TensorProduct.inductionOn with
  | tmul a x => exact h a x
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- `L'` acts by multiplication of its factor. -/
noncomputable def Y : L' →ₐ[K] B L' c where
  toFun y := endo c (AddMonoidHom.id _) (AddMonoidHom.mulLeft y)
    (fun l a x => by
      change (l • a) ⊗ₜ[L] (y * x) = a ⊗ₜ (y * l • x)
      rw [TensorProduct.smul_tmul, mul_smul_comm]) fun _ _ => rfl
  map_one' := B_ext c fun a x => by rw [endo_tmul]; change a ⊗ₜ (1 * x) = _; rw [one_mul]; rfl
  map_mul' y z := B_ext c fun a x => by
    rw [endo_tmul, mul_apply_eq_comp, endo_tmul, endo_tmul]
    change a ⊗ₜ (y * z * x) = a ⊗ₜ (y * (z * x)); rw [mul_assoc]
  map_zero' := B_ext c fun a x => by
    rw [endo_tmul]; change a ⊗ₜ (0 * x) = _; rw [zero_mul, TensorProduct.tmul_zero]; rfl
  map_add' y z := B_ext c fun a x => by
    rw [endo_tmul, LinearMap.add_apply, endo_tmul, endo_tmul, ← TensorProduct.tmul_add]
    exact congrArg _ (add_mul _ _ _)
  commutes' k := B_ext c fun a x => by
    rw [endo_tmul]
    change a ⊗ₜ (algebraMap K L' k * x) = (k • a) ⊗ₜ x
    rw [← algebraMap_smul L k a, TensorProduct.smul_tmul, algebraMap_smul, Algebra.smul_def]

theorem Y_tmul (y : L') (a : CrossedProduct c) (x : L') : Y c y (a ⊗ₜ x) = a ⊗ₜ (y * x) := rfl

variable [Normal K L]

omit [Field L'] [Algebra K L'] [Algebra L L'] [IsScalarTower K L L'] [Normal K L] in
theorem basis_mul_smul (σ : L ≃ₐ[K] L) (l : L) (a : CrossedProduct c) :
    basis c σ * (l • a) = σ l • (basis c σ * a) := by
  rw [smul_def, smul_def, ← mul_assoc, basis_mul_inc, mul_assoc]

/-- `U_σ(x ⊗ a) = σ(x) ⊗ u_σ a`. It is well defined because `u_σ l = σ(l) u_σ`. -/
noncomputable def U (σ : L' ≃ₐ[K] L') : B L' c :=
  endo c (AddMonoidHom.mulLeft (basis c (σ.restrictNormal L))) (σ : L' →+ L')
    (fun l a x => by
      change (basis c _ * l • a) ⊗ₜ[L] σ x = (basis c _ * a) ⊗ₜ σ (l • x)
      rw [basis_mul_smul, TensorProduct.smul_tmul, Algebra.smul_def, Algebra.smul_def, map_mul,
        AlgEquiv.restrictNormal_commutes])
    fun a b => (mul_assoc _ _ _).symm

theorem U_tmul (σ : L' ≃ₐ[K] L') (a : CrossedProduct c) (x : L') :
    U c σ (a ⊗ₜ x) = (basis c (σ.restrictNormal L) * a) ⊗ₜ σ x := rfl

theorem U_Y (σ : L' ≃ₐ[K] L') (y : L') : U c σ * Y c y = Y c (σ y) * U c σ := B_ext c fun a x => by
  rw [mul_apply_eq_comp, mul_apply_eq_comp, Y_tmul, U_tmul, U_tmul, Y_tmul, map_mul]

omit [Algebra K L'] [IsScalarTower K L L'] [Normal K L] in
theorem inc_tmul (l : L) (a : CrossedProduct c) (x : L') :
    ((inc c l * a) ⊗ₜ x : P L' c) = a ⊗ₜ (algebraMap L L' l * x) := by
  rw [← smul_def, TensorProduct.smul_tmul, Algebra.smul_def]

theorem U_U (σ τ : L' ≃ₐ[K] L') :
    U c σ * U c τ = Y c ((inflate (L' := L') c).toFun σ τ : L'ˣ).1 * U c (σ * τ) := B_ext c fun a x => by
  rw [mul_apply_eq_comp, mul_apply_eq_comp, U_tmul, U_tmul, U_tmul, Y_tmul, ← mul_assoc,
    basis_mul_basis, mul_assoc, inc_tmul]
  have : (σ * τ).restrictNormal L = σ.restrictNormal L * τ.restrictNormal L :=
    map_mul (AlgEquiv.restrictNormalHom L) σ τ
  rw [this]
  rfl

theorem U_one : U (L' := L') c 1 = Y c ((inflate (L' := L') c).toFun 1 1 : L'ˣ).1 := B_ext c fun a x => by
  have : (1 : L' ≃ₐ[K] L').restrictNormal L = 1 := map_one (AlgEquiv.restrictNormalHom L)
  rw [U_tmul, Y_tmul, this, basis_one, inc_tmul]
  change _ = a ⊗ₜ (algebraMap L L' (c.toFun (AlgEquiv.restrictNormalHom L 1)
    (AlgEquiv.restrictNormalHom L 1)) * x)
  rw [map_one]; rfl

/-- The homomorphism `A_{c'} → B`. -/
noncomputable def hom : CrossedProduct (inflate (L' := L') c) →ₐ[K] B L' c :=
  CrossedProduct.lift ⟨(Y c, U c), U_Y c, U_U c, U_one c⟩

variable [FiniteDimensional K L']

/-- `P` is free of rank `m = [L' : L]` over `A`. -/
noncomputable def free [FiniteDimensional L L'] : P L' c ≃ₗ[(CrossedProduct c)ᵐᵒᵖ]
    (Fin (finrank L L') → CrossedProduct c) :=
  let e := (TensorProduct.equivFinsuppOfBasisRight (M := CrossedProduct c) (finBasis L L')).trans
    (Finsupp.linearEquivFunOnFinite L (CrossedProduct c) _)
  { e with
    map_smul' := fun b x => by
      have he : ∀ a x i, e (a ⊗ₜ x) i = (finBasis L L').repr x i • a := fun a x i =>
        TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply _ _ _ _
      change e (b • x) = b • e x
      induction x using TensorProduct.inductionOn with
      | tmul a x =>
        funext i
        change e ((a * b.unop) ⊗ₜ x) i = e (a ⊗ₜ x) i * b.unop
        rw [he, he, smul_mul_assoc]
      | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy] }

/-- `B` is the ring of matrices `M_m(A)`. -/
noncomputable def matrices [FiniteDimensional L L'] :
    B L' c ≃ₐ[K] Matrix (Fin (finrank L L')) (Fin (finrank L L')) (CrossedProduct c) :=
  ((LinearEquiv.conjAlgEquiv K (free c)).trans
    (endVecAlgEquivMatrixEnd (Fin (finrank L L')) K (CrossedProduct c)ᵐᵒᵖ (CrossedProduct c))).trans
    (AlgEquiv.moduleEndSelfOp K).symm.mapMatrix

variable [FiniteDimensional K L] [IsGalois K L] [IsGalois K L']

omit [Normal K L] in
/-- A homomorphism of a crossed product `A'` of `L'` to `B` is an isomorphism `A' ≅ M_m(A_c)`: `A'` is
simple and the dimensions are equal. -/
theorem algebras_of_hom [FiniteDimensional L L'] (d : TwoCocycle K L') (h : CrossedProduct d →ₐ[K] B L' c) :
    Nonempty (CrossedProduct d ≃ₐ[K]
      Matrix (Fin (finrank L L')) (Fin (finrank L L')) (CrossedProduct c)) := by
  have : NeZero (finrank L L') := ⟨finrank_pos.ne'⟩
  let f := (matrices c).toAlgHom.comp h
  have hi : Function.Injective f.toLinearMap := f.toRingHom.injective
  have hd : finrank K (CrossedProduct d) =
      finrank K (Matrix (Fin (finrank L L')) (Fin (finrank L L')) (CrossedProduct c)) := by
    rw [finrank_matrix, finrank_eq_finrank_sq, finrank_eq_finrank_sq, Fintype.card_fin,
      ← finrank_mul_finrank K L L']
    ring
  exact ⟨AlgEquiv.ofBijective f ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1 hi⟩⟩

omit [Normal K L] in
theorem class_of_hom (d : TwoCocycle K L') (h : CrossedProduct d →ₐ[K] B L' c) :
    BrauerGroup.crossedProductClass d = BrauerGroup.crossedProductClass c := by
  have : FiniteDimensional L L' := FiniteDimensional.right K L L'
  have : NeZero (finrank L L') := ⟨finrank_pos.ne'⟩
  obtain ⟨e⟩ := algebras_of_hom c d h
  rw [BrauerGroup.crossedProductClass_def, BrauerGroup.crossedProductClass_def,
    ← BrauerGroup.mk_matrix (CSA.of K (CrossedProduct c)) (finrank L L')]
  exact BrauerGroup.mk_eq_mk_of_algEquiv e

/-- `A_{c'} ≅ M_m(A_c)`. -/
theorem algebras [FiniteDimensional L L'] : Nonempty (CrossedProduct (inflate (L' := L') c) ≃ₐ[K]
    Matrix (Fin (finrank L L')) (Fin (finrank L L')) (CrossedProduct c)) := algebras_of_hom c _ (hom c)

/-- `fld.descent.brauer-cohomology.proof`, part (a). -/
theorem same_class : BrauerGroup.crossedProductClass (inflate (L' := L') c) =
    BrauerGroup.crossedProductClass c := class_of_hom c _ (hom c)

/-- `fld.descent.brauer-cohomology.proof`, remark: the inflation map is injective. -/
theorem inflation_injective (d : TwoCocycle K L)
    (h : (inflate (L' := L') c).Cohomologous (inflate d)) : c.Cohomologous d := by
  rw [← BrauerGroup.crossedProductClass_eq_iff, same_class, same_class] at h
  exact BrauerGroup.crossedProductClass_eq_iff.1 h

end Arche.Lessons.MissingAlgebra.Descent.LargerField
