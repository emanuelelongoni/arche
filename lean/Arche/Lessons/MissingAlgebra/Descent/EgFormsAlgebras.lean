import Arche.Lessons.MissingAlgebra.Descent.EgFormsBase
import Arche.Lessons.NoncommutativeRings.SkolemNoether
import TauCeti.Algebra.CentralSimple.BaseChange

/-! The forms of a matrix algebra are the central simple algebras of the same dimension that are split. -/

open scoped TensorProduct Matrix
open Module PiTensorProduct

namespace Arche.Lessons.MissingAlgebra.Descent.EgFormsAlgebras

set_option autoImplicit false

open VectorSpaces TensorPowers Descent.Forms EgFormsBase

universe u

/-! ### Algebras as structures -/

/-- The structure of an algebra: its product. -/
noncomputable abbrev alg (F A : Type*) [Field F] [Ring A] [Algebra F A] : StrM F A := strM (LinearMap.mul F A)

theorem isIso_alg {F A B : Type*} [Field F] [Ring A] [Algebra F A] [Ring B] [Algebra F B] (e : A ≃ₗ[F] B) :
    IsIso (alg F A) (alg F B) e ↔ ∀ x y, e (x * y) = e x * e y :=
  (isIso_strM e).trans ⟨fun h x y => (h x y).symm, fun h x y => (h x y).symm⟩

theorem exists_isIso_alg {F A B : Type*} [Field F] [Ring A] [Algebra F A] [Ring B] [Algebra F B] :
    (∃ e, IsIso (alg F A) (alg F B) e) ↔ Nonempty (A ≃ₐ[F] B) :=
  ⟨fun ⟨e, h⟩ => ⟨AlgEquiv.ofLinearEquiv e ((isIso_alg e).1 h)⟩,
    fun ⟨e⟩ => ⟨e.toLinearEquiv, (isIso_alg _).2 (map_mul e)⟩⟩

section Ext
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

theorem ext_alg (A : Type*) [Ring A] [Algebra K A] : extS (L := L) (alg K A) = alg L (L ⊗[K] A) :=
  extS_strM fun x y => by
    rw [LinearMap.mul_apply', LinearMap.mul_apply', Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- The extension of a product. -/
theorem exists_ext {W : Type*} [AddCommGroup W] [Module K W] (m : W →ₗ[K] W →ₗ[K] W) :
    ∃ m' : L ⊗[K] W →ₗ[L] L ⊗[K] W →ₗ[L] L ⊗[K] W, extS (L := L) (strM m) = strM m' ∧
      ∀ x y : W, m' (1 ⊗ₜ x) (1 ⊗ₜ y) = 1 ⊗ₜ m x y := by
  obtain ⟨m', h⟩ := strM_surj (extS (L := L) (strM m))
  refine ⟨m', h.symm, fun x y => ?_⟩
  have h1 := extS_emb (L := L) (strM m) () (tprod K ![x, y])
  rw [← h, strM_tprod, emb_tprod, emb_tprod, strM_tprod] at h1
  exact tprod1_inj h1

theorem natural_mul {W : Type*} [AddCommGroup W] [Module K W] {m : W →ₗ[K] W →ₗ[K] W}
    {m' : L ⊗[K] W →ₗ[L] L ⊗[K] W →ₗ[L] L ⊗[K] W} (h : ∀ x y : W, m' (1 ⊗ₜ x) (1 ⊗ₜ y) = 1 ⊗ₜ m x y)
    (σ : L ≃ₐ[K] L) (x y : L ⊗[K] W) : natural W σ (m' x y) = m' (natural W σ x) (natural W σ y) := by
  have hs : ∀ (a : L) (v : W), a ⊗ₜ[K] v = a • (1 : L) ⊗ₜ[K] v := fun a v => by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have ht : ∀ (a b : L) (v w : W), m' (a ⊗ₜ v) (b ⊗ₜ w) = (a * b) ⊗ₜ m v w := fun a b v w => by
    rw [hs a, hs b, map_smul, map_smul, LinearMap.smul_apply, h, smul_smul, mul_comm b, ← hs]
  induction x with
  | tmul a v =>
    induction y with
    | tmul b w => rw [ht, natural_tmul, natural_tmul, natural_tmul, ht, map_mul]
    | add y y' hy hy' => simp only [map_add, hy, hy']
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']

/-- A form of an algebra with an identity is an algebra with an identity. -/
theorem descend_algebra [FiniteDimensional K L] [IsGalois K L] {A : Type*} [Ring A] [Algebra K A] {W : Type u}
    [AddCommGroup W] [Module K W] (s : StrM K W) (φ : L ⊗[K] A ≃ₗ[L] L ⊗[K] W)
    (h : IsIso (extS (alg K A)) (extS s) φ) : ∃ (B : Type u) (_ : Ring B) (_ : Algebra K B),
      ∃ e : W ≃ₗ[K] B, IsIso s (alg K B) e := by
  obtain ⟨m, rfl⟩ := strM_surj s
  obtain ⟨m', h1, h2⟩ := exists_ext (L := L) m
  rw [h1, ext_alg] at h
  replace h := (isIso_strM (F := L) φ).1 h
  have h3 : ∀ x y, m' x y = φ (φ.symm x * φ.symm y) := fun x y => by
    have := h (φ.symm x) (φ.symm y)
    rwa [φ.apply_symm_apply, φ.apply_symm_apply] at this
  have hi : ∀ x y : W, (1 : L) ⊗ₜ[K] x = 1 ⊗ₜ y → x = y := fun x y hxy =>
    one_injective (K := K) (L := L) hxy
  have assoc : ∀ x y z, m (m x y) z = m x (m y z) := fun x y z => by
    apply hi
    simp only [← h2, h3, φ.symm_apply_apply, mul_assoc]
  -- The identity of `W_L` is fixed by the group.
  have hl : ∀ x, m' (φ 1) x = x := fun x => by rw [h3, φ.symm_apply_apply, one_mul, φ.apply_symm_apply]
  have hr : ∀ x, m' x (φ 1) = x := fun x => by rw [h3, φ.symm_apply_apply, mul_one, φ.apply_symm_apply]
  obtain ⟨e, he⟩ := (fixed_one (φ 1)).1 fun σ => by
    have := natural_mul h2 σ (φ 1) (natural W σ⁻¹ (φ 1))
    rw [hl, nat_inv', hr] at this
    exact this.symm
  rw [Forms.one_apply] at he
  have el : ∀ x, m e x = x := fun x => hi _ _ (by rw [← h2, he, hl])
  have er : ∀ x, m x e = x := fun x => hi _ _ (by rw [← h2, he, hr])
  let R : Ring W :=
    { (inferInstance : AddCommGroup W) with
      mul := fun x y => m x y
      one := e
      mul_assoc := assoc
      one_mul := el
      mul_one := er
      zero_mul := fun x => LinearMap.map_zero₂ m x
      mul_zero := fun x => map_zero (m x)
      left_distrib := fun x y z => map_add (m x) y z
      right_distrib := fun x y z => LinearMap.map_add₂ m x y z }
  let Al : Algebra K W := Algebra.ofModule (fun r x y => LinearMap.map_smul₂ m r x y)
    fun r x y => map_smul (m x) r y
  exact ⟨W, R, Al, LinearEquiv.refl K W, (isIso_strM (F := K) _).2 fun _ _ => rfl⟩

end Ext

/-! ### Matrices -/

section Matrices
variable {K L : Type u} [Field K] [Field L] [Algebra K L] {n : ℕ}

variable (K L n) in
/-- `L ⊗ Mₙ(K) = Mₙ(L)`. -/
noncomputable def mat : L ⊗[K] Matrix (Fin n) (Fin n) K ≃ₐ[L] Matrix (Fin n) (Fin n) L :=
  AlgEquiv.ofCommutes (matrixEquivTensor (Fin n) K L).symm.toRingEquiv fun a => by
    change (matrixEquivTensor (Fin n) K L).symm (a ⊗ₜ[K] 1) = _
    rw [matrixEquivTensor_apply_symm]
    ext i j
    by_cases h : i = j <;> simp [Matrix.algebraMap_matrix_apply, h]

theorem mat_tmul (a : L) (M : Matrix (Fin n) (Fin n) K) :
    mat K L n (a ⊗ₜ[K] M) = a • M.map (algebraMap K L) := matrixEquivTensor_apply_symm _ _ _ a M

theorem mat_natural (σ : L ≃ₐ[K] L) (x : L ⊗[K] Matrix (Fin n) (Fin n) K) :
    mat K L n (natural _ σ x) = (mat K L n x).map σ := by
  induction x with
  | tmul a M => rw [natural_tmul, mat_tmul, mat_tmul]; ext i j; simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]; ext i j; simp

/-- The structure of the matrix algebra. -/
noncomputable abbrev matStr (K : Type u) [Field K] (n : ℕ) : StrM K (Matrix (Fin n) (Fin n) K) :=
  alg K (Matrix (Fin n) (Fin n) K)

/-- The conjugation with a matrix. -/
noncomputable def conjFun (g : GL (Fin n) L) :
    L ⊗[K] Matrix (Fin n) (Fin n) K ≃ₗ[L] L ⊗[K] Matrix (Fin n) (Fin n) K :=
  LinearEquiv.ofLinearMap
    ((mat K L n).symm.toLinearMap ∘ₗ (LinearMap.mulLeftRight L (g.1, g⁻¹.1)) ∘ₗ (mat K L n).toLinearMap)
    ((mat K L n).symm.toLinearMap ∘ₗ (LinearMap.mulLeftRight L (g⁻¹.1, g.1)) ∘ₗ (mat K L n).toLinearMap)
    (LinearMap.ext fun x => (mat K L n).injective (by simp [mul_assoc]))
    (LinearMap.ext fun x => (mat K L n).injective (by simp [mul_assoc]))

theorem mat_conjFun (g : GL (Fin n) L) (x : L ⊗[K] Matrix (Fin n) (Fin n) K) :
    mat K L n (conjFun g x) = g.1 * mat K L n x * g⁻¹.1 := by
  change mat K L n ((mat K L n).symm _) = _
  rw [AlgEquiv.apply_symm_apply]; simp

/-- Conjugations are automorphisms. -/
noncomputable def conjHom : GL (Fin n) L →* Aut (extS (L := L) (matStr K n)) where
  toFun g := ⟨conjFun g, by
    change IsIso _ _ _
    rw [ext_alg, isIso_alg]
    intro x y
    apply (mat K L n).injective
    rw [mat_conjFun, map_mul (mat K L n), map_mul (mat K L n), mat_conjFun, mat_conjFun]
    simp [mul_assoc]⟩
  map_one' := Subtype.ext (LinearEquiv.ext fun x => (mat K L n).injective (by
    rw [mat_conjFun]; simp))
  map_mul' g h := Subtype.ext (LinearEquiv.ext fun x => (mat K L n).injective (by
    change _ = mat K L n (conjFun g (conjFun h x))
    rw [mat_conjFun, mat_conjFun, mat_conjFun, mul_inv_rev, Units.val_mul, Units.val_mul]
    simp only [mul_assoc]))

/-- The automorphisms of `Mₙ(L)` are the conjugations. -/
theorem conjHom_surjective [NeZero n] : Function.Surjective (conjHom (K := K) (L := L) (n := n)) := by
  rintro ⟨α, hα⟩
  change IsIso _ _ _ at hα
  rw [ext_alg, isIso_alg] at hα
  obtain ⟨g, hg⟩ := NoncommutativeRings.SkolemNoether.inner
    (((mat K L n).symm.trans (AlgEquiv.ofLinearEquiv α hα)).trans (mat K L n))
  refine ⟨g, Subtype.ext (LinearEquiv.ext fun x => (mat K L n).injective ?_)⟩
  have := hg (mat K L n x)
  change mat K L n (conjFun g x) = _
  rw [mat_conjFun]
  simpa using this.symm

variable (L n) in
/-- The group `Lˣ` inside `GLₙ(L)`. -/
abbrev scalars : Subgroup (GL (Fin n) L) := (Matrix.GeneralLinearGroup.scalar (Fin n)).range

instance : (scalars L n).Normal := by
  rw [scalars, ← Matrix.GeneralLinearGroup.center_eq_range_scalar]; infer_instance

theorem ker_conjHom : (conjHom (K := K) (L := L) (n := n)).ker = scalars L n := by
  rw [scalars, ← Matrix.GeneralLinearGroup.center_eq_range_scalar]
  ext g
  have key : ∀ M : Matrix (Fin n) (Fin n) L, g.1 * M * g⁻¹.1 = M ↔ g.1 * M = M * g.1 := fun M =>
    Units.mul_inv_eq_iff_eq_mul g
  constructor
  · intro h
    rw [Subgroup.mem_center_iff]
    intro x
    have h1 := congrArg (mat K L n) (DFunLike.congr_fun (congrArg Subtype.val h) ((mat K L n).symm x.1))
    change mat K L n (conjFun g _) = mat K L n ((mat K L n).symm x.1) at h1
    rw [mat_conjFun, AlgEquiv.apply_symm_apply, key] at h1
    exact Units.ext h1.symm
  · intro h
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at h
    obtain ⟨c, rfl⟩ := h
    refine Subtype.ext (LinearEquiv.ext fun x => (mat K L n).injective ?_)
    change mat K L n (conjFun _ x) = mat K L n x
    rw [mat_conjFun, key]
    ext i j
    simp [mul_comm]

variable (L n) in
/-- `PGLₙ(L) = GLₙ(L)/Lˣ`. -/
abbrev PGL := GL (Fin n) L ⧸ scalars L n

theorem scalars_smul (σ : L ≃ₐ[K] L) :
    scalars L n ≤ (scalars L n).comap (MulDistribMulAction.toMonoidHom (GL (Fin n) L) σ) := by
  rintro _ ⟨c, rfl⟩
  refine ⟨σ • c, ?_⟩
  ext i j
  change _ = σ _
  by_cases h : i = j <;> simp [h]

noncomputable instance pglAction : MulDistribMulAction (L ≃ₐ[K] L) (PGL L n) where
  smul σ := QuotientGroup.map _ _ (MulDistribMulAction.toMonoidHom (GL (Fin n) L) σ) (scalars_smul σ)
  one_smul x := by
    induction x using QuotientGroup.induction_on with
    | H g => exact congrArg _ (one_smul (L ≃ₐ[K] L) g)
  mul_smul σ τ x := by
    induction x using QuotientGroup.induction_on with
    | H g => exact congrArg _ (mul_smul σ τ g)
  smul_mul σ := map_mul (QuotientGroup.map _ _ _ (scalars_smul σ))
  smul_one σ := map_one (QuotientGroup.map _ _ _ (scalars_smul σ))

theorem smul_mk (σ : L ≃ₐ[K] L) (g : GL (Fin n) L) : σ • (g : PGL L n) = ((σ • g : GL (Fin n) L) : PGL L n) :=
  rfl

theorem conjHom_smul (σ : L ≃ₐ[K] L) (g : GL (Fin n) L) :
    conjHom (K := K) (σ • g) = σ • conjHom (K := K) g := by
  refine Subtype.ext (LinearEquiv.ext fun x => ?_)
  obtain ⟨y, rfl⟩ : ∃ y, natural _ σ y = x := ⟨_, nat_inv' σ x⟩
  apply (mat K L n).injective
  change mat K L n (conjFun _ _) = mat K L n (tw σ (conjFun g) (natural _ σ y))
  rw [tw_natural, mat_natural, mat_conjFun, mat_conjFun, mat_natural, Matrix.map_mul, Matrix.map_mul,
    ← smul_inv']
  rfl

/-- The group of `Mₙ(L)` is `PGLₙ(L)`. -/
noncomputable def pgl [NeZero n] : PGL L n ≃* Aut (extS (L := L) (matStr K n)) :=
  (QuotientGroup.quotientMulEquivOfEq ker_conjHom.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective conjHom conjHom_surjective)

theorem pgl_mk [NeZero n] (g : GL (Fin n) L) : pgl (K := K) (g : PGL L n) = conjHom g := rfl

theorem pgl_smul [NeZero n] (σ : L ≃ₐ[K] L) (x : PGL L n) : pgl (K := K) (σ • x) = σ • pgl (K := K) x := by
  induction x using QuotientGroup.induction_on with
  | H g => rw [smul_mk, pgl_mk, pgl_mk, conjHom_smul]

/-- The class of a form in `H¹(G, PGLₙ(L))`. -/
noncomputable def pglClass [NeZero n] (x : Quotient (formSetoid (L := L) (matStr K n))) :
    H1 (L ≃ₐ[K] L) (PGL L n) := (congrH1 (pgl (K := K)) pgl_smul).symm (classOf (matStr K n) x)

theorem pglClass_bijective [NeZero n] [FiniteDimensional K L] [IsGalois K L] :
    Function.Bijective (pglClass (K := K) (L := L) (n := n)) :=
  (congrH1 (pgl (K := K)) pgl_smul).symm.bijective.comp (forms (L := L) (matStr K n)).1

/-! ### The forms -/

/-- An algebra is a form of `Mₙ(K)` if and only if it is central simple of dimension `n²` and split. -/
theorem isForm_iff [NeZero n] (A : Type u) [Ring A] [Algebra K A] :
    (∃ φ, IsIso (extS (L := L) (matStr K n)) (extS (alg K A)) φ) ↔
      Algebra.IsCentral K A ∧ IsSimpleRing A ∧ finrank K A = n ^ 2 ∧
        ∃ m : ℕ, Nonempty (L ⊗[K] A ≃ₐ[L] Matrix (Fin m) (Fin m) L) := by
  rw [ext_alg, ext_alg, exists_isIso_alg]
  constructor
  · rintro ⟨e⟩
    let f := (mat K L n).symm.trans e
    have h1 : Algebra.IsCentral L (L ⊗[K] A) := Algebra.IsCentral.of_algEquiv L _ _ f
    have h2 : IsSimpleRing (L ⊗[K] A) := IsSimpleRing.of_ringEquiv f.toRingEquiv inferInstance
    refine ⟨(Algebra.isCentral_baseChange_iff K L A).1 h1, IsSimpleRing.of_baseChange (K := K) (L := L), ?_, n, ⟨f.symm⟩⟩
    have := f.toLinearEquiv.finrank_eq
    rw [finrank_baseChange, finrank_matrix] at this
    simpa [sq] using this.symm
  · rintro ⟨-, -, hd, m, ⟨f⟩⟩
    have := f.toLinearEquiv.finrank_eq
    rw [finrank_baseChange, finrank_matrix, hd] at this
    have hm : m = n := by
      have : m ^ 2 = n ^ 2 := by simpa [sq] using this.symm
      exact Nat.pow_left_injective two_ne_zero this
    subst hm
    exact ⟨(mat K L m).trans f.symm⟩

/-- Every form of `Mₙ(K)` is an algebra. -/
theorem form_algebra [FiniteDimensional K L] [IsGalois K L] (W : Form L (matStr K n)) :
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra K A),
      (∃ φ, IsIso (extS (L := L) (matStr K n)) (extS (alg K A)) φ) ∧ ∃ e : W.W ≃ₗ[K] A, IsIso W.s (alg K A) e := by
  obtain ⟨φ, h⟩ := W.split
  obtain ⟨B, _, _, e, he⟩ := descend_algebra W.s φ h
  exact ⟨B, _, _, ⟨_, h.trans (up_isIso (L := L) he)⟩, e, he⟩

end Matrices

end Arche.Lessons.MissingAlgebra.Descent.EgFormsAlgebras
