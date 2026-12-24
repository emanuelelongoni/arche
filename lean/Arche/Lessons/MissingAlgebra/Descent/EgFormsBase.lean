import Arche.Lessons.MissingAlgebra.Descent.Forms
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! Tools for the examples of forms: a change of the coefficient group, coordinates on `L ⊗ Kⁿ`, and
the structures given by a bilinear form or by a product. -/

open scoped TensorProduct Matrix
open Module PiTensorProduct

namespace Arche.Lessons.MissingAlgebra.Descent.EgFormsBase

set_option autoImplicit false

open VectorSpaces TensorPowers Forms

/-! ### Change of the coefficient group -/

section Change
variable {G A B : Type*} [Group G] [Group A] [Group B] [MulDistribMulAction G A] [MulDistribMulAction G B]

/-- The image of a cocycle. -/
def mapCocycle (f : A →* B) (hf : ∀ (g : G) a, f (g • a) = g • f a) (a : Cocycle G A) : Cocycle G B :=
  ⟨fun g => f (a.1 g), fun g h => by
    change f (a.1 (g * h)) = f (a.1 g) * g • f (a.1 h)
    rw [a.2 g h, map_mul, hf]⟩

/-- An isomorphism of groups that commutes with `G` gives a bijection of the sets `H¹`. -/
def congrH1 (e : A ≃* B) (he : ∀ (g : G) a, e (g • a) = g • e a) : H1 G A ≃ H1 G B where
  toFun := Quotient.map (mapCocycle e.toMonoidHom he) fun a a' ⟨b, h⟩ => ⟨e b, fun g => by
    change e (a'.1 g) = (e b)⁻¹ * e (a.1 g) * g • e b
    rw [h, map_mul, map_mul, map_inv, he]⟩
  invFun := Quotient.map (mapCocycle e.symm.toMonoidHom fun g b => by
      change e.symm (g • b) = g • e.symm b
      rw [e.symm_apply_eq, he, e.apply_symm_apply]) fun a a' ⟨b, h⟩ => ⟨e.symm b, fun g => by
    change e.symm (a'.1 g) = (e.symm b)⁻¹ * e.symm (a.1 g) * g • e.symm b
    rw [h, map_mul, map_mul, map_inv]
    refine congrArg _ ?_
    rw [e.symm_apply_eq, he, e.apply_symm_apply]⟩
  left_inv x := by
    induction x using Quotient.inductionOn with
    | _ a => exact congrArg _ (Subtype.ext (funext fun g => e.symm_apply_apply _))
  right_inv x := by
    induction x using Quotient.inductionOn with
    | _ a => exact congrArg _ (Subtype.ext (funext fun g => e.apply_symm_apply _))

theorem congrH1_mk (e : A ≃* B) (he : ∀ (g : G) a, e (g • a) = g • e a) (a : Cocycle G A)
    (b : Cocycle G B) (h : ∀ g, e (a.1 g) = b.1 g) :
    congrH1 e he (Quotient.mk _ a) = Quotient.mk _ b := congrArg _ (Subtype.ext (funext h))

/-- The restriction of an isomorphism to subgroups. -/
def restrict {A B : Type*} [Group A] [Group B] (e : A ≃* B) (S : Subgroup A) (T : Subgroup B)
    (h : ∀ a, a ∈ S ↔ e a ∈ T) : S ≃* T where
  toFun a := ⟨e a.1, (h _).1 a.2⟩
  invFun b := ⟨e.symm b.1, (h _).2 (by rw [e.apply_symm_apply]; exact b.2)⟩
  left_inv a := Subtype.ext (e.symm_apply_apply _)
  right_inv b := Subtype.ext (e.apply_symm_apply _)
  map_mul' a b := Subtype.ext (map_mul e _ _)

end Change

/-! ### Coordinates -/

section Coordinates
variable {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}

/-- The group acts on the entries of an invertible matrix. -/
noncomputable instance glAction : MulDistribMulAction (L ≃ₐ[K] L) (GL (Fin n) L) where
  smul σ g := Matrix.GeneralLinearGroup.map (σ : L →+* L) g
  one_smul g := Units.ext (by ext; rfl)
  mul_smul σ τ g := Units.ext (by ext; rfl)
  smul_mul σ := map_mul (Matrix.GeneralLinearGroup.map (σ : L →+* L))
  smul_one σ := map_one (Matrix.GeneralLinearGroup.map (σ : L →+* L))

theorem gl_smul (σ : L ≃ₐ[K] L) (g : GL (Fin n) L) (i j : Fin n) :
    (σ • g : GL (Fin n) L).1 i j = σ (g.1 i j) := rfl

variable (K L n) in
/-- `L ⊗ Kⁿ = Lⁿ`. -/
noncomputable def coord : L ⊗[K] (Fin n → K) ≃ₗ[L] (Fin n → L) :=
  TensorProduct.piScalarRight K L L (Fin n)

theorem coord_tmul (a : L) (v : Fin n → K) (i : Fin n) : coord K L n (a ⊗ₜ[K] v) i = v i • a := by
  rw [coord, TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]

theorem coord_natural (σ : L ≃ₐ[K] L) (x : L ⊗[K] (Fin n → K)) (i : Fin n) :
    coord K L n (natural _ σ x) i = σ (coord K L n x i) := by
  induction x with
  | tmul a v => rw [natural_tmul, coord_tmul, coord_tmul, map_smul]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

/-- The matrix of an automorphism of `L ⊗ Kⁿ`. -/
noncomputable def toGL : (L ⊗[K] (Fin n → K) ≃ₗ[L] L ⊗[K] (Fin n → K)) ≃* GL (Fin n) L where
  toFun α := Matrix.GeneralLinearGroup.toLin.symm
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv L _).symm
      (((coord K L n).symm.trans α).trans (coord K L n)))
  invFun g := ((coord K L n).trans (LinearMap.GeneralLinearGroup.generalLinearEquiv L _
    (Matrix.GeneralLinearGroup.toLin g))).trans (coord K L n).symm
  left_inv α := by ext x; simp
  right_inv g := by
    rw [MulEquiv.symm_apply_eq, MulEquiv.symm_apply_eq]
    ext x; simp
  map_mul' α β := by
    rw [← map_mul, ← map_mul]
    refine congrArg _ (congrArg _ (LinearEquiv.ext fun x => ?_))
    simp

theorem toGL_mulVec (α : L ⊗[K] (Fin n → K) ≃ₗ[L] L ⊗[K] (Fin n → K)) (x : L ⊗[K] (Fin n → K)) :
    (toGL α).1 *ᵥ coord K L n x = coord K L n (α x) := by
  have h : toGL.symm (toGL α) x = α x := by rw [MulEquiv.symm_apply_apply]
  rw [← h]
  change _ = coord K L n ((coord K L n).symm _)
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem toGL_eq (α : L ⊗[K] (Fin n → K) ≃ₗ[L] L ⊗[K] (Fin n → K)) (g : GL (Fin n) L)
    (h : ∀ x, coord K L n (α x) = g.1 *ᵥ coord K L n x) : toGL α = g := by
  refine Units.ext (Matrix.mulVec_injective (funext fun y => ?_))
  obtain ⟨x, rfl⟩ := (coord K L n).surjective y
  rw [toGL_mulVec, h]

theorem toGL_tw (σ : L ≃ₐ[K] L) (α : L ⊗[K] (Fin n → K) ≃ₗ[L] L ⊗[K] (Fin n → K)) :
    toGL (tw σ α) = σ • toGL α := toGL_eq _ _ fun x => by
  obtain ⟨y, rfl⟩ : ∃ y, natural _ σ y = x := ⟨_, nat_inv' σ x⟩
  rw [tw_natural]
  funext i
  rw [coord_natural, ← toGL_mulVec, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul, coord_natural, gl_smul]

end Coordinates

/-! ### Structures given by bilinear maps -/

section Bilinear
variable {F V V' : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V']

/-- A bilinear map as a multilinear map in two variables. -/
def two {X : Type*} [AddCommGroup X] [Module F X] (m : V →ₗ[F] V →ₗ[F] X) :
    MultilinearMap (RingHom.id F) (fun _ : Fin 2 => V) X where
  toFun v := m (v 0) (v 1)
  map_update_add' v i x y := by fin_cases i <;> simp
  map_update_smul' v i c x := by fin_cases i <;> simp

/-- The structure given by a bilinear form, a map `V ⊗ V → F`. -/
abbrev StrB (F V : Type*) [Field F] [AddCommGroup V] [Module F V] :=
  Str (J := Unit) (fun _ => 2) (fun _ => 0) F V

/-- The structure given by a product, a map `V ⊗ V → V`. -/
abbrev StrM (F V : Type*) [Field F] [AddCommGroup V] [Module F V] :=
  Str (J := Unit) (fun _ => 2) (fun _ => 1) F V

noncomputable def strB (B : V →ₗ[F] V →ₗ[F] F) : StrB F V := fun _ =>
  (isEmptyEquiv (Fin 0) (R := F) (s := fun _ => V)).symm.toLinearMap ∘ₗ lift (two B)

noncomputable def strM (m : V →ₗ[F] V →ₗ[F] V) : StrM F V := fun _ =>
  (subsingletonEquiv (R := F) (s := fun _ : Fin 1 => V) 0).symm.toLinearMap ∘ₗ lift (two m)

theorem strB_tprod (B : V →ₗ[F] V →ₗ[F] F) (v : Fin 2 → V) (w : Fin 0 → V) :
    strB B () (tprod F v) = B (v 0) (v 1) • tprod F w := by
  rw [strB, LinearMap.comp_apply, lift.tprod]
  refine (LinearEquiv.symm_apply_eq _).2 ?_
  rw [map_smul, isEmptyEquiv_apply_tprod, smul_eq_mul, mul_one]; rfl

theorem strM_tprod (m : V →ₗ[F] V →ₗ[F] V) (v : Fin 2 → V) :
    strM m () (tprod F v) = tprod F fun _ => m (v 0) (v 1) := by
  rw [strM, LinearMap.comp_apply, lift.tprod]
  refine (LinearEquiv.symm_apply_eq _).2 ?_
  rw [subsingletonEquiv_apply_tprod]; rfl

theorem tprod0_smul_inj {a b : F} (w : Fin 0 → V) (h : a • tprod F w = b • tprod F w) : a = b := by
  have := congrArg (isEmptyEquiv (Fin 0)) h
  simpa using this

theorem tprod1_inj {x y : V} (h : (tprod F fun _ : Fin 1 => x) = tprod F fun _ => y) : x = y := by
  have := congrArg (subsingletonEquiv (R := F) (s := fun _ : Fin 1 => V) 0) h
  simpa [subsingletonEquiv_apply_tprod] using this

/-- The bilinear map of a linear map on `V ⊗ V`. -/
noncomputable def curry {X : Type*} [AddCommGroup X] [Module F X] (g : TP F 2 V →ₗ[F] X) :
    V →ₗ[F] V →ₗ[F] X :=
  have e0 : ∀ x y z : V, Function.update ![x, y] 0 z = ![z, y] := fun x y z => by
    funext i; fin_cases i <;> rfl
  have e1 : ∀ x y z : V, Function.update ![x, y] 1 z = ![x, z] := fun x y z => by
    funext i; fin_cases i <;> rfl
  LinearMap.mk₂ F (fun x y => g (tprod F ![x, y]))
    (fun x x' y => by
      have := (tprod F (s := fun _ : Fin 2 => V)).map_update_add ![x, y] 0 x x'
      rw [e0, e0, e0] at this
      rw [this, map_add])
    (fun c x y => by
      have := (tprod F (s := fun _ : Fin 2 => V)).map_update_smul ![x, y] 0 c x
      rw [e0, e0] at this
      rw [this]; exact map_smul g c _)
    (fun x y y' => by
      have := (tprod F (s := fun _ : Fin 2 => V)).map_update_add ![x, y] 1 y y'
      rw [e1, e1, e1] at this
      rw [this, map_add])
    fun c x y => by
      have := (tprod F (s := fun _ : Fin 2 => V)).map_update_smul ![x, y] 1 c y
      rw [e1, e1] at this
      rw [this]; exact map_smul g c _

theorem curry_apply {X : Type*} [AddCommGroup X] [Module F X] (g : TP F 2 V →ₗ[F] X) (v : Fin 2 → V) :
    curry g (v 0) (v 1) = g (tprod F v) := by
  have : ![v 0, v 1] = v := by funext i; fin_cases i <;> rfl
  change g (tprod F ![v 0, v 1]) = _
  rw [this]

/-- Every structure of the first kind is given by a bilinear form. -/
theorem strB_surj (s : StrB F V) : ∃ B, strB B = s := by
  let e := isEmptyEquiv (Fin 0) (R := F) (s := fun _ => V)
  refine ⟨curry (e.toLinearMap ∘ₗ s ()), funext fun _ => PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)⟩
  change strB _ () (tprod F v) = s () (tprod F v)
  rw [strB_tprod _ v (fun i => i.elim0), curry_apply]
  apply e.injective
  rw [map_smul, isEmptyEquiv_apply_tprod, smul_eq_mul, mul_one]; rfl

/-- Every structure of the second kind is given by a product. -/
theorem strM_surj (s : StrM F V) : ∃ m, strM m = s := by
  let e := subsingletonEquiv (R := F) (s := fun _ : Fin 1 => V) 0
  refine ⟨curry (e.toLinearMap ∘ₗ s ()), funext fun _ => PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)⟩
  change strM _ () (tprod F v) = s () (tprod F v)
  rw [strM_tprod, curry_apply]
  apply e.injective
  rw [subsingletonEquiv_apply_tprod]; rfl

/-- The isomorphisms of the structures are the isometries. -/
theorem isIso_strB {B : V →ₗ[F] V →ₗ[F] F} {B' : V' →ₗ[F] V' →ₗ[F] F} (e : V ≃ₗ[F] V') :
    IsIso (strB B) (strB B') e ↔ ∀ x y, B' (e x) (e y) = B x y := by
  constructor
  · intro h x y
    have h1 := h () (tprod F ![x, y])
    rw [strB_tprod _ _ (fun i => i.elim0), map_smul, map_tprod, map_tprod,
      strB_tprod _ _ (fun i => e.toLinearMap (Fin.elim0 i))] at h1
    exact (tprod0_smul_inj _ h1).symm
  · intro h _ x
    induction x using tp_induction with
    | h r v =>
      rw [map_smul, map_smul, map_smul, map_smul, strB_tprod _ _ (fun i => i.elim0), map_smul, map_tprod,
        map_tprod, strB_tprod _ _ (fun i => e.toLinearMap (Fin.elim0 i))]
      exact congrArg _ (congrArg (· • _) (h _ _).symm)
    | ha x y hx hy => simp only [map_add, hx, hy]

/-- The isomorphisms of the structures are the linear isomorphisms that respect the products. -/
theorem isIso_strM {m : V →ₗ[F] V →ₗ[F] V} {m' : V' →ₗ[F] V' →ₗ[F] V'} (e : V ≃ₗ[F] V') :
    IsIso (strM m) (strM m') e ↔ ∀ x y, m' (e x) (e y) = e (m x y) := by
  constructor
  · intro h x y
    have h1 := h () (tprod F ![x, y])
    rw [strM_tprod, map_tprod, map_tprod, strM_tprod] at h1
    exact (tprod1_inj h1).symm
  · intro h _ x
    induction x using tp_induction with
    | h r v =>
      rw [map_smul, map_smul, map_smul, map_smul, strM_tprod, map_tprod, map_tprod, strM_tprod]
      exact congrArg _ (congrArg _ (funext fun _ => (h _ _).symm))
    | ha x y hx hy => simp only [map_add, hx, hy]

end Bilinear

/-! ### Extension of the scalars -/

section Extension
variable {K L V : Type*} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]

/-- The structure `V_L` of a bilinear form is given by the extended form. -/
theorem extS_strB {B : V →ₗ[K] V →ₗ[K] K} {B' : L ⊗[K] V →ₗ[L] L ⊗[K] V →ₗ[L] L}
    (h : ∀ x y : V, B' (1 ⊗ₜ x) (1 ⊗ₜ y) = algebraMap K L (B x y)) : extS (L := L) (strB B) = strB B' :=
  funext fun _ => one_ext _ _ fun x => by
    rw [extS_emb]
    induction x using tp_induction with
    | h r v =>
      rw [map_smul, map_smul, map_smul, ← algebraMap_smul L r (emb (L := L) (one K L V) 2 _), map_smul,
        algebraMap_smul, strB_tprod _ _ (fun i => i.elim0), map_smul, emb_tprod, emb_tprod,
        strB_tprod _ _ (fun i => one K L V (Fin.elim0 i)), Forms.one_apply, Forms.one_apply, h, algebraMap_smul]
    | ha x y hx hy => simp only [map_add, hx, hy]

/-- The structure `V_L` of a product is given by the extended product. -/
theorem extS_strM {m : V →ₗ[K] V →ₗ[K] V} {m' : L ⊗[K] V →ₗ[L] L ⊗[K] V →ₗ[L] L ⊗[K] V}
    (h : ∀ x y : V, m' (1 ⊗ₜ x) (1 ⊗ₜ y) = 1 ⊗ₜ m x y) : extS (L := L) (strM m) = strM m' :=
  funext fun _ => one_ext _ _ fun x => by
    rw [extS_emb]
    induction x using tp_induction with
    | h r v =>
      rw [map_smul, map_smul, map_smul, ← algebraMap_smul L r (emb (L := L) (one K L V) 2 _), map_smul,
        algebraMap_smul, strM_tprod, emb_tprod, emb_tprod, strM_tprod]
      exact congrArg _ (congrArg _ (funext fun _ => (h _ _).symm))
    | ha x y hx hy => simp only [map_add, hx, hy]

/-- Two bilinear maps on `L ⊗ V` are equal if they agree on `V`. -/
theorem bilin_ext {X : Type*} [AddCommGroup X] [Module L X] {b b' : L ⊗[K] V →ₗ[L] L ⊗[K] V →ₗ[L] X}
    (h : ∀ x y : V, b (1 ⊗ₜ x) (1 ⊗ₜ y) = b' (1 ⊗ₜ x) (1 ⊗ₜ y)) : b = b' := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  have hs : ∀ (a : L) (v : V), a ⊗ₜ[K] v = a • (1 : L) ⊗ₜ[K] v := fun a v => by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  induction x with
  | tmul a v =>
    induction y with
    | tmul c w => rw [hs a, hs c]; simp only [map_smul, LinearMap.smul_apply, h]
    | add y y' hy hy' => rw [map_add, map_add, hy, hy']
  | add x x' hx hx' => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hx, hx']

end Extension

end Arche.Lessons.MissingAlgebra.Descent.EgFormsBase
