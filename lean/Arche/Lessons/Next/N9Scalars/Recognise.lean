import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Arche.Lessons.Next.N9Scalars.NearMisses

/-!
# Which of these are tensor products?

Certificate for `x.mod.scalars.recognise.solution`.  A construction on abelian groups is a
`Construction ℤ` of the file `Watts`, and `TensorForm F P` of the file `NearMisses` says that `F` is
naturally isomorphic to `M ↦ P ⊗ M`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Scalars.Recognise

open DirectSum TensorProduct
open Arche.Lessons.Next.N9Scalars.Watts Arche.Lessons.Next.N9Scalars.NearMisses

noncomputable section

-- The given structure of a `ℤ`-module is preferred to the one made from the group.
attribute [local instance 10] AddCommGroup.toIntModule ZSMul.toSMul
  instMulActionIntOfSubtractionMonoid

/-- `nM`, the group of all `n x` with `x ∈ M`. -/
def multiples (n : ℤ) (M : Type) [AddCommGroup M] [Module ℤ M] : Submodule ℤ M :=
  LinearMap.range (n • (LinearMap.id : M →ₗ[ℤ] M))

theorem mem_multiples {n : ℤ} {M : Type} [AddCommGroup M] [Module ℤ M] {x : M} :
    x ∈ multiples n M ↔ ∃ y, n • y = x := Iff.rfl

theorem map_multiples (n : ℤ) {M N : Type} [AddCommGroup M] [Module ℤ M] [AddCommGroup N]
    [Module ℤ N] (f : M →ₗ[ℤ] N) {x : M} (hx : x ∈ multiples n M) : f x ∈ multiples n N := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨f y, (map_smul f n y).symm⟩

/-! ### The five constructions -/

/-- (a) `M ↦ M ⊕ M/6M`. -/
def ConA : Construction.{0, 0} ℤ where
  obj M _ _ := M × (M ⧸ multiples 6 M)
  group _ _ _ := inferInstance
  map f := (LinearMap.prodMap f
    ((multiples 6 _).mapQ (multiples 6 _) f fun _ => map_multiples 6 f)).toAddMonoidHom
  map_id M _ _ := AddMonoidHom.ext fun ⟨x, y⟩ => by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rfl
  map_comp g f := AddMonoidHom.ext fun ⟨x, y⟩ => by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rfl
  map_add f f' := AddMonoidHom.ext fun ⟨x, y⟩ => by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rfl

/-- (b) `M ↦ 2M`. -/
def ConB : Construction.{0, 0} ℤ where
  obj M _ _ := multiples 2 M
  group _ _ _ := inferInstance
  map f := (f.restrict fun _ => map_multiples 2 f).toAddMonoidHom
  map_id _ _ _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl

/-- (c) `M ↦ M/T(M)`, where `T(M)` is the group of the elements of finite order. -/
def ConC : Construction.{0, 0} ℤ where
  obj M _ _ := M ⧸ AddCommGroup.torsion M
  group _ _ _ := inferInstance
  map f := QuotientAddGroup.map _ _ f.toAddMonoidHom fun _ hx =>
    AddMonoidHom.isOfFinAddOrder f.toAddMonoidHom hx
  map_id _ _ _ := QuotientAddGroup.addMonoidHom_ext _ rfl
  map_comp _ _ := QuotientAddGroup.addMonoidHom_ext _ rfl
  map_add _ _ := QuotientAddGroup.addMonoidHom_ext _ rfl

/-- `M ↦ Hom(Q, M)`, where `f` acts by composition. -/
def ConHom (Q : Type) [AddCommGroup Q] [Module ℤ Q] : Construction.{0, 0} ℤ where
  obj M _ _ := Q →ₗ[ℤ] M
  group _ _ _ := inferInstance
  map f := AddMonoidHom.mk' (fun u => f.comp u) fun u v => LinearMap.comp_add u v f
  map_id _ _ _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl

/-! ### Step 1 -/

/-- `6M` is the product of the ideal `6ℤ` with `M`. -/
theorem ideal_smul (M : Type) [AddCommGroup M] [Module ℤ M] :
    (Ideal.span {(6 : ℤ)} • ⊤ : Submodule ℤ M) = multiples 6 M := by
  ext x
  rw [Submodule.ideal_span_singleton_smul]
  constructor
  · intro h
    obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 h
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact Submodule.smul_mem_pointwise_smul y (6 : ℤ) ⊤ trivial

/-- The isomorphism `(ℤ ⊕ ℤ/6) ⊗ M ≅ ℤ ⊗ M ⊕ ℤ/6 ⊗ M ≅ M ⊕ M/6M`. -/
def isoA (M : Type) [AddCommGroup M] [Module ℤ M] :
    (ℤ × (ℤ ⧸ Ideal.span {(6 : ℤ)})) ⊗[ℤ] M ≃ₗ[ℤ] M × (M ⧸ multiples 6 M) :=
  (TensorProduct.prodLeft ℤ ℤ ℤ (ℤ ⧸ Ideal.span {(6 : ℤ)}) M).trans
    ((TensorProduct.lid ℤ M).prodCongr
      ((TensorProduct.quotTensorEquivQuotSMul M (Ideal.span {(6 : ℤ)})).trans
        (Submodule.quotEquivOfEq _ _ (ideal_smul M))))

theorem isoA_tmul (M : Type) [AddCommGroup M] [Module ℤ M] (a r : ℤ) (m : M) :
    isoA M ((a, Ideal.Quotient.mk _ r) ⊗ₜ m) = (a • m, Submodule.Quotient.mk (r • m)) := rfl

theorem formA : TensorForm ConA (ℤ × (ℤ ⧸ Ideal.span {(6 : ℤ)})) := by
  refine ⟨fun M _ _ => (isoA M).toAddEquiv, fun M N _ _ _ _ f t => ?_⟩
  induction t using TensorProduct.inductionOn with
  | add x y hx hy =>
    exact (congrArg _ (map_add _ x y)).trans ((map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans
      ((map_add _ _ _).symm.trans (congrArg _ (map_add _ x y).symm))))
  | tmul p m =>
    obtain ⟨a, r⟩ := p
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [LinearMap.lTensor_tmul]
    change ConA.map f (isoA M _) = isoA N _
    rw [isoA_tmul, isoA_tmul, ← map_smul, ← map_smul]
    rfl

/-- The isomorphism `ℤ³ ⊗ M ≅ M³ ≅ Hom(ℤ³, M)`: a homomorphism is given by three elements. -/
def isoD (M : Type) [AddCommGroup M] [Module ℤ M] :
    (Fin 3 → ℤ) ⊗[ℤ] M ≃ₗ[ℤ] ((Fin 3 → ℤ) →ₗ[ℤ] M) :=
  ((TensorProduct.comm ℤ _ M).trans (TensorProduct.piScalarRight ℤ ℤ M (Fin 3))).trans
    ((Pi.basisFun ℤ (Fin 3)).constr ℤ)

theorem isoD_tmul (M : Type) [AddCommGroup M] [Module ℤ M] (x : Fin 3 → ℤ) (m : M) (i : Fin 3) :
    isoD M (x ⊗ₜ m) (Pi.basisFun ℤ (Fin 3) i) = x i • m := by
  simp only [isoD, LinearEquiv.trans_apply, Module.Basis.constr_basis, TensorProduct.comm_tmul,
    TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]

theorem formD : TensorForm (ConHom (Fin 3 → ℤ)) (Fin 3 → ℤ) := by
  refine ⟨fun M _ _ => (isoD M).toAddEquiv, fun M N _ _ _ _ f t => ?_⟩
  induction t using TensorProduct.inductionOn with
  | add x y hx hy =>
    exact (congrArg _ (map_add _ x y)).trans ((map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans
      ((map_add _ _ _).symm.trans (congrArg _ (map_add _ x y).symm))))
  | tmul x m =>
    refine (Pi.basisFun ℤ (Fin 3)).ext fun i => ?_
    change f (isoD M (x ⊗ₜ m) (Pi.basisFun ℤ (Fin 3) i)) =
      isoD N (x ⊗ₜ f m) (Pi.basisFun ℤ (Fin 3) i)
    rw [isoD_tmul, isoD_tmul, map_smul]

/-! ### Step 2 -/

/-- `2(ℤ/2) = 0`. -/
theorem valueB : Subsingleton (ConB.obj (ZMod 2)) := by
  have z (x : ConB.obj (ZMod 2)) : x.1 = 0 := by
    obtain ⟨x, y, rfl⟩ := x
    change (2 : ℤ) • y = 0
    revert y
    decide
  exact ⟨fun x y => Subtype.ext ((z x).trans (z y).symm)⟩

/-- `2 : 2ℤ → 2ℤ` is not surjective: `2` is not in the image. -/
theorem mapB : ¬ Function.Surjective (ConB.map two) := fun h => by
  obtain ⟨⟨_, y, rfl⟩, hx⟩ := h ⟨2, 1, rfl⟩
  have e : 2 * (2 * y) = 2 := congrArg Subtype.val hx
  omega

/-- A sequence `X → Y → 0` is exact at `Y` only if the first map is surjective. -/
theorem not_exact {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] {a : X →+ Y}
    {b : Y →+ Z} (hZ : Subsingleton Z) (ha : ¬ Function.Surjective a) : ¬ Function.Exact a b :=
  fun h => ha fun y => (h y).1 (Subsingleton.elim _ _)

theorem refute {F : Construction.{0, 0} ℤ} (h : ¬ Function.Exact (F.map two) (F.map mod2)) :
    ¬ IsTensor F := fun t => h (t.keepsCokernels _ _ _ two mod2 two_mod2_exact mod2_surjective).1

/-! ### Step 3 -/

/-- `T(ℤ) = 0`. -/
theorem torsion_int : AddCommGroup.torsion ℤ = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => ?_
  obtain ⟨n, hn, h⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hx
  exact (smul_eq_zero.1 h).resolve_left hn.ne'

theorem valueC : Subsingleton (ConC.obj (ZMod 2)) := by
  have z (x : ConC.obj (ZMod 2)) : x = 0 := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact (QuotientAddGroup.eq_zero_iff x).2 (isOfFinAddOrder_of_finite x)
  exact ⟨fun x y => (z x).trans (z y).symm⟩

/-- `ℤ/T(ℤ) = ℤ`, and the first map remains multiplication by `2`. -/
theorem mapC : ¬ Function.Surjective (ConC.map two) := fun h => by
  obtain ⟨x, hx⟩ := h (QuotientAddGroup.mk (1 : ℤ))
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  have e : 2 * x - 1 ∈ AddCommGroup.torsion ℤ := QuotientAddGroup.eq_iff_sub_mem.1 hx
  rw [torsion_int, AddSubgroup.mem_bot] at e
  omega

/-! ### Step 4 -/

/-- A homomorphism `ℚ → ℤ` is `0`: its value at `x` is `n` times its value at `x/n`. -/
theorem hom_rat_int (u : ℚ →ₗ[ℤ] ℤ) : u = 0 := by
  have div (x : ℚ) (n : ℤ) (hn : 1 ≤ n) : n ∣ u x := by
    refine ⟨u (x / n), ?_⟩
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [← smul_eq_mul, ← map_smul, zsmul_eq_mul, mul_div_cancel₀ _ hn']
  refine LinearMap.ext fun x => ?_
  exact Int.eq_zero_of_abs_lt_dvd (div x (|u x| + 1) (by have := abs_nonneg (u x); omega))
    (by omega)

theorem valueE_int : Subsingleton ((ConHom ℚ).obj ℤ) :=
  ⟨fun u v => (hom_rat_int u).trans (hom_rat_int v).symm⟩

/-- A homomorphism `ℚ → ℤ^(I)` has only entries `0`. -/
theorem valueE_free (I : Type) [DecidableEq I] : Subsingleton ((ConHom ℚ).obj (Free ℤ I)) := by
  have z (u : ℚ →ₗ[ℤ] Free ℤ I) : u = 0 := LinearMap.ext fun x => DFinsupp.ext fun i =>
    LinearMap.congr_fun (hom_rat_int ((DirectSum.component ℤ I (fun _ => ℤ) i).comp u)) x
  exact ⟨fun u v => (z u).trans (z v).symm⟩

theorem valueE_rat : (LinearMap.id : ℚ →ₗ[ℤ] ℚ) ≠ 0 := fun h =>
  one_ne_zero (LinearMap.congr_fun h (1 : ℚ))

theorem not_tensorE : ¬ IsTensor (ConHom ℚ) := fun h =>
  valueE_rat ((h.subsingleton valueE_int ℚ).elim _ _)

/-- **x.mod.scalars.recognise.solution.** (a) `M ↦ M ⊕ M/6M` is `(ℤ ⊕ ℤ/6) ⊗ M`, and
(d) `M ↦ Hom(ℤ³, M)` is `ℤ³ ⊗ M`, naturally. (b) `M ↦ 2M`, (c) `M ↦ M/T(M)` and
(e) `M ↦ Hom(ℚ, M)` are not of this form for any group `P`. The exact sequence `ℤ → ℤ → ℤ/2 → 0` is not
respected in (b) and (c), and a presentation of `ℚ` is not respected in (e). -/
theorem recognise :
    TensorForm ConA (ℤ × (ℤ ⧸ Ideal.span {(6 : ℤ)})) ∧
    TensorForm (ConHom (Fin 3 → ℤ)) (Fin 3 → ℤ) ∧
    (Function.Exact two mod2 ∧ Function.Surjective mod2) ∧
    (¬ IsTensor ConB ∧ Subsingleton (ConB.obj (ZMod 2)) ∧
      ¬ Function.Exact (ConB.map two) (ConB.map mod2)) ∧
    (¬ IsTensor ConC ∧ Subsingleton (ConC.obj (ZMod 2)) ∧
      ¬ Function.Exact (ConC.map two) (ConC.map mod2)) ∧
    (¬ IsTensor (ConHom ℚ) ∧ Subsingleton ((ConHom ℚ).obj ℤ) ∧
      ∃ (I J : Type) (_ : DecidableEq I) (_ : DecidableEq J) (f : Free ℤ J →ₗ[ℤ] Free ℤ I)
        (g : Free ℤ I →ₗ[ℤ] ℚ), (Function.Exact f g ∧ Function.Surjective g) ∧
        Subsingleton ((ConHom ℚ).obj (Free ℤ J)) ∧ Subsingleton ((ConHom ℚ).obj (Free ℤ I)) ∧
        ¬ Function.Surjective ((ConHom ℚ).map g)) := by
  have hB := not_exact (b := ConB.map mod2) valueB mapB
  have hC := not_exact (b := ConC.map mod2) valueC mapC
  refine ⟨formA, formD, ⟨two_mod2_exact, mod2_surjective⟩, ⟨refute hB, valueB, hB⟩,
    ⟨refute hC, valueC, hC⟩, not_tensorE, valueE_int, ?_⟩
  obtain ⟨I, J, _, _, f, g, h⟩ := presentation (R := ℤ) ℚ
  refine ⟨I, J, _, _, f, g, h, valueE_free J, valueE_free I, fun hs => ?_⟩
  have := valueE_free I
  exact valueE_rat (hs.subsingleton.elim _ _)

end

end Arche.Lessons.Next.N9Scalars.Recognise
