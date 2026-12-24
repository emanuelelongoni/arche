import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Opposite
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# Modules as ring maps into additive maps

Certificates for `mod.first.action.proof`, `mod.first.cayley.proof` and
`mod.first.false-sides.witness`.  Rings have a `1` and need not be commutative.
The ring `End(A)` is `AddMonoid.End A`: additive maps, added by values and multiplied by
composition.
-/

namespace Arche.Lessons.First.W6Modules.Action

/-- The product `ra` taken in a named left module structure `m`. -/
def act {R A : Type*} [Ring R] [AddCommGroup A] (m : Module R A) (r : R) (a : A) : A :=
  letI := m
  r • a

section Laws

variable {R A : Type*} [Ring R] [AddCommGroup A]

theorem act_add (m : Module R A) (r : R) (a b : A) : act m r (a + b) = act m r a + act m r b :=
  letI := m; smul_add r a b

theorem add_act (m : Module R A) (r s : R) (a : A) : act m (r + s) a = act m r a + act m s a :=
  letI := m; add_smul r s a

theorem mul_act (m : Module R A) (r s : R) (a : A) : act m (r * s) a = act m r (act m s a) :=
  letI := m; mul_smul r s a

theorem one_act (m : Module R A) (a : A) : act m 1 a = a :=
  letI := m; one_smul R a

/-- Two module structures with the same products are equal. -/
theorem module_ext {m m' : Module R A} (h : ∀ r a, act m r a = act m' r a) : m = m' :=
  Module.ext' m m' h

/-- A left module structure from a product satisfying the four laws of a module. -/
@[reducible] def ofLaws (f : R → A → A) (h₁ : ∀ r a b, f r (a + b) = f r a + f r b)
    (h₂ : ∀ r s a, f (r + s) a = f r a + f s a) (h₃ : ∀ r s a, f (r * s) a = f r (f s a))
    (h₄ : ∀ a, f 1 a = a) : Module R A :=
  letI : SMul R A := ⟨f⟩
  Module.ofMinimalAxioms h₁ h₂ h₃ h₄

theorem act_ofLaws (f : R → A → A) (h₁ h₂ h₃ h₄) (r : R) (a : A) :
    act (ofLaws f h₁ h₂ h₃ h₄) r a = f r a := rfl

/-- Step 1, first law: `λ_r` is additive. -/
def lam (m : Module R A) (r : R) : AddMonoid.End A :=
  AddMonoidHom.mk' (act m r) (act_add m r)

theorem lam_apply (m : Module R A) (r : R) (a : A) : lam m r a = act m r a := rfl

/-- Step 1: `r ↦ λ_r` is a ring homomorphism, each property being one law of a module. -/
def toHom (m : Module R A) : R →+* AddMonoid.End A :=
  RingHom.mk'
    { toFun := lam m
      map_one' := AddMonoidHom.ext fun a => one_act m a
      map_mul' := fun r s => AddMonoidHom.ext fun a => mul_act m r s a }
    fun r s => AddMonoidHom.ext fun a => add_act m r s a

theorem toHom_apply (m : Module R A) (r : R) (a : A) : toHom m r a = act m r a := rfl

/-- Step 2: a ring homomorphism `ρ` gives the module structure `ra = ρ(r)(a)`. -/
@[reducible] def ofHom (ρ : R →+* AddMonoid.End A) : Module R A :=
  ofLaws (fun r a => ρ r a)
    (fun r a b => (ρ r).map_add a b)
    (fun r s a => by rw [ρ.map_add]; rfl)
    (fun r s a => by rw [ρ.map_mul]; rfl)
    (fun a => by rw [ρ.map_one]; rfl)

theorem act_ofHom (ρ : R →+* AddMonoid.End A) (r : R) (a : A) : act (ofHom ρ) r a = ρ r a := rfl

/-- Step 3, starting with an action. -/
theorem ofHom_toHom (m : Module R A) : ofHom (toHom m) = m :=
  module_ext fun r a => by rw [act_ofHom, toHom_apply]

/-- Step 3, starting with a ring homomorphism. -/
theorem toHom_ofHom (ρ : R →+* AddMonoid.End A) : toHom (ofHom ρ) = ρ :=
  RingHom.ext fun r => AddMonoidHom.ext fun a =>
    (toHom_apply (ofHom ρ) r a).trans (act_ofHom ρ r a)

/-- The correspondence of part (c). -/
def correspondence : Module R A ≃ (R →+* AddMonoid.End A) where
  toFun := toHom
  invFun := ofHom
  left_inv := ofHom_toHom
  right_inv := toHom_ofHom

end Laws

/-- Certifies `mod.first.action.proof`: parts (a), (b) and (c) of `mod.first.action`. -/
theorem action (R A : Type*) [Ring R] [AddCommGroup A] :
    (∀ m : Module R A, (∀ r a b, act m r (a + b) = act m r a + act m r b) ∧
      ∃ l : R →+* AddMonoid.End A, ∀ r a, l r a = act m r a) ∧
    (∀ ρ : R →+* AddMonoid.End A, ∃ m : Module R A, ∀ r a, act m r a = ρ r a) ∧
    (∃ e : Module R A ≃ (R →+* AddMonoid.End A),
      (∀ m r a, e m r a = act m r a) ∧ ∀ ρ r a, act (e.symm ρ) r a = ρ r a) :=
  ⟨fun m => ⟨act_add m, toHom m, toHom_apply m⟩, fun ρ => ⟨ofHom ρ, act_ofHom ρ⟩,
    correspondence, toHom_apply, act_ofHom⟩

/-! ### The ring acts on itself -/

section Cayley

variable {R : Type*} [Ring R]

/-- The additive group of `R` as a left `R`-module by multiplication. -/
@[reducible] def regular (R : Type*) [Ring R] : Module R R :=
  ofLaws (fun r x => r * x) mul_add add_mul mul_assoc one_mul

/-- `λ : R → End(R,+)`, a ring homomorphism by `mod.first.action`. -/
def left (R : Type*) [Ring R] : R →+* AddMonoid.End R := toHom (regular R)

theorem left_apply (r x : R) : left R r x = r * x := rfl

/-- Step 1: compare the values at `1`. -/
theorem left_injective : Function.Injective (left R) := fun r s h => by
  have h1 : left R r 1 = left R s 1 := by rw [h]
  rwa [left_apply, left_apply, mul_one, mul_one] at h1

/-- Step 2, the converse: `f = λ_r` with `r = f(1)`. -/
theorem eq_left_of_comm (f : AddMonoid.End R) (h : ∀ x s, f (x * s) = f x * s) :
    f = left R (f 1) :=
  AddMonoidHom.ext fun s => by
    calc f s = f (1 * s) := by rw [one_mul]
      _ = f 1 * s := h 1 s

/-- Certifies `mod.first.cayley.proof`: parts (a) and (b) of `mod.first.cayley`. -/
theorem cayley (R : Type*) [Ring R] :
    ∃ l : R →+* AddMonoid.End R, (∀ r x, l r x = r * x) ∧
      Function.Injective l ∧
      (∃ (S : Subring (AddMonoid.End R)) (e : R ≃+* S), ∀ r, (e r : AddMonoid.End R) = l r) ∧
      ∀ f : AddMonoid.End R,
        ((∃ r, f = l r) ↔ ∀ x s, f (x * s) = f x * s) ∧ ∀ r, f = l r → r = f 1 := by
  refine ⟨left R, left_apply, left_injective, ⟨(left R).range,
    RingEquiv.ofBijective (left R).rangeRestrict
      ⟨fun r s h => left_injective (congrArg Subtype.val h), (left R).rangeRestrict_surjective⟩,
    fun r => rfl⟩, fun f => ⟨⟨?_, fun h => ⟨f 1, eq_left_of_comm f h⟩⟩, ?_⟩⟩
  · rintro ⟨r, rfl⟩ x s
    exact (mul_assoc r x s).symm
  · rintro r rfl
    exact (mul_one r).symm

end Cayley

/-! ### Scalars on the other side -/

/-- A right module structure on `M`: a product `m · r` with the four laws. -/
@[ext] structure RightModule (R M : Type*) [Ring R] [AddCommGroup M] where
  /-- the product `m · r` -/
  op : M → R → M
  add_op : ∀ m n r, op (m + n) r = op m r + op n r
  op_add : ∀ m r s, op m (r + s) = op m r + op m s
  op_mul : ∀ m r s, op m (r * s) = op (op m r) s
  op_one : ∀ m, op m 1 = m

/-- The claim of `mod.first.false-sides` for one left module: the rule `m · r = rm` gives a right
module. -/
def SidesClaim {R M : Type*} [Ring R] [AddCommGroup M] (l : Module R M) : Prop :=
  ∃ N : RightModule R M, ∀ m r, N.op m r = act l r m

section Sides

open Matrix

/-- Columns of length two, with the product of a matrix and a column. -/
@[reducible] def columns (K : Type*) [CommRing K] :
    Module (Matrix (Fin 2) (Fin 2) K) (Fin 2 → K) :=
  ofLaws (fun r v => r *ᵥ v) (fun r v w => mulVec_add r v w) (fun r s v => add_mulVec r s v)
    (fun r s v => (mulVec_mulVec v r s).symm) one_mulVec

theorem act_columns {K : Type*} [CommRing K] (r : Matrix (Fin 2) (Fin 2) K) (v : Fin 2 → K) :
    act (columns K) r v = r *ᵥ v := rfl

variable {R M : Type*} [Ring R] [AddCommGroup M]

/-- For the new rule the two factors have changed places. -/
theorem swapped (l : Module R M) (m : M) (r s : R) :
    act l s (act l r m) = act l (s * r) m := (mul_act l s r m).symm

/-- Over a commutative ring the rule gives a right module. -/
theorem sides_of_comm {R M : Type*} [CommRing R] [AddCommGroup M] (l : Module R M) :
    SidesClaim l :=
  ⟨{ op := fun m r => act l r m
     add_op := fun m n r => act_add l r m n
     op_add := fun m r s => add_act l r s m
     op_mul := fun m r s => by rw [swapped, mul_comm]
     op_one := one_act l }, fun _ _ => rfl⟩

/-- The left `R`-modules are the right `Rᵒᵖ`-modules, by the rule `m · r = rm`. -/
def leftEquivRightOp : Module R M ≃ RightModule Rᵐᵒᵖ M where
  toFun l :=
    { op := fun m r => act l r.unop m
      add_op := fun m n r => act_add l r.unop m n
      op_add := fun m r s => add_act l r.unop s.unop m
      op_mul := fun m _ _ => mul_act l _ _ m
      op_one := one_act l }
  invFun N := ofLaws (fun r m => N.op m (.op r)) (fun _ m n => N.add_op m n _)
    (fun r s m => N.op_add m (.op r) (.op s)) (fun r s m => N.op_mul m (.op s) (.op r)) N.op_one
  left_inv _ := module_ext fun _ _ => rfl
  right_inv _ := RightModule.ext rfl

/-- Certifies `mod.first.false-sides.witness`.  For every field `K` the two matrix units and the
column of the prose refute the claim for the module of columns; only the associative law fails;
the claim holds over commutative rings; left `R`-modules are right `Rᵒᵖ`-modules. -/
theorem falseSides :
    (∀ (K : Type*) [Field K],
      let l := columns K
      let r : Matrix (Fin 2) (Fin 2) K := !![0, 1; 0, 0]
      let s : Matrix (Fin 2) (Fin 2) K := !![0, 0; 1, 0]
      let m : Fin 2 → K := ![1, 0]
      r * s = !![1, 0; 0, 0] ∧ act l (r * s) m = m ∧ act l r m = 0 ∧ act l s (act l r m) = 0 ∧
        act l (r * s) m ≠ act l s (act l r m) ∧ ¬ SidesClaim l) ∧
    (∀ (R M : Type*) [Ring R] [AddCommGroup M] (l : Module R M),
      (∀ m r s, act l s (act l r m) = act l (s * r) m) ∧
      (∀ m n r, act l r (m + n) = act l r m + act l r n) ∧
      (∀ m r s, act l (r + s) m = act l r m + act l s m) ∧ ∀ m, act l 1 m = m) ∧
    (∀ (R M : Type*) [CommRing R] [AddCommGroup M] (l : Module R M), SidesClaim l) ∧
    (∀ (R M : Type*) [Ring R] [AddCommGroup M], ∃ e : Module R M ≃ RightModule Rᵐᵒᵖ M,
      ∀ l m r, (e l).op m (.op r) = act l r m) := by
  refine ⟨fun K _ => ?_, fun R M _ _ l => ⟨swapped l, fun m n r => act_add l r m n,
    fun m r s => add_act l r s m, one_act l⟩, fun R M _ _ l => sides_of_comm l,
    fun R M _ _ => ⟨leftEquivRightOp, fun _ _ _ => rfl⟩⟩
  intro l r s m
  have hrs : r * s = !![1, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [r, s, Matrix.mul_apply]
  have h1 : act l (r * s) m = m := by
    rw [hrs, act_columns]; ext i; fin_cases i <;> simp [m]
  have h2 : act l r m = 0 := by
    rw [act_columns]; ext i; fin_cases i <;> simp [r, m]
  have h3 : act l s (act l r m) = 0 := by rw [h2, act_columns, mulVec_zero]
  have h4 : act l (r * s) m ≠ act l s (act l r m) := by
    rw [h1, h3]
    intro h
    exact one_ne_zero (congrFun h 0 : (1 : K) = 0)
  refine ⟨hrs, h1, h2, h3, h4, ?_⟩
  rintro ⟨N, hN⟩
  apply h4
  rw [← hN, N.op_mul, hN, hN]

end Sides

end Arche.Lessons.First.W6Modules.Action
