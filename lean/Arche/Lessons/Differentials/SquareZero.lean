import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Tactic
import Arche.Lessons.Differentials.Lifting

/-!
# Two liftings differ by a derivation

Certificate of `ring.differentials.square-zero.proof`. The two lemmas `exists_algHom_add` and
`exists_derivation` are the computation of Step 1 for a module `M` with a map `j : M → C` whose
values have products zero; they are used again for `I/I²` and for the dual numbers.
-/

namespace Arche.Lessons.Differentials.SquareZero

open Arche.Lessons.Differentials KaehlerDifferential

universe u v w

variable {A : Type u} {B : Type v} {C : Type w} [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra A C]

section Core

variable {M : Type*} [AddCommGroup M] [Module A M] [Module B M]

/-- Step 1, one direction: `ψ + D` is a homomorphism of `A`-algebras. -/
theorem exists_algHom_add (ψ : B →ₐ[A] C) (j : M →+ C) (hj : ∀ b m, j (b • m) = ψ b * j m)
    (hj0 : ∀ m m', j m * j m' = 0) (D : Derivation A B M) :
    ∃ ψ' : B →ₐ[A] C, ∀ b, ψ' b = ψ b + j (D b) := by
  refine ⟨{ toFun := fun b => ψ b + j (D b)
            map_one' := by simp
            map_zero' := by simp
            map_add' := fun x y => by simp only [map_add]; ring
            map_mul' := fun x y => ?_
            commutes' := fun a => by simp }, fun b => rfl⟩
  rw [D.leibniz, map_mul, map_add, hj, hj]
  linear_combination -hj0 (D x) (D y)

/-- Step 1, the other direction: the difference of two homomorphisms is a derivation. -/
theorem exists_derivation [IsScalarTower A B M] (ψ ψ' : B →ₐ[A] C) (j : M →+ C)
    (hinj : Function.Injective j)
    (hj : ∀ b m, j (b • m) = ψ b * j m) (hj0 : ∀ m m', j m * j m' = 0)
    (h : ∀ b, ∃ m, j m = ψ' b - ψ b) :
    ∃ D : Derivation A B M, ∀ b, j (D b) = ψ' b - ψ b := by
  choose D hD using h
  refine ⟨Derivation.mk' { toFun := D, map_add' := fun x y => hinj ?_,
                           map_smul' := fun a x => hinj ?_ } fun x y => hinj ?_, hD⟩
  · rw [map_add, hD, hD, hD, map_add, map_add]; ring
  · rw [RingHom.id_apply, ← algebraMap_smul B a (D x), hj, hD, hD, Algebra.smul_def, map_mul,
      map_mul, AlgHom.commutes, AlgHom.commutes]; ring
  · change j (D (x * y)) = j (x • D y + y • D x)
    have h0 := hj0 (D x) (D y)
    rw [hD, hD] at h0
    rw [map_add, hj, hj, hD, hD, hD, map_mul, map_mul]
    linear_combination h0

end Core

section Module

variable {N : Ideal C}

/-- `N` is a module over `C/N`, because `N² = 0`. -/
@[reducible] def quotientModule (hN : N ^ 2 = ⊥) : Module (C ⧸ N) N :=
  Module.IsTorsionBySet.module (I := N) (fun n c => Subtype.ext (mul_eq_zero_of_sq hN c.2 n.2))

/-- The ideal `N` with the structure of a `B`-module that comes from `φ : B → C/N`. -/
@[nolint unusedArguments]
def Small (_ : N ^ 2 = ⊥) (_ : B →ₐ[A] C ⧸ N) : Type w := N

variable (hN : N ^ 2 = ⊥) (φ : B →ₐ[A] C ⧸ N)

instance : AddCommGroup (Small hN φ) := inferInstanceAs (AddCommGroup N)
instance : Module A (Small hN φ) := inferInstanceAs (Module A N)
instance : Module B (Small hN φ) :=
  letI := quotientModule hN
  Module.compHom N φ.toRingHom

/-- The inclusion of `N` in `C`. -/
def incl : Small hN φ →+ C := N.subtype.toAddMonoidHom

theorem incl_injective : Function.Injective (incl hN φ) := Subtype.val_injective

theorem incl_mem (n : Small hN φ) : incl hN φ n ∈ N := n.2

theorem exists_incl {c : C} (hc : c ∈ N) : ∃ n, incl hN φ n = c := ⟨⟨c, hc⟩, rfl⟩

theorem incl_mul (n n' : Small hN φ) : incl hN φ n * incl hN φ n' = 0 :=
  mul_eq_zero_of_sq hN (incl_mem hN φ n) (incl_mem hN φ n')

/-- `b` acts on `N` as every element of `C` in the class `φ(b)`. -/
theorem incl_smul (b : B) (c : C) (hc : Ideal.Quotient.mk N c = φ b) (n : Small hN φ) :
    incl hN φ (b • n) = c * incl hN φ n := by
  let := quotientModule hN
  have : b • n = (φ b • (show N from n) : N) := rfl
  rw [this, ← hc]
  rfl

theorem incl_smul_base (a : A) (n : Small hN φ) :
    incl hN φ (a • n) = algebraMap A C a * incl hN φ n :=
  Algebra.smul_def a (n.1 : C)

instance : IsScalarTower A B (Small hN φ) := by
  refine IsScalarTower.of_algebraMap_smul fun a n => incl_injective hN φ ?_
  rw [incl_smul hN φ _ (algebraMap A C a), incl_smul_base]
  rw [AlgHom.commutes]; rfl

/-- **`ring.differentials.square-zero` (a)**: the liftings of `φ` are exactly the maps `ψ + D`. -/
theorem lifts_iff (ψ : B →ₐ[A] C) (hψ : IsLift φ ψ) :
    (∀ D : Derivation A B (Small hN φ), ∃ ψ' : B →ₐ[A] C, IsLift φ ψ' ∧
      ∀ b, ψ' b = ψ b + incl hN φ (D b)) ∧
    (∀ ψ' : B →ₐ[A] C, IsLift φ ψ' → ∃! D : Derivation A B (Small hN φ),
      ∀ b, ψ' b = ψ b + incl hN φ (D b)) := by
  constructor
  · intro D
    obtain ⟨ψ', h⟩ := exists_algHom_add ψ (incl hN φ) (fun b m => incl_smul hN φ b _ (hψ b) m)
      (incl_mul hN φ) D
    refine ⟨ψ', fun b => ?_, h⟩
    rw [h, map_add, hψ, Ideal.Quotient.eq_zero_iff_mem.2 (incl_mem hN φ _), add_zero]
  · intro ψ' hψ'
    obtain ⟨D, hD⟩ := exists_derivation ψ ψ' (incl hN φ) (incl_injective hN φ)
      (fun b m => incl_smul hN φ b _ (hψ b) m) (incl_mul hN φ)
      (fun b => exists_incl hN φ (Ideal.Quotient.eq.1 ((hψ' b).trans (hψ b).symm)))
    refine ⟨D, fun b => by rw [hD]; ring, fun D' hD' => Derivation.ext fun b => ?_⟩
    apply incl_injective hN φ
    rw [hD, hD']; ring

end Module

/-- Step 2, first half, for test algebras in every universe. -/
theorem unramified_of_subsingleton (h : Subsingleton Ω[B⁄A]) : Unramified'.{u, v, w} A B := by
  intro C _ _ N hN φ ψ₁ ψ₂ h₁ h₂
  obtain ⟨D, hD, -⟩ := (lifts_iff hN φ ψ₁ h₁).2 ψ₂ h₂
  ext b
  have : D b = 0 := by
    rw [← D.liftKaehlerDifferential_comp_D b, Subsingleton.elim (KaehlerDifferential.D A B b) 0,
      map_zero]
  rw [hD, this, map_zero, add_zero]

/-- Step 2, second half: the two liftings `b` and `b + ε db` to the dual numbers. -/
theorem subsingleton_of_unramified (h : Unramified'.{u, v, v} A B) : Subsingleton Ω[B⁄A] := by
  let : Module Bᵐᵒᵖ Ω[B⁄A] := Module.compHom _ ((RingHom.id B).fromOpposite mul_comm)
  have : IsCentralScalar B Ω[B⁄A] := ⟨fun _ _ => rfl⟩
  let C := TrivSqZeroExt B Ω[B⁄A]
  let N : Ideal C := RingHom.ker (TrivSqZeroExt.fstHom A B Ω[B⁄A]).toRingHom
  have hN : N ^ 2 = ⊥ := by
    rw [eq_bot_iff, pow_two, Ideal.mul_le]
    intro x hx y hy
    have hx' : x.fst = 0 := hx
    have hy' : y.fst = 0 := hy
    rw [Ideal.mem_bot]
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [TrivSqZeroExt.fst_mul, hx', zero_mul]; rfl
    · rw [TrivSqZeroExt.snd_mul, hx', hy', zero_smul, MulOpposite.op_zero, zero_smul, add_zero]; rfl
  let ψ : B →ₐ[A] C := TrivSqZeroExt.inlAlgHom A B Ω[B⁄A]
  let j : Ω[B⁄A] →+ C := (TrivSqZeroExt.inrHom B Ω[B⁄A]).toAddMonoidHom
  obtain ⟨ψ', hψ'⟩ := exists_algHom_add ψ j
    (fun b m => (TrivSqZeroExt.inl_mul_inr b m).symm) (fun m m' => TrivSqZeroExt.inr_mul_inr _ _ _)
    (KaehlerDifferential.D A B)
  have key : ψ = ψ' := h C N hN ((Ideal.Quotient.mkₐ A N).comp ψ) ψ ψ' (fun b => rfl) (fun b => by
    rw [hψ', map_add]
    have hm : j (KaehlerDifferential.D A B b) ∈ N :=
      TrivSqZeroExt.fst_inr B (KaehlerDifferential.D A B b)
    exact (congrArg _ (Ideal.Quotient.eq_zero_iff_mem.2 hm)).trans (add_zero _))
  have hd : ∀ b, KaehlerDifferential.D A B b = 0 := by
    intro b
    have h1 : ψ b = ψ b + j (KaehlerDifferential.D A B b) := by rw [← hψ', ← key]
    have h2 : j (KaehlerDifferential.D A B b) = 0 := left_eq_add.1 h1
    exact TrivSqZeroExt.inr_injective (h2.trans (TrivSqZeroExt.inr_zero _).symm)
  have ht : (⊤ : Submodule B Ω[B⁄A]) = ⊥ := by
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_eq_bot]
    rintro _ ⟨b, rfl⟩
    exact hd b
  exact (Submodule.subsingleton_iff B).1 (subsingleton_of_bot_eq_top ht.symm)

/-- **`ring.differentials.square-zero` (b)**. -/
theorem unramified_iff : Unramified'.{u, v, v} A B ↔ Subsingleton Ω[B⁄A] :=
  ⟨subsingleton_of_unramified, unramified_of_subsingleton⟩

/-- The certificate of `ring.differentials.square-zero.proof`: parts (a) and (b). -/
theorem certificate (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B] :
    (∀ (C : Type w) [CommRing C] [Algebra A C] (N : Ideal C) (hN : N ^ 2 = ⊥)
      (φ : B →ₐ[A] C ⧸ N) (ψ : B →ₐ[A] C), IsLift φ ψ →
      (∀ D : Derivation A B (Small hN φ), ∃ ψ' : B →ₐ[A] C, IsLift φ ψ' ∧
        ∀ b, ψ' b = ψ b + incl hN φ (D b)) ∧
      (∀ ψ' : B →ₐ[A] C, IsLift φ ψ' → ∃! D : Derivation A B (Small hN φ),
        ∀ b, ψ' b = ψ b + incl hN φ (D b))) ∧
    (Unramified'.{u, v, v} A B ↔ Subsingleton Ω[B⁄A]) ∧
    (Subsingleton Ω[B⁄A] → Unramified'.{u, v, w} A B) :=
  ⟨fun _ _ _ _ hN φ ψ hψ => lifts_iff hN φ ψ hψ, unramified_iff, unramified_of_subsingleton⟩

end Arche.Lessons.Differentials.SquareZero
