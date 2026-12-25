import Mathlib.Algebra.DualNumber
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic

/-!
# Derivations and first order

`L[ε]` is Mathlib's ring `DualNumber L` of all `a + b ε` with `ε² = 0`.
-/

open Polynomial TrivSqZeroExt

namespace Arche.Lessons.Next.N3Layers.FirstOrder

variable {M L : Type*} [Field M] [Field L] [Algebra M L]

/-- The map `a ↦ a + D(a) ε`. -/
def move (D : L → L) (a : L) : DualNumber L := inl a + D a • DualNumber.eps

theorem fst_move (D : L → L) (a : L) : (move D a).fst = a := by simp [move]
theorem snd_move (D : L → L) (a : L) : (move D a).snd = D a := by simp [move]

/-- `D` is a derivation of `L` over `M`: linear over `M`, with the product rule. -/
def IsDer (M : Type*) [Field M] [Algebra M L] (D : L → L) : Prop :=
  IsLinearMap M D ∧ ∀ a b, D (a * b) = D a * b + a * D b

/-- Step 1, addition. -/
theorem move_add (D : L → L) (a b : L) :
    move D (a + b) = move D a + move D b ↔ D (a + b) = D a + D b := by
  simp [TrivSqZeroExt.ext_iff, fst_move, snd_move]

/-- Step 1, products: the product of two values, because `ε² = 0`. -/
theorem product (D : L → L) (a b : L) :
    move D a * move D b = inl (a * b) + (D a * b + a * D b) • DualNumber.eps := by
  ext
  · simp [move]
  · simp [move]; ring

theorem move_mul (D : L → L) (a b : L) :
    move D (a * b) = move D a * move D b ↔ D (a * b) = D a * b + a * D b := by
  rw [product]
  simp [move, TrivSqZeroExt.ext_iff]

/-- Step 1, constants: elements of `M` are fixed exactly if `D` is `0` on `M`. -/
theorem move_const (D : L → L) (m : M) :
    move D (algebraMap M L m) = inl (algebraMap M L m) ↔ D (algebraMap M L m) = 0 := by
  simp [move, TrivSqZeroExt.ext_iff]

/-- Step 1: for an additive `D` with the product rule, being `0` on `M` is being linear over `M`. -/
theorem linear_iff {D : L → L} (ha : ∀ a b, D (a + b) = D a + D b)
    (hm : ∀ a b, D (a * b) = D a * b + a * D b) :
    (∀ m : M, D (algebraMap M L m) = 0) ↔ IsLinearMap M D := by
  have h1 : D 1 = 0 := by
    have := hm 1 1
    rw [mul_one, mul_one, one_mul] at this
    exact left_eq_add.1 this
  constructor
  · refine fun h => ⟨ha, fun m b => ?_⟩
    rw [Algebra.smul_def, hm, h, zero_mul, zero_add, Algebra.smul_def]
  · intro h m
    rw [Algebra.algebraMap_eq_smul_one, h.map_smul, h1, smul_zero]

/-- Part (a). -/
theorem partA (D : L → L) :
    (∃ φ : L →+* DualNumber L, (∀ a, φ a = inl a + D a • DualNumber.eps) ∧
      ∀ m : M, φ (algebraMap M L m) = inl (algebraMap M L m)) ↔ IsDer M D := by
  constructor
  · rintro ⟨φ, hφ, hM⟩
    have e : ∀ a, φ a = move D a := hφ
    have ha : ∀ a b, D (a + b) = D a + D b := fun a b =>
      (move_add D a b).1 (by rw [← e, ← e, ← e, map_add])
    have hm : ∀ a b, D (a * b) = D a * b + a * D b := fun a b =>
      (move_mul D a b).1 (by rw [← e, ← e, ← e, map_mul])
    exact ⟨(linear_iff ha hm).1 fun m => (move_const D m).1 (by rw [← e, hM]), hm⟩
  · rintro ⟨hl, hm⟩
    have h0 := (linear_iff (M := M) hl.map_add hm).2 hl
    refine ⟨{ toFun := move D
              map_one' := ?_
              map_zero' := ?_
              map_add' := fun a b => (move_add D a b).2 (hl.map_add a b)
              map_mul' := fun a b => (move_mul D a b).2 (hm a b) },
      fun _ => rfl, fun m => (move_const D m).2 (h0 m)⟩
    · simpa using (move_const D (1 : M)).2 (h0 1)
    · simpa using (move_const D (0 : M)).2 (h0 0)

/-- The derivations in this sense are the elements of Mathlib's type `Derivation M L L`. -/
theorem isDer_iff (D : L → L) : IsDer M D ↔ ∃ E : Derivation M L L, ⇑E = D := by
  constructor
  · rintro ⟨hl, hm⟩
    exact ⟨Derivation.mk' hl.mk' fun a b => by simp [hm]; ring, rfl⟩
  · rintro ⟨E, rfl⟩
    exact ⟨E.toLinearMap.isLinear, fun a b => by simp; ring⟩

/-- Step 2: `D(a^i) = i a^{i-1} D(a)`, by the product rule. -/
theorem der_pow {D : L → L} (hD : IsDer M D) (a : L) (i : ℕ) :
    D (a ^ i) = i * a ^ (i - 1) * D a := by
  induction i with
  | zero => simpa using (linear_iff hD.1.map_add hD.2).2 hD.1 (1 : M)
  | succ i ih =>
    rw [pow_succ, hD.2, ih]
    cases i with
    | zero => simp
    | succ i => push_cast; simp only [pow_succ]; ring

/-- Step 2: `D(f(a)) = f'(a) D(a)`. -/
theorem der_value {D : L → L} (hD : IsDer M D) (a : L) (f : M[X]) :
    D (aeval a f) = aeval a (derivative f) * D a := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add, hD.1.map_add, hf, hg, add_mul]
  | monomial i c =>
    rw [aeval_monomial, ← Algebra.smul_def, hD.1.map_smul, der_pow hD, derivative_monomial,
      aeval_monomial, Algebra.smul_def, map_mul, map_natCast]
    ring

/-- Part (b). -/
theorem partB {a : L} (ha : IsSeparable M a) {D : L → L} (hD : IsDer M D) : D a = 0 := by
  have h0 : D 0 = 0 := hD.1.map_zero
  have := der_value hD a (minpoly M a)
  rw [minpoly.aeval, h0] at this
  -- `a` is a simple root of its minimal polynomial
  exact (mul_eq_zero.1 this.symm).resolve_left (Separable.aeval_derivative_ne_zero ha (minpoly.aeval M a))

/-- `fld.layers.first-order.proof`. For a field `L` over a field `M`: (a) `a ↦ a + D(a) ε` is a
homomorphism of rings that fixes `M` exactly if `D` is a derivation over `M`; (b) derivations over
`M` vanish at elements that are separable over `M`. -/
theorem first_order (M : Type*) {L : Type*} [Field M] [Field L] [Algebra M L] :
    (∀ D : L → L, (∃ φ : L →+* DualNumber L, (∀ a, φ a = inl a + D a • DualNumber.eps) ∧
      ∀ m : M, φ (algebraMap M L m) = inl (algebraMap M L m)) ↔
        (IsLinearMap M D ∧ ∀ a b, D (a * b) = D a * b + a * D b)) ∧
    ∀ a : L, IsSeparable M a → ∀ D : L → L,
      (IsLinearMap M D ∧ ∀ a b, D (a * b) = D a * b + a * D b) → D a = 0 :=
  ⟨partA, fun _ ha _ hD => partB ha hD⟩

end Arche.Lessons.Next.N3Layers.FirstOrder
