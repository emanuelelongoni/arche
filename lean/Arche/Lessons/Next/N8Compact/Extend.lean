import Arche.Lessons.Next.N8Compact.Signs
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Order.Prod.Lex.Basic

namespace Arche.Lessons.Next.N8Compact.Extend

open Signs

/-- The set of the triples of integers. -/
@[ext] structure Triples where
  i : ℤ
  j : ℤ
  k : ℤ
deriving DecidableEq

namespace Triples

instance : Mul Triples := ⟨fun p q => ⟨p.i + q.i, p.j + q.j, p.k + q.k + p.i * q.j⟩⟩
instance : One Triples := ⟨⟨0, 0, 0⟩⟩
instance : Inv Triples := ⟨fun p => ⟨-p.i, -p.j, -p.k + p.i * p.j⟩⟩

theorem mul_def (p q : Triples) : p * q = ⟨p.i + q.i, p.j + q.j, p.k + q.k + p.i * q.j⟩ := rfl
theorem one_def : (1 : Triples) = ⟨0, 0, 0⟩ := rfl
theorem inv_def (p : Triples) : p⁻¹ = ⟨-p.i, -p.j, -p.k + p.i * p.j⟩ := rfl

/-- Step 1, both ways to set the brackets. -/
theorem triple (p q r : Triples) :
    p * q * r = ⟨p.i + q.i + r.i, p.j + q.j + r.j,
      p.k + q.k + r.k + p.i * q.j + p.i * r.j + q.i * r.j⟩ ∧
    p * (q * r) = ⟨p.i + q.i + r.i, p.j + q.j + r.j,
      p.k + q.k + r.k + p.i * q.j + p.i * r.j + q.i * r.j⟩ := by
  simp only [mul_def, Triples.mk.injEq]
  refine ⟨⟨trivial, trivial, ?_⟩, ?_, ?_, ?_⟩ <;> ring

/-- Step 1: this is a group. -/
instance : Group Triples :=
  Group.ofLeftAxioms (fun p q r => (triple p q r).1.trans (triple p q r).2.symm)
    (fun p => by simp [one_def, mul_def])
    (fun p => by
      rw [inv_def, mul_def, one_def, Triples.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> ring)

def x : Triples := ⟨1, 0, 0⟩
def y : Triples := ⟨0, 1, 0⟩
def z : Triples := ⟨0, 0, 1⟩

theorem x_mul_z_inv : x * z⁻¹ = ⟨1, 0, -1⟩ := by decide
theorem y_mul_x : y * x = ⟨1, 1, 0⟩ := by decide
theorem x_mul_z_inv_mul_y : x * z⁻¹ * y = ⟨1, 1, 0⟩ := by decide

/-- Step 2: `y x y⁻¹ = x z⁻¹`. -/
theorem conj_x : y * x * y⁻¹ = x * z⁻¹ :=
  mul_inv_eq_of_eq_mul (y_mul_x.trans x_mul_z_inv_mul_y.symm)

end Triples

open Triples

/-- Step 1: the order by the first entry in which two triples differ. -/
theorem order_all : ∃ _ : LinearOrder Triples,
    (∀ p q : Triples, p < q ↔ p.i < q.i ∨ p.i = q.i ∧ (p.j < q.j ∨ p.j = q.j ∧ p.k < q.k)) ∧
    Compatible Triples := by
  let f : Triples → ℤ ×ₗ ℤ ×ₗ ℤ := fun p => toLex (p.i, toLex (p.j, p.k))
  have inj : Function.Injective f := fun p q h => by
    have h1 := toLex.injective h
    have h2 := toLex.injective (congrArg Prod.snd h1)
    exact Triples.ext (congrArg Prod.fst h1) (congrArg Prod.fst h2) (congrArg Prod.snd h2)
  let lo : LinearOrder Triples := LinearOrder.lift' f inj
  have lt (p q : Triples) :
      p < q ↔ p.i < q.i ∨ p.i = q.i ∧ (p.j < q.j ∨ p.j = q.j ∧ p.k < q.k) := by
    change f p < f q ↔ _
    rw [Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex]
  refine ⟨lo, lt, fun g p q h => ?_⟩
  rw [lt] at h
  rw [lt, lt]
  change (g.i + p.i < g.i + q.i ∨ g.i + p.i = g.i + q.i ∧ (g.j + p.j < g.j + q.j ∨
      g.j + p.j = g.j + q.j ∧ g.k + p.k + g.i * p.j < g.k + q.k + g.i * q.j)) ∧
    (p.i + g.i < q.i + g.i ∨ p.i + g.i = q.i + g.i ∧ (p.j + g.j < q.j + g.j ∨
      p.j + g.j = q.j + g.j ∧ p.k + g.k + p.i * g.j < q.k + g.k + q.i * g.j))
  rcases h with h | ⟨hi, h | ⟨hj, h⟩⟩
  · exact ⟨.inl (by omega), .inl (by omega)⟩
  · exact ⟨.inr ⟨by omega, .inl (by omega)⟩, .inr ⟨by omega, .inl (by omega)⟩⟩
  · exact ⟨.inr ⟨by omega, .inr ⟨by omega, by rw [hj]; omega⟩⟩,
      .inr ⟨by omega, .inr ⟨by omega, by rw [hi]; omega⟩⟩⟩

/-- Step 2: the subgroup of the triples `(i, 0, k)`. -/
def H : Subgroup Triples where
  carrier := {p | p.j = 0}
  one_mem' := rfl
  mul_mem' {p q} hp hq := by
    change p.j + q.j = 0
    rw [show p.j = 0 from hp, show q.j = 0 from hq, add_zero]
  inv_mem' {p} hp := by
    change -p.j = 0
    rw [show p.j = 0 from hp, neg_zero]

theorem mul_H (p q : H) : (p * q).1 = ⟨p.1.i + q.1.i, 0, p.1.k + q.1.k⟩ := by
  have hp : p.1.j = 0 := p.2
  have hq : q.1.j = 0 := q.2
  change p.1 * q.1 = _
  rw [mul_def, hp, hq, mul_zero, add_zero, add_zero]

/-- Step 2: the order of `H` by the last entry, and if it is the same, by the first one. -/
theorem order_part : ∃ _ : LinearOrder H,
    (∀ p q : H, p < q ↔ p.1.k < q.1.k ∨ p.1.k = q.1.k ∧ p.1.i < q.1.i) ∧ Compatible H := by
  let f : H → ℤ ×ₗ ℤ := fun p => toLex (p.1.k, p.1.i)
  have inj : Function.Injective f := fun p q h => by
    have h1 := toLex.injective h
    exact Subtype.ext (Triples.ext (congrArg Prod.snd h1)
      ((show p.1.j = 0 from p.2).trans (show q.1.j = 0 from q.2).symm) (congrArg Prod.fst h1))
  let lo : LinearOrder H := LinearOrder.lift' f inj
  have lt (p q : H) : p < q ↔ p.1.k < q.1.k ∨ p.1.k = q.1.k ∧ p.1.i < q.1.i :=
    Prod.Lex.toLex_lt_toLex
  refine ⟨lo, lt, fun g p q h => ?_⟩
  rw [lt] at h
  rw [lt, lt, mul_H, mul_H, mul_H, mul_H]
  dsimp only
  omega

def xH : H := ⟨x, rfl⟩
def zH : H := ⟨z, rfl⟩

/-- logic.compact.false-extend.witness. The group of triples has an order compatible with
multiplication on both sides, the subgroup `H` of the triples `(i, 0, k)` has one too, and no such
order on the group induces this order on `H`. -/
theorem false_extend :
    (∀ p q : Triples, p * q = ⟨p.i + q.i, p.j + q.j, p.k + q.k + p.i * q.j⟩) ∧
    (∃ _ : LinearOrder Triples,
      (∀ p q : Triples,
        p < q ↔ p.i < q.i ∨ p.i = q.i ∧ (p.j < q.j ∨ p.j = q.j ∧ p.k < q.k)) ∧
      Compatible Triples) ∧
    (∀ p : Triples, p ∈ H ↔ p.j = 0) ∧ y * x * y⁻¹ = x * z⁻¹ ∧
    ∃ loH : LinearOrder H,
      (∀ p q : H, p < q ↔ p.1.k < q.1.k ∨ p.1.k = q.1.k ∧ p.1.i < q.1.i) ∧ Compatible H ∧
      1 < xH ∧ xH * zH⁻¹ < 1 ∧
      ¬ ∃ lo : LinearOrder Triples, Compatible Triples ∧
        ∀ p q : H, loH.lt p q ↔ lo.lt p.1 q.1 := by
  refine ⟨mul_def, order_all, fun _ => Iff.rfl, conj_x, ?_⟩
  obtain ⟨loH, lt, hH⟩ := order_part
  have h1 : 1 < xH := (lt _ _).mpr (.inr ⟨rfl, Int.one_pos⟩)
  have h2 : xH * zH⁻¹ < 1 := by
    refine (lt _ _).mpr (.inl ?_)
    change (x * z⁻¹).k < 0
    rw [x_mul_z_inv]
    decide
  refine ⟨loH, lt, hH, h1, h2, ?_⟩
  rintro ⟨lo, hG, ext⟩
  have big : (1 : Triples) < x := (ext _ _).mp h1
  have small : x * z⁻¹ < 1 := (ext _ _).mp h2
  have : 1 < y * x * y⁻¹ := by
    have := (hG y⁻¹ _ _ (hG y _ _ big).1).2
    rwa [mul_one, mul_inv_cancel] at this
  rw [conj_x] at this
  exact lt_irrefl _ (this.trans small)

end Arche.Lessons.Next.N8Compact.Extend
