import Arche.Lessons.Next.N9Corners.SharedA
import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Field.ULift

/-! # Sizes multiply

The numbers of elements of the members of a variety, and the fields with the inverse as an
operation. -/

namespace Arche.Lessons.Next.N9Corners.Sizes
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.UniversalAlgebra.Birkhoff SharedA
universe u
variable {σ : Signature.{u}}

/-- The numbers `n ≥ 1` such that `V` has a member with exactly `n` elements. -/
def sizes (V : Alg.{u,u} σ → Prop) : Set ℕ := {n | 1 ≤ n ∧ ∃ A, V A ∧ Nat.card A = n}

/-- Step 1, the product of the empty family. -/
lemma one_mem {V : Alg.{u,u} σ → Prop} (hV : IsVariety V) : 1 ∈ sizes V := by
  obtain ⟨E, hE⟩ := hV
  let A : PEmpty.{u+1} → Alg.{u,u} σ := fun i => i.elim
  refine ⟨le_rfl, prod A, (hE _).mpr fun p _ => holds_prod A fun i => i.elim, ?_⟩
  have : Unique (prod A) := inferInstanceAs (Unique (∀ i, A i))
  exact Nat.card_unique

lemma pair_mem {V : Alg.{u,u} σ → Prop} (hV : IsVariety V) {A B : Alg.{u,u} σ} (hA : V A)
    (hB : V B) : V (pair A B) := by
  obtain ⟨E, hE⟩ := hV
  exact (hE _).mpr fun p hp => holds_pair ((hE A).mp hA p hp) ((hE B).mp hB p hp)

/-- Step 1, the product of two members. -/
lemma mul_mem {V : Alg.{u,u} σ → Prop} (hV : IsVariety V) {m n : ℕ} (hm : m ∈ sizes V)
    (hn : n ∈ sizes V) : m * n ∈ sizes V := by
  obtain ⟨m1, A, hA, rfl⟩ := hm
  obtain ⟨n1, B, hB, rfl⟩ := hn
  exact ⟨Nat.mul_pos m1 n1, pair A B, pair_mem hV hA hB, Nat.card_prod A B⟩

/-- If `p = 0` in a finite field, every element other than `0` has the order `p` in the additive
group, and the number of elements is a power of `p`. -/
lemma power_of_zero {K : Type u} [Field K] [Finite K] {p : ℕ} (hp : p.Prime) (h : (p : K) = 0) :
    ∃ k, Nat.card K = p ^ k := by
  have := Fact.mk hp
  have : IsPGroup p (Multiplicative K) := fun x => ⟨1, by
    refine Multiplicative.toAdd.injective ?_
    rw [pow_one, toAdd_pow, toAdd_one, nsmul_eq_mul, h, zero_mul]⟩
  exact (IsPGroup.iff_card (G := Multiplicative K)).mp this

/-- Step 2. No field has six elements. -/
lemma no_six (K : Type u) [Field K] (h : Nat.card K = 6) : False := by
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  -- the sixfold of each element is `0`
  have six : (6 : ℕ) • (1 : K) = 0 := h ▸ card_nsmul_eq_zero' (x := (1 : K))
  have prod : ((2 : ℕ) : K) * ((3 : ℕ) : K) = 0 := by
    rw [← Nat.cast_mul, ← nsmul_one]; exact six
  rcases mul_eq_zero.mp prod with z | z
  · obtain ⟨k, hk⟩ := power_of_zero Nat.prime_two z
    have d : 3 ∣ 2 ^ k := by rw [← hk, h]; decide
    exact absurd (Nat.prime_three.dvd_of_dvd_pow d) (by decide)
  · obtain ⟨k, hk⟩ := power_of_zero Nat.prime_three z
    have d : 2 ∣ 3 ^ k := by rw [← hk, h]; decide
    exact absurd (Nat.prime_two.dvd_of_dvd_pow d) (by decide)

/-- The set that consists of `1` and of the numbers of elements of the finite fields. -/
def fieldSizes : Set ℕ := {n | n = 1 ∨ ∃ (K : Type u) (_ : Field K), Finite K ∧ Nat.card K = n}

lemma prime_field (p : ℕ) [Fact p.Prime] : p ∈ fieldSizes.{u} :=
  .inr ⟨ULift.{u} (ZMod p), inferInstance, inferInstance, by simp⟩

lemma six_not_mem : 6 ∉ fieldSizes.{u} := by
  rintro (h | ⟨K, _, _, h⟩)
  · omega
  · exact no_six K h

/-- Step 2. -/
lemma sizes_ne {V : Alg.{u,u} σ → Prop} (hV : IsVariety V) : sizes V ≠ fieldSizes.{u} := by
  intro e
  have := Fact.mk Nat.prime_two
  have := Fact.mk Nat.prime_three
  have h2 : 2 ∈ sizes V := e ▸ prime_field 2
  have h3 : 3 ∈ sizes V := e ▸ prime_field 3
  exact six_not_mem.{u} (e ▸ mul_mem hV h2 h3)

/-- `alg.corners.sizes.proof`. (a) The sizes of the members of a variety contain `1` and with `m`
and `n` also `mn`. (b) They are not `1` and the sizes of the finite fields. So, whatever operations
`o K` of a signature the fields are given, the algebras isomorphic to one of these or to an algebra
with one element are no variety. -/
theorem sizes_multiply (V : Alg.{u,u} σ → Prop) (hV : IsVariety V) :
    (1 ∈ sizes V ∧ ∀ m n, m ∈ sizes V → n ∈ sizes V → m * n ∈ sizes V) ∧
    sizes V ≠ {n | n = 1 ∨ ∃ (K : Type u) (_ : Field K), Finite K ∧ Nat.card K = n} ∧
    ∀ (τ : Signature.{u}) (o : ∀ (K : Type u) [Field K] (c : τ.Sym), (Fin (τ.places c) → K) → K),
      ¬ IsVariety fun A : Alg.{u,u} τ => (∃ (K : Type u) (_ : Field K), Isomorphic A ⟨K, o K⟩) ∨
        ∃ B : Alg.{u,u} τ, Nat.card B = 1 ∧ Isomorphic A B := by
  refine ⟨⟨one_mem hV, fun _ _ => mul_mem hV⟩, sizes_ne hV, fun τ o hW => sizes_ne hW ?_⟩
  ext n
  constructor
  · rintro ⟨n1, A, ⟨K, _, f, hf⟩ | ⟨B, hB, f, hf⟩, rfl⟩
    · have c : Nat.card A = Nat.card K := Nat.card_eq_of_bijective _ hf
      exact .inr ⟨K, inferInstance, Nat.finite_of_card_ne_zero (by omega), c.symm⟩
    · exact .inl ((Nat.card_eq_of_bijective _ hf).trans hB)
  · have self (A : Alg.{u,u} τ) : Isomorphic A A := ⟨⟨id, fun _ _ => rfl⟩, Function.bijective_id⟩
    rintro (rfl | ⟨K, _, _, rfl⟩)
    · let B : Alg.{u,u} τ := ⟨PUnit, fun _ _ => ⟨⟩⟩
      have hB : Nat.card B = 1 := Nat.card_unique (α := PUnit)
      exact ⟨le_rfl, B, .inr ⟨B, hB, self B⟩, hB⟩
    · exact ⟨Nat.card_pos, ⟨K, o K⟩, .inl ⟨K, inferInstance, self _⟩, rfl⟩

/-! ## Fields with the inverse as an operation -/

inductive FieldSym | add | neg | mul | zero | one | inv

def fieldSig : Signature.{0} :=
  ⟨FieldSym, fun | .add => 2 | .neg => 1 | .mul => 2 | .zero => 0 | .one => 0 | .inv => 1⟩

/-- A field as an algebra, with `0⁻¹ = 0`. -/
def fieldAlg (K : Type) [Field K] : Alg.{0,0} fieldSig where
  carrier := K
  op
  | .add, a => (a (0 : Fin 2) + a (1 : Fin 2) : K)
  | .neg, a => (-(a (0 : Fin 1)) : K)
  | .mul, a => (a (0 : Fin 2) * a (1 : Fin 2) : K)
  | .zero, _ => (0 : K)
  | .one, _ => (1 : K)
  | .inv, a => ((a (0 : Fin 1))⁻¹ : K)

def mulF (A : Alg.{0,0} fieldSig) (x y : A) : A := A.op .mul ![x, y]
def zeroF (A : Alg.{0,0} fieldSig) : A := A.op .zero Fin.elim0
def oneF (A : Alg.{0,0} fieldSig) : A := A.op .one Fin.elim0

/-- All identities of the fields hold in `A`. -/
def FieldIdentities (A : Alg.{0,0} fieldSig) : Prop :=
  ∀ t t' : Term fieldSig ℕ, (∀ (K : Type) [Field K], Holds (fieldAlg K) t t') → Holds A t t'

/-- The claim that is refuted. -/
def Claim : Prop := ∀ A : Alg.{0,0} fieldSig, (∃ x y : A, x ≠ y) → FieldIdentities A →
  ∃ (K : Type) (_ : Field K), A = fieldAlg K

/-- The term `x x⁻¹ x`. -/
def xxx : Term fieldSig ℕ :=
  .app .mul (![.app .mul ![.var 0, .app .inv ![.var 0]], .var 0] : Fin 2 → _)

instance fact2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
instance fact3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- `𝔽₂ × 𝔽₃`, with the inverse in each component. -/
def lamps : Alg.{0,0} fieldSig := pair (fieldAlg (ZMod 2)) (fieldAlg (ZMod 3))

/-- The axiom on inverses says: `x = 0`, or `x y = 1` for some `y`. -/
lemma zero_or_inverse {K : Type} [Field K] (x : K) : x = 0 ∨ ∃ y, x * y = 1 := by
  by_cases h : x = 0
  · exact .inl h
  · exact .inr ⟨x⁻¹, mul_inv_cancel₀ h⟩

/-- `alg.corners.false-more-names.witness`. All identities of the fields, among them
`x x⁻¹ x ≈ x`, hold in `𝔽₂ × 𝔽₃`, which has six elements and is no field, since
`(1,0)·(0,1) = (0,0)`. The last part: `(1,0)` is neither `0` nor has it an inverse. -/
theorem more_names :
    ¬ Claim ∧ FieldIdentities lamps ∧
    ((∀ (K : Type) [Field K], Holds (fieldAlg K) xxx (.var 0)) ∧ Holds lamps xxx (.var 0)) ∧
    Nat.card lamps = 6 ∧
    mulF lamps ((1 : ZMod 2), (0 : ZMod 3)) ((0 : ZMod 2), (1 : ZMod 3)) = zeroF lamps ∧
    (¬ ∃ (K : Type) (_ : Field K), lamps = fieldAlg K) ∧
    ((∀ (K : Type) [Field K] (x : fieldAlg K), x = zeroF _ ∨ ∃ y, mulF _ x y = oneF _) ∧
      ¬ (((1 : ZMod 2), (0 : ZMod 3)) = zeroF lamps ∨
        ∃ y, mulF lamps ((1 : ZMod 2), (0 : ZMod 3)) y = oneF lamps)) := by
  have ids : FieldIdentities lamps := fun t t' h => holds_pair (h _) (h _)
  have x3 (K : Type) [Field K] : Holds (fieldAlg K) xxx (.var 0) := fun a =>
    (show ∀ x : K, x * x⁻¹ * x = x from mul_inv_mul_cancel) (a 0)
  have zero : mulF lamps ((1 : ZMod 2), (0 : ZMod 3)) ((0 : ZMod 2), (1 : ZMod 3)) = zeroF lamps :=
    Prod.ext (mul_zero (1 : ZMod 2)) (zero_mul (1 : ZMod 3))
  have ne1 : ((1 : ZMod 2), (0 : ZMod 3)) ≠ zeroF lamps := fun h =>
    one_ne_zero (α := ZMod 2) (congrArg Prod.fst h)
  have ne2 : ((0 : ZMod 2), (1 : ZMod 3)) ≠ zeroF lamps := fun h =>
    one_ne_zero (α := ZMod 3) (congrArg Prod.snd h)
  -- a field has no zero divisors
  have no : ¬ ∃ (K : Type) (_ : Field K), lamps = fieldAlg K := by
    rintro ⟨K, _, e⟩
    have dom : ∀ x y : lamps, mulF lamps x y = zeroF lamps → x = zeroF lamps ∨ y = zeroF lamps := by
      rw [e]
      exact fun x y h => mul_eq_zero (M₀ := K).mp h
    exact (dom _ _ zero).elim ne1 ne2
  refine ⟨fun c => no (c lamps ⟨_, _, ne1⟩ ids), ids, ⟨x3, holds_pair (x3 _) (x3 _)⟩, ?_, zero, no,
    fun K _ x => ?_, ?_⟩
  · exact (Nat.card_prod (ZMod 2) (ZMod 3)).trans (by simp)
  · exact zero_or_inverse (K := K) x
  · rintro (h | ⟨y, h⟩)
    · exact ne1 h
    · exact zero_ne_one (α := ZMod 3) ((zero_mul (M₀ := ZMod 3) y.2).symm.trans (congrArg Prod.snd h))

end Arche.Lessons.Next.N9Corners.Sizes
