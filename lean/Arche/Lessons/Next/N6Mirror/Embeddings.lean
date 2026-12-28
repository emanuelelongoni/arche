import Arche.Lessons.Next.N6Mirror.FiniteOrders

/-!
Which maps of lower sets belong to surjective monotone maps, and which to maps that reflect the
order. `inv f` is the inverse image on lower sets, from `FiniteOrders.lean`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Mirror.Embeddings

open FiniteOrders

universe u v

/-! ### Step 1: the example -/

/-- The map with the values `1, 1, 3`. The points `1, 2, 3` are `0, 1, 2` in Lean. -/
def example113 : Fin 3 →o Fin 3 where
  toFun := ![0, 0, 2]
  monotone' := by decide

/-- Step 1. The sets of the first `0, 1, 2, 3` points go to those of the first `0, 2, 2, 3`. -/
theorem example_values :
    inv example113 (first 3 0) = first 3 0 ∧ inv example113 (first 3 1) = first 3 2 ∧
      inv example113 (first 3 2) = first 3 2 ∧ inv example113 (first 3 3) = first 3 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext i
    change ((example113 i : Fin 3) : ℕ) < _ ↔ (i : ℕ) < _
    revert i
    decide

variable {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]

/-- Step 2. `f` is surjective if and only if `f⁻¹` is injective on lower sets. -/
theorem surjective_iff (f : P →o Q) : Function.Surjective f ↔ Function.Injective (inv f) := by
  constructor
  · intro hf U V e
    -- `U = f(f⁻¹(U))` for every subset `U`
    have back (W : LowerSet Q) : (W : Set Q) = f '' (inv f W : Set P) := by
      ext q
      constructor
      · intro hq
        obtain ⟨p, rfl⟩ := hf q
        exact ⟨p, hq, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact hp
    exact SetLike.coe_injective (by rw [back U, back V, e])
  · intro hinj q
    by_contra hq
    have same : inv f (LowerSet.Iic q) = inv f (LowerSet.Iio q) := by
      ext p
      change f p ≤ q ↔ f p < q
      exact ⟨fun h => lt_of_le_of_ne h fun e => hq ⟨p, e⟩, le_of_lt⟩
    have : q ∈ LowerSet.Iio q := hinj same ▸ LowerSet.mem_Iic_iff.2 le_rfl
    exact lt_irrefl q (LowerSet.mem_Iio_iff.1 this)

/-- The set of all elements of `Q` below some `f(e)` with `e ∈ E`. -/
def below (f : P →o Q) (E : LowerSet P) : LowerSet Q where
  carrier := {r | ∃ e ∈ E, r ≤ f e}
  lower' := by
    rintro a b hba ⟨e, he, hae⟩
    exact ⟨e, he, hba.trans hae⟩

/-- Step 3. `f⁻¹` is surjective if and only if `f` reflects the order. -/
theorem inv_surjective_iff (f : P →o Q) :
    Function.Surjective (inv f) ↔ ∀ p q, f p ≤ f q → p ≤ q := by
  constructor
  · intro hs p q hpq
    obtain ⟨U, hU⟩ := hs (LowerSet.Iic q)
    have hq : f q ∈ U := by
      rw [← mem_inv, hU]
      exact LowerSet.mem_Iic_iff.2 le_rfl
    have hp : p ∈ inv f U := U.lower hpq hq
    rw [hU] at hp
    exact LowerSet.mem_Iic_iff.1 hp
  · intro hf E
    refine ⟨below f E, ?_⟩
    ext p
    constructor
    · rintro ⟨e, he, hpe⟩
      exact E.lower (hf p e hpe) he
    · exact fun hp => ⟨p, hp, le_rfl⟩

/-! ### Step 4: injective is not enough -/

/-- Two points `a` and `b`. -/
inductive Two : Type
  | a
  | b
  deriving DecidableEq, Fintype

/-- The two points are not comparable. -/
instance : PartialOrder Two where
  le x y := x = y
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

/-- The map `a ↦ 1`, `b ↦ 2` into the row of two points. -/
def twoMap : Two →o Fin 2 where
  toFun
    | .a => 0
    | .b => 1
  monotone' := by
    rintro x _ rfl
    exact le_rfl

/-- The set `{b}`. -/
def onlyB : LowerSet Two where
  carrier := {.b}
  lower' := by
    rintro _ x rfl hx
    exact hx

theorem twoMap_injective : Function.Injective twoMap := by
  intro x y h
  cases x <;> cases y <;> first | rfl | exact absurd h (by decide)

/-- Step 4: `f(a) ≤ f(b)` and not `a ≤ b`, so step 3 applies. -/
theorem twoMap_not_surjective : ¬ Function.Surjective (inv twoMap) := fun hs => by
  have : Two.a ≤ Two.b := (inv_surjective_iff twoMap).1 hs .a .b (by decide)
  have : Two.a = Two.b := this
  cases this

/-- The set `{b}` is not reached: with `2` a lower set contains `1`. -/
theorem onlyB_not_reached (U : LowerSet (Fin 2)) : inv twoMap U ≠ onlyB := by
  intro h
  have hb : Two.b ∈ inv twoMap U := h ▸ (rfl : Two.b = Two.b)
  have ha : Two.a ∈ inv twoMap U := U.lower (show (0 : Fin 2) ≤ 1 by decide) hb
  rw [h] at ha
  have : Two.a = Two.b := ha
  cases this

/-- `x.cat.mirror.embeddings.solution`. (a) The example; every lower set of the row of three points
is one of the four. (b) `f` is surjective iff `f⁻¹` is injective. (c) `f⁻¹` is surjective iff `f`
reflects the order. (d) An injective `f` between finite orders whose `f⁻¹` misses `{b}`. -/
theorem embeddings :
    ((∀ U : LowerSet (Fin 3), ∃ j, U = first 3 j) ∧
      inv example113 (first 3 0) = first 3 0 ∧ inv example113 (first 3 1) = first 3 2 ∧
      inv example113 (first 3 2) = first 3 2 ∧ inv example113 (first 3 3) = first 3 3) ∧
    (∀ (P : Type u) (Q : Type v) [PartialOrder P] [PartialOrder Q] (f : P →o Q),
      (Function.Surjective f ↔ Function.Injective (inv f)) ∧
      (Function.Surjective (inv f) ↔ ∀ p q, f p ≤ f q → p ≤ q)) ∧
    (Function.Injective twoMap ∧ ¬ Function.Surjective (inv twoMap) ∧
      ∀ U, inv twoMap U ≠ onlyB) :=
  ⟨⟨fun U => (first_surjective 3 U).imp fun _ h => h.symm, example_values⟩,
    fun _ _ _ _ f => ⟨surjective_iff f, inv_surjective_iff f⟩,
    twoMap_injective, twoMap_not_surjective, onlyB_not_reached⟩

end Arche.Lessons.Next.N6Mirror.Embeddings
