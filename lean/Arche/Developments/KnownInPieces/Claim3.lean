import Mathlib.Basic.Finite.Sum
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

namespace Arche.Developments.KnownInPieces.Claim3

/-!
Certificate for the claim `m3` of `dev.set.maps.by-parts.known-in-pieces`: the three ways of cutting
a map, and the three laws of powers. The disjoint union of `A` and `B` is `A ⊕ B`, with the maps
`Sum.inl` and `Sum.inr` into it, and `Nat.card` is the number of elements of a finite set.
-/

open Function

universe u v w t

/-- A map on `A ⊔ B`, sent to its restrictions to the two pieces. -/
def restrict (A : Type u) (B : Type v) (C : Type w) (h : A ⊕ B → C) : (A → C) × (B → C) :=
  (h ∘ Sum.inl, h ∘ Sum.inr)

/-- A map to `C × D`, sent to its composites with the two projections. -/
def project (A : Type u) (C : Type w) (D : Type t) (h : A → C × D) : (A → C) × (A → D) :=
  (Prod.fst ∘ h, Prod.snd ∘ h)

/-- A map of two variables, sent to the map whose values are maps. -/
def rows (A : Type u) (B : Type v) (C : Type w) (f : A × B → C) : A → B → C :=
  fun a b => f (a, b)

theorem restrict_bijective (A : Type u) (B : Type v) (C : Type w) :
    Bijective (restrict A B C) := by
  refine ⟨fun h k e => funext ?_, fun p => ⟨Sum.elim p.1 p.2, rfl⟩⟩
  rintro (a | b)
  · exact congrFun (congrArg Prod.fst e) a
  · exact congrFun (congrArg Prod.snd e) b

theorem project_bijective (A : Type u) (C : Type w) (D : Type t) :
    Bijective (project A C D) :=
  ⟨fun _ _ e => funext fun a => Prod.ext (congrFun (congrArg Prod.fst e) a)
    (congrFun (congrArg Prod.snd e) a), fun p => ⟨fun a => (p.1 a, p.2 a), rfl⟩⟩

theorem rows_bijective (A : Type u) (B : Type v) (C : Type w) : Bijective (rows A B C) :=
  ⟨fun _ _ e => funext fun p => congrFun (congrFun e p.1) p.2, fun g => ⟨fun p => g p.1 p.2, rfl⟩⟩

/-- There are `c ^ b` maps from a set with `b` elements to a set with `c` elements. -/
theorem count (B : Type v) (C : Type w) [Finite B] : Nat.card (B → C) = Nat.card C ^ Nat.card B :=
  Nat.card_fun

/-- In every universe there is a set with `n` elements. -/
theorem card (n : ℕ) : Nat.card (ULift.{u} (Fin n)) = n := by simp

/-- The claim `m3`. -/
theorem certificate :
    -- the three bijections, for sets of any size
    (∀ (A : Type u) (B : Type v) (C : Type w),
      Bijective fun h : A ⊕ B → C => ((h ∘ Sum.inl, h ∘ Sum.inr) : (A → C) × (B → C))) ∧
    (∀ (A : Type u) (C : Type w) (D : Type t),
      Bijective fun h : A → C × D => ((Prod.fst ∘ h, Prod.snd ∘ h) : (A → C) × (A → D))) ∧
    (∀ (A : Type u) (B : Type v) (C : Type w),
      Bijective fun (f : A × B → C) (a : A) (b : B) => f (a, b)) ∧
    -- the number of maps between finite sets
    (∀ (B : Type v) (C : Type w), Finite B → Finite C →
      Finite (B → C) ∧ Nat.card (B → C) = Nat.card C ^ Nat.card B) ∧
    -- both sides of the three bijections, counted
    (∀ (A : Type u) (B : Type v) (C : Type w) (D : Type t),
      Finite A → Finite B → Finite C → Finite D → ∀ a b c d : ℕ,
      Nat.card A = a → Nat.card B = b → Nat.card C = c → Nat.card D = d →
      (Nat.card (A ⊕ B → C) = c ^ (a + b) ∧ Nat.card ((A → C) × (B → C)) = c ^ a * c ^ b) ∧
      (Nat.card (A → C × D) = (c * d) ^ a ∧ Nat.card ((A → C) × (A → D)) = c ^ a * d ^ a) ∧
      (Nat.card (A × B → C) = c ^ (a * b) ∧ Nat.card (A → B → C) = (c ^ b) ^ a)) ∧
    -- and so the three laws, for all natural numbers
    ∀ a b c d : ℕ,
      c ^ (a + b) = c ^ a * c ^ b ∧ (c * d) ^ a = c ^ a * d ^ a ∧ c ^ (a * b) = (c ^ b) ^ a := by
  have counts : ∀ (A : Type u) (B : Type v) (C : Type w) (D : Type t),
      Finite A → Finite B → Finite C → Finite D → ∀ a b c d : ℕ,
      Nat.card A = a → Nat.card B = b → Nat.card C = c → Nat.card D = d →
      (Nat.card (A ⊕ B → C) = c ^ (a + b) ∧ Nat.card ((A → C) × (B → C)) = c ^ a * c ^ b) ∧
      (Nat.card (A → C × D) = (c * d) ^ a ∧ Nat.card ((A → C) × (A → D)) = c ^ a * d ^ a) ∧
      (Nat.card (A × B → C) = c ^ (a * b) ∧ Nat.card (A → B → C) = (c ^ b) ^ a) := by
    rintro A B C D _ _ _ _ _ _ _ _ rfl rfl rfl rfl
    simp only [count, Nat.card_prod, Nat.card_sum, and_self]
  refine ⟨restrict_bijective, project_bijective, rows_bijective,
    fun B C _ _ => ⟨inferInstance, count B C⟩, counts, fun a b c d => ?_⟩
  -- take sets with `a`, `b`, `c` and `d` elements; a bijection has equally many on both sides
  obtain ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩, h3, h3'⟩ := counts (ULift (Fin a)) (ULift (Fin b))
    (ULift (Fin c)) (ULift (Fin d)) inferInstance inferInstance inferInstance inferInstance
    a b c d (card a) (card b) (card c) (card d)
  exact ⟨h1.symm.trans ((Nat.card_eq_of_bijective _ (restrict_bijective _ _ _)).trans h1'),
    h2.symm.trans ((Nat.card_eq_of_bijective _ (project_bijective _ _ _)).trans h2'),
    h3.symm.trans ((Nat.card_eq_of_bijective _ (rows_bijective _ _ _)).trans h3')⟩

end Arche.Developments.KnownInPieces.Claim3
