import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.OneEqualsTwo.Claim1

/-!
Certificate for the claim `m1` of `dev.alg.laws.rank.one-equals-two`, "The opening".

`Multiplicative (ZMod n)` is the group `ℤ/n`, written as a group in which one multiplies.
-/

universe u v

/-- The group `G` is free on the elements `i x`: these can be sent to any elements of any group, and
this always determines exactly one homomorphism. -/
def FreeOn {X : Type v} {G : Type u} [Group G] (i : X → G) : Prop :=
  ∀ (H : Type u) [Group H] (a : X → H), ∃! f : G →* H, ∀ x, f (i x) = a x

/-- The homomorphisms from a free group are given by the values of the generators. -/
theorem homs_bijective {X : Type v} {G : Type u} [Group G] {i : X → G} (hi : FreeOn i)
    (H : Type u) [Group H] : Function.Bijective fun (f : G →* H) (x : X) => f (i x) := by
  refine ⟨fun f g h => (hi H fun x => g (i x)).unique (fun x => congrFun h x) fun _ => rfl,
    fun a => ?_⟩
  obtain ⟨f, hf, -⟩ := hi H a
  exact ⟨f, funext hf⟩

/-- A group that is free on `n` elements has `c ^ n` homomorphisms to a group with `c` elements. -/
theorem card_homs {n : ℕ} {G : Type u} [Group G] {i : Fin n → G} (hi : FreeOn i)
    (H : Type u) [Group H] : Nat.card (G →* H) = Nat.card H ^ n := by
  rw [Nat.card_congr (Equiv.ofBijective _ (homs_bijective hi H)), Nat.card_fun, Nat.card_fin]

/-- The group of the words in the letters `X` is free on the letters. -/
theorem freeOn_words (X : Type u) : FreeOn (FreeGroup.of : X → FreeGroup X) := by
  intro H _ a
  exact ⟨FreeGroup.lift a, fun x => FreeGroup.lift_apply_of, fun g hg =>
    FreeGroup.ext_hom _ _ fun x => (hg x).trans FreeGroup.lift_apply_of.symm⟩

/-- Isomorphic groups have equally many homomorphisms to a third group. -/
theorem card_homs_of_iso {G G' H : Type*} [Group G] [Group G'] [Group H] (e : G ≃* G') :
    Nat.card (G →* H) = Nat.card (G' →* H) :=
  Nat.card_congr ⟨fun f => f.comp e.symm.toMonoidHom, fun g => g.comp e.toMonoidHom,
    fun f => by ext; simp, fun g => by ext; simp⟩

/-- The claim `m1`. -/
theorem certificate :
    -- the groups of the words in two and in three letters are free on the letters
    (FreeOn (FreeGroup.of : Fin 2 → FreeGroup (Fin 2)) ∧
      FreeOn (FreeGroup.of : Fin 3 → FreeGroup (Fin 3))) ∧
    -- they have 4 and 8 homomorphisms to `ℤ/2`
    Nat.card (FreeGroup (Fin 2) →* Multiplicative (ZMod 2)) = 4 ∧
    Nat.card (FreeGroup (Fin 3) →* Multiplicative (ZMod 2)) = 8 ∧
    -- so they are not isomorphic
    IsEmpty (FreeGroup (Fin 2) ≃* FreeGroup (Fin 3)) ∧
    -- the same for any two groups `G` and `G'` that are free on two and on three elements
    ∀ (G G' : Type) [Group G] [Group G'] (i : Fin 2 → G) (i' : Fin 3 → G'),
      FreeOn i → FreeOn i' →
        Nat.card (G →* Multiplicative (ZMod 2)) = 4 ∧
        Nat.card (G' →* Multiplicative (ZMod 2)) = 8 ∧ IsEmpty (G ≃* G') := by
  have two : Nat.card (Multiplicative (ZMod 2)) = 2 := Nat.card_zmod 2
  have key : ∀ (G G' : Type) [Group G] [Group G'] (i : Fin 2 → G) (i' : Fin 3 → G'),
      FreeOn i → FreeOn i' →
        Nat.card (G →* Multiplicative (ZMod 2)) = 4 ∧
        Nat.card (G' →* Multiplicative (ZMod 2)) = 8 ∧ IsEmpty (G ≃* G') := by
    intro G G' _ _ i i' h h'
    have h4 := card_homs h (Multiplicative (ZMod 2))
    have h8 := card_homs h' (Multiplicative (ZMod 2))
    rw [two] at h4 h8
    refine ⟨h4, h8, ⟨fun e => ?_⟩⟩
    have := card_homs_of_iso (H := Multiplicative (ZMod 2)) e
    omega
  have f2 := freeOn_words (Fin 2)
  have f3 := freeOn_words (Fin 3)
  obtain ⟨h4, h8, ne⟩ := key _ _ _ _ f2 f3
  exact ⟨⟨f2, f3⟩, h4, h8, ne, key⟩

end Arche.Developments.OneEqualsTwo.Claim1
