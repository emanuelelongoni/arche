import Arche.Lessons.First.W1Types.SetsNotUnivalent
import Mathlib.CategoryTheory.Groupoid
import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Set.Card

set_option autoImplicit false

/-!
Certificate for the claim `m4` of `dev.logic.objects.univalence.strokes-and-digits`, stated in the
section "What kind of sentence is this?". The reading by sets is that of
`logic.typed.false-sets-univalent`: a type is a set `A` of `ZFSet`, and `eqU W A B` is the set for the
equation `A = B`.
-/

namespace Arche.Developments.StrokesAndDigits.Claim4
open Arche.Lessons.First.W1Types CategoryTheory
open Arche.Lessons.TypesAndTruth.SetModel (Closed)
open SetsNotUnivalent (Elts eqU eqvU)
open Univalence (IsEqv)

universe u v

/-! ### Sets -/

/-- A type with exactly two elements has two different bijections to itself. -/
theorem two_ways {A : Type u} {a b : A} (hab : a ≠ b) : ∃ s t : A ≃ A, s ≠ t := by
  classical
  exact ⟨Equiv.refl A, Equiv.swap a b, fun h => hab (by
    have := congrArg (fun e : A ≃ A => e a) h
    simpa using this)⟩

/-- So a type with at most one element cannot reach them all. -/
theorem not_all {E : Type v} [Subsingleton E] {A : Type u} {a b : A} (hab : a ≠ b)
    (F : E → (A ≃ A)) : ¬ Function.Surjective F := by
  intro hF
  obtain ⟨s, t, ne⟩ := two_ways hab
  obtain ⟨p, rfl⟩ := hF s
  obtain ⟨q, rfl⟩ := hF t
  exact ne (congrArg F (Subsingleton.elim p q))

/-! ### The small world -/

/-- The things of the small world: the sets of natural numbers -/
def World : Type := Set ℕ

/-- The arrows from `X` to `Y` are the bijections from `X` to `Y`, and `p ≫ q` is first `p`, then
`q`. -/
instance : Groupoid World where
  Hom X Y := (show Set ℕ from X) ≃ (show Set ℕ from Y)
  id _ := Equiv.refl _
  comp p q := p.trans q
  inv p := p.symm
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  inv_comp p := Equiv.symm_trans_self p
  comp_inv p := Equiv.self_trans_symm p

/-- A set of natural numbers as a thing of the small world -/
abbrev thing (X : Set ℕ) : World := X

/-- If there is an arrow from a finite set `X` to `Y`, there are as many as there are ways to arrange
the elements of `X`. -/
theorem card_arrows (X Y : Set ℕ) (q : X ≃ Y) (hX : X.Finite) :
    Nat.card (thing X ⟶ thing Y) = X.ncard.factorial := by
  classical
  have := hX.fintype
  have := Fintype.ofEquiv X q
  change Nat.card (X ≃ Y) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_equiv q, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq]

/-- Between sets with different numbers of elements there is no arrow. -/
theorem no_arrow (X Y : Set ℕ) (h : X.ncard ≠ Y.ncard) : IsEmpty (thing X ⟶ thing Y) :=
  ⟨fun q => h (Nat.card_congr (show X ≃ Y from q))⟩

/-- Finite sets with the same number of elements are in bijection. -/
theorem exists_arrow (X Y : Set ℕ) (hX : X.Finite) (hY : Y.Finite) (h : X.ncard = Y.ncard) :
    Nonempty (X ≃ Y) := by
  have := hX.fintype
  have := hY.fintype
  exact ⟨Fintype.equivOfCardEq (by
    rwa [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card])⟩

/-- The claim `m4`. -/
theorem certificate :
    -- the reading by sets
    (∀ W : ZFSet.{v},
      -- `A = B` has exactly one element if `A` and `B` are the same, and otherwise none
      (∀ A B : ZFSet.{v}, (A = B → ∃! p, p ∈ eqU W A B) ∧ (A ≠ B → ∀ p, p ∉ eqU W A B)) ∧
      -- if `A` has exactly two elements, it has exactly two bijections to itself, and no function
      -- from `A = A` to the bijections reaches them all
      (∀ A a b : ZFSet.{v}, a ≠ b → (∀ z, z ∈ A ↔ z = a ∨ z = b) →
        Nat.card (Elts A ≃ Elts A) = 2 ∧
        ∀ F : Elts (eqU W A A) → (Elts A ≃ Elts A), ¬ Function.Surjective F) ∧
      -- if `W` is closed under the ways of forming types, it contains a set with exactly two elements,
      -- and it is not univalent, whatever functions from `A = B` to `A ≃ B` are given
      (Closed W → (∃ A ∈ W, ∃ a b, a ≠ b ∧ ∀ z, z ∈ A ↔ z = a ∨ z = b) ∧
        ∀ eqv : ∀ A B : Elts W, Elts (eqU W A.1 B.1) → Elts (eqvU W A.1 B.1),
          ¬ ∀ A B, IsEqv (eqv A B))) ∧
    -- `{0}` and `{1}` are in bijection and different
    (Nonempty (({0} : Set ℕ) ≃ ({1} : Set ℕ)) ∧ ({0} : Set ℕ) ≠ {1}) ∧
    -- the small world: the arrows are exactly the bijections
    ((∀ X Y : Set ℕ, (thing X ⟶ thing Y) = (X ≃ Y)) ∧
      ∀ X Y : Set ℕ, ∀ s : X → Y, Function.Bijective s ↔ ∃! q : X ≃ Y, ⇑q = s) ∧
    -- `{0} = {1}` in one way, `{0, 1} = {0, 1}` in two, and `{0} = {0, 1}` in none
    (Nat.card (thing {0} ⟶ thing {1}) = 1 ∧ Nat.card (thing {0, 1} ⟶ thing {0, 1}) = 2 ∧
      IsEmpty (thing {0} ⟶ thing {0, 1})) ∧
    -- this world is univalent for the rule J of `logic.typed.univalence`, and the function of the
    -- equivalence that belongs to a bijection is this bijection
    (Univalence.SmallSets.reading.Univalent ∧
      ∀ (X Y : Set ℕ) (q : X ≃ Y),
        (Univalence.SmallSets.reading.eqv (A := X) (B := Y) q).f = q) ∧
    -- there are more maps from `ℕ` to `ℕ` than numbers, and no thing for the type of these maps
    ((¬ ∃ F : ℕ → ℕ → ℕ, Function.Surjective F) ∧ ∀ X : Set ℕ, ¬ Nonempty (X ≃ (ℕ → ℕ))) := by
  have h01 : ({0, 1} : Set ℕ).ncard = 2 := Set.ncard_pair (by decide)
  have e01 : Nonempty (({0} : Set ℕ) ≃ ({1} : Set ℕ)) :=
    exists_arrow _ _ (Set.finite_singleton _) (Set.finite_singleton _) (by simp)
  refine ⟨fun W => ⟨fun A B => ⟨?_, ?_⟩, ?_, fun hW => ?_⟩, ⟨e01, ?_⟩,
    ⟨fun _ _ => rfl, fun X Y s => ⟨fun hs => ?_, ?_⟩⟩, ⟨?_, ?_, ?_⟩,
    ⟨Univalence.SmallSets.univalent, fun X Y q => ?_⟩, ?_, SetsNotUnivalent.too_small⟩
  · rintro rfl
    exact ⟨∅, (SetsNotUnivalent.mem_eqU W A).2 rfl, fun p => (SetsNotUnivalent.mem_eqU W A).1⟩
  · exact fun ne p hp => ne ((SetsNotUnivalent.mem_eqU' W A B).1 hp).1
  · intro A a b hab hA
    let a' : Elts A := ⟨a, (hA a).2 (.inl rfl)⟩
    let b' : Elts A := ⟨b, (hA b).2 (.inr rfl)⟩
    have ne : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
    refine ⟨?_, fun F => ?_⟩
    · classical
      have e : Bool ≃ Elts A := Equiv.ofBijective (fun x => cond x a' b') ⟨fun x y h => by
        cases x <;> cases y <;> simp_all [eq_comm], fun z => by
          rcases (hA z.1).1 z.2 with h | h
          · exact ⟨true, Subtype.ext h.symm⟩
          · exact ⟨false, Subtype.ext h.symm⟩⟩
      rw [Nat.card_congr (Equiv.equivCongr e.symm e.symm), Nat.card_eq_fintype_card,
        Fintype.card_equiv (Equiv.refl _), Fintype.card_bool]
      rfl
    · have : Subsingleton (Elts (eqU W A A)) := ⟨fun p q => Subtype.ext
        (((SetsNotUnivalent.mem_eqU W A).1 p.2).trans ((SetsNotUnivalent.mem_eqU W A).1 q.2).symm)⟩
      exact not_all ne F
  · have h := SetsNotUnivalent.setsNotUnivalent.{v}.2.1 W hW
    exact ⟨⟨_, h.2.1, _, _, h.2.2.2.1, h.2.2.1⟩, h.1⟩
  · intro h
    exact absurd (Set.singleton_injective h) (by decide)
  · exact ⟨Equiv.ofBijective s hs, rfl, fun q hq => Equiv.ext (congrFun hq)⟩
  · rintro ⟨q, rfl, _⟩
    exact q.bijective
  · obtain ⟨q⟩ := e01
    rw [card_arrows _ _ q (Set.finite_singleton _), Set.ncard_singleton]; rfl
  · rw [card_arrows _ _ (Equiv.refl _) (Set.toFinite _), h01]; rfl
  · exact no_arrow _ _ (by rw [h01, Set.ncard_singleton]; decide)
  · exact (Univalence.SmallSets.reading.eqv_f (A := X) (B := Y) q).trans
      (Univalence.SmallSets.tr_eq q)
  · rintro ⟨F, hF⟩
    obtain ⟨n, hn⟩ := hF fun k => F k k + 1
    have := congrFun hn n
    omega

end Arche.Developments.StrokesAndDigits.Claim4
