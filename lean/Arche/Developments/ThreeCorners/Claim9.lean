import Arche.Developments.ThreeCorners.Claim2
import Arche.Lessons.First.W2Structures.Clock
import Arche.Lessons.First.W2Structures.Signatures
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Complement

set_option autoImplicit false

namespace Arche.Developments.ThreeCorners.Claim9
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.First.W2Structures.Products
open Arche.Lessons.First.W2Structures.IrreducibleGroups (abAlg)
open Arche.Lessons.First.W2Structures.Clock (abHom)
open Arche.Lessons.First.W2Structures.Signatures (setAlg)
universe u

/-!
Certificate for the claim `m9` of `dev.alg.structures.two-factors.three-corners`, the problems "Three
divisions of four" and "Without any keys". `abAlg V` is the group `V` of the pairs of remainders
modulo 2 with the keys `0`, change of sign and `+`. `setAlg A` is the set `A` as an algebra without
keys.
-/

/-- The pairs of remainders modulo 2. -/
abbrev V : Type := ZMod 2 × ZMod 2

/-- The three numbers `x`, `y` and `x + y` of a pair. -/
def number : Fin 3 → V →+ ZMod 2 :=
  ![AddMonoidHom.fst _ _, AddMonoidHom.snd _ _, AddMonoidHom.fst _ _ + AddMonoidHom.snd _ _]

/-- The three congruences. -/
def same (i : Fin 3) : Cong (abAlg V) := ker (abHom (number i))

theorem same_rel (i : Fin 3) (a b : V) : (same i).rel a b ↔ number i a = number i b := Iff.rfl

/-- Two of the three numbers can have any two values, and determine the pair. -/
theorem two_numbers (i j : Fin 3) (h : i ≠ j) (a c : V) :
    ∃! b : V, number i a = number i b ∧ number j b = number j c := by
  have key : ∀ a c : V, ∀ i j : Fin 3, i ≠ j →
      ∃ b : V, (number i a = number i b ∧ number j b = number j c) ∧
        ∀ b' : V, number i a = number i b' ∧ number j b' = number j c → b' = b := by decide
  exact key a c i j h

/-- The product of the three quotients has eight elements. -/
theorem card_product : Nat.card (prod fun i => (same i).quotient) = 8 := by
  have two (i : Fin 3) : Nat.card (same i).quotient = 2 := by
    have onto : ∀ i, ∀ r : ZMod 2, ∃ a, number i a = r := by decide
    have e : (same i).quotient ≃ ZMod 2 := by
      refine Equiv.ofBijective (Quotient.lift (number i) fun _ _ h => h) ⟨?_, fun r => ?_⟩
      · rintro ⟨a⟩ ⟨b⟩ h
        exact Quotient.sound h
      · obtain ⟨a, ha⟩ := onto i r
        exact ⟨Quotient.mk _ a, ha⟩
    rw [Nat.card_congr e, Nat.card_zmod]
  refine (Nat.card_pi (β := fun i : Fin 3 => (same i).quotient)).trans ?_
  simp [two]

/-- Two subgroups with three elements in a group with six are equal. -/
theorem three_in_six {G : Type u} [Group G] (hG : Nat.card G = 6) (N N' : Subgroup G)
    (hN : Nat.card N = 3) (hN' : Nat.card N' = 3) : N = N' := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  by_contra ne
  -- they share only the neutral element,
  have meet : Disjoint N N' := by
    have h : Nat.card (N ⊓ N' : Subgroup G) ∣ 3 := hN ▸ Subgroup.card_dvd_of_le inf_le_left
    rcases (Nat.dvd_prime Nat.prime_three).1 h with h | h
    · exact disjoint_iff.2 (Subgroup.card_eq_one.1 h)
    · have h1 : N ⊓ N' = N := Subgroup.eq_of_le_of_card_ge inf_le_left (by omega)
      have h2 : N ⊓ N' = N' := Subgroup.eq_of_le_of_card_ge inf_le_right (by omega)
      exact absurd (h1.symm.trans h2) ne
  -- and the products `n n'` are nine different elements, more than there are
  have := Nat.card_le_card_of_injective _ (Subgroup.mul_injective_of_disjoint meet)
  rw [Nat.card_prod, hN, hN', hG] at this
  omega

/-- The claim `m9`. -/
theorem certificate :
    -- "same `x`", "same `y`" and "same `x + y`" are congruences for addition
    (∃ θ : Fin 3 → Cong (abAlg V),
      ((∀ a b : V, (θ 0).rel a b ↔ a.1 = b.1) ∧ (∀ a b : V, (θ 1).rel a b ↔ a.2 = b.2) ∧
        ∀ a b : V, (θ 2).rel a b ↔ a.1 + a.2 = b.1 + b.2) ∧
      -- for any two of them every pair of classes meets in exactly one element
      (∀ i j, i ≠ j → ∀ (p : (θ i).quotient) (q : (θ j).quotient),
        ∃! a, (θ i).proj a = p ∧ (θ j).proj a = q) ∧
      -- the map to the product of the three quotients is injective and not onto: 4 elements, 8 places
      (∃ f : Hom (abAlg V) (prod fun i => (θ i).quotient), (∀ a i, f a i = (θ i).proj a) ∧
        Function.Injective f ∧ ¬ Function.Surjective f) ∧
      Nat.card V = 4 ∧ Nat.card (prod fun i => (θ i).quotient) = 8 ∧
      -- "the same `x` as `a`, the same `y` as `b`, the same sum as `c`"
      ∀ a b c : V, (∃ v : V, (θ 0).rel v a ∧ (θ 1).rel v b ∧ (θ 2).rel v c) ↔ c.1 + c.2 = a.1 + b.2) ∧
    -- an element with `x = r`, `y = s`, `x + y = t` exists iff `t = r + s`
    (∀ r s t : ZMod 2, (∃ v : V, v.1 = r ∧ v.2 = s ∧ v.1 + v.2 = t) ↔ t = r + s) ∧
    -- a group with six elements has no two different normal subgroups with three elements
    (∀ (G : Type u) [Group G], Nat.card G = 6 → ∀ N N' : Subgroup G, N.Normal → N'.Normal →
      Nat.card N = 3 → Nat.card N' = 3 → N = N') ∧
    -- on a set without keys every equivalence relation is a congruence
    (∀ (A : Type u) (r : Setoid A), ∃ α : Cong (setAlg A), ∀ a b : A, α.rel a b ↔ r a b) ∧
    -- a set with six elements can be arranged in `m` rows and `n` columns with one element in each
    -- place iff `m n = 6`
    ∀ A : Type u, Nat.card A = 6 → ∀ m n : ℕ,
      ((∃ α β : Cong (setAlg A), Nat.card α.quotient = m ∧ Nat.card β.quotient = n ∧
        ∀ (p : α.quotient) (q : β.quotient), ∃! a, α.proj a = p ∧ β.proj a = q) ↔ m * n = 6) ∧
      (m * n = 6 ↔ (m = 1 ∧ n = 6) ∨ (m = 2 ∧ n = 3) ∨ (m = 3 ∧ n = 2) ∨ (m = 6 ∧ n = 1)) := by
  have hV : Nat.card V = 4 := by rw [Nat.card_prod, Nat.card_zmod]
  refine ⟨⟨same, ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩, fun i j h => ?_,
    ⟨tuple fun i => (same i).proj, fun _ _ => rfl, fun a b h => ?_, fun h => ?_⟩, hV,
    card_product, ?_⟩, by decide, fun G _ hG N N' _ _ => three_in_six hG N N', fun A r => ?_,
    fun A hA m n => ⟨⟨?_, fun h => ?_⟩, ?_⟩⟩
  · exact (Claim2.places_iff _ _).1 ((classes_bijective _ _).2 (two_numbers i j h))
  · have h' := (tuple_eq_iff _ a b).1 h
    exact Prod.ext (((same 0).proj_eq a b).1 (h' 0)) (((same 1).proj_eq a b).1 (h' 1))
  · -- four elements cannot fill eight places
    have : Finite (abAlg V) := inferInstanceAs (Finite V)
    have k := Nat.card_le_card_of_surjective _ h
    rw [card_product, show Nat.card (abAlg V) = 4 from hV] at k
    omega
  · change ∀ a b c : V, (∃ v : V, v.1 = a.1 ∧ v.2 = b.2 ∧ v.1 + v.2 = c.1 + c.2) ↔ _
    decide
  · exact ⟨⟨r, r.iseqv, fun c => c.elim⟩, fun _ _ => Iff.rfl⟩
  · rintro ⟨α, β, rfl, rfl, h⟩
    rw [← Nat.card_prod, ← hA]
    exact (Nat.card_congr (Equiv.ofBijective _ ((Claim2.places_iff α β).2 h))).symm
  · -- number the elements by the places
    have : Finite A := Nat.finite_of_card_ne_zero (by omega)
    have e : A ≃ Fin m × Fin n :=
      (Finite.equivFinOfCardEq (hA.trans h.symm)).trans finProdFinEquiv.symm
    have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
    have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
    let f : Hom (setAlg A) (setAlg (Fin m)) := ⟨fun a => (e a).1, fun c => c.elim⟩
    let g : Hom (setAlg A) (setAlg (Fin n)) := ⟨fun a => (e a).2, fun c => c.elim⟩
    have count {k : ℕ} (l : Hom (setAlg A) (setAlg (Fin k))) (hl : Function.Surjective l) :
        Nat.card (ker l).quotient = k := by
      refine (Nat.card_congr (Equiv.ofBijective (Quotient.lift l fun _ _ h => h)
        ⟨?_, fun b => ?_⟩)).trans (Nat.card_fin k)
      · rintro ⟨a⟩ ⟨b⟩ h
        exact Quotient.sound h
      · obtain ⟨a, rfl⟩ := hl b
        exact ⟨Quotient.mk _ a, rfl⟩
    refine ⟨ker f, ker g, count f fun i => ⟨e.symm (i, ⟨0, hn⟩), ?_⟩,
      count g fun j => ⟨e.symm (⟨0, hm⟩, j), ?_⟩,
      (Claim2.places_iff _ _).1 ((classes_bijective _ _).2 fun (a : A) (c : A) =>
        ⟨e.symm ((e a).1, (e c).2), ⟨?_, ?_⟩, fun b hb => ?_⟩)⟩
    · change (e (e.symm _)).1 = i
      rw [e.apply_symm_apply]
    · change (e (e.symm _)).2 = j
      rw [e.apply_symm_apply]
    · change (e a).1 = (e (e.symm _)).1
      rw [e.apply_symm_apply]
    · change (e (e.symm _)).2 = (e c).2
      rw [e.apply_symm_apply]
    · exact e.injective (by rw [e.apply_symm_apply]; exact Prod.ext hb.1.symm hb.2)
  · constructor
    · intro h
      have hm : m ∣ 6 := ⟨n, h.symm⟩
      have : m ≤ 6 := Nat.le_of_dvd (by decide) hm
      interval_cases m <;> omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl

end Arche.Developments.ThreeCorners.Claim9
