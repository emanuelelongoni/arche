import Arche.Developments.CloseEnough.Claim1
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.RingTheory.Ideal.Defs

set_option autoImplicit false

namespace Arche.Developments.CloseEnough.Claim3

/-!
Certificate for the claim `m3` of `dev.top.filters.filters-suffice.close-enough`, stated in
the section "Which demands can be met together?" and its note on ideals.

Filters are families of sets, with `Laws` (a filter) and `Proper` (a proper filter) as in `Claim1`.
The ring of all subsets of `X` is Mathlib's `AsBoolRing (Set X)`; `toBoolRing S` is the set `S` as an
element of this ring. Its sum and product are named in the certificate.
-/

open Set Arche.FilterNet
open Arche.Lessons.First.W4Topology.FilterBases
open Arche.Developments.CloseEnough.Claim1

/-- The complements of the sets of a filter form an ideal in the ring of all subsets. -/
def smallSets {X : Type*} {𝓕 : Set (Set X)} (h : Laws 𝓕) : Ideal (AsBoolRing (Set X)) where
  carrier := {a | (ofBoolRing a)ᶜ ∈ 𝓕}
  zero_mem' := by
    obtain ⟨A, hA⟩ := h.someSet
    exact h.enlarge hA fun x _ hx => hx
  add_mem' := by
    intro a b ha hb
    refine h.enlarge (h.meet ha hb) fun x hx hab => ?_
    rw [ofBoolRing_add] at hab
    exact hab.elim (fun h => hx.1 h.1) fun h => hx.2 h.1
  smul_mem' := by
    intro c a ha
    refine h.enlarge ha fun x hx hca => hx ?_
    rw [smul_eq_mul, ofBoolRing_mul] at hca
    exact hca.2

/-- The claim `m3`. -/
theorem certificate :
    -- for a non-empty set `X`: some proper filter contains `𝓢` iff any finitely many members of `𝓢`
    -- have a common point
    (∀ (X : Type*) [Nonempty X] (𝓢 : Set (Set X)),
      (∃ 𝓕, Proper 𝓕 ∧ 𝓢 ⊆ 𝓕) ↔ ∀ E ⊆ 𝓢, E.Finite → E.Nonempty → ∃ x, ∀ S ∈ E, x ∈ S) ∧
    -- the sets `(r, ∞)` have no common point, and some proper filter contains them all
    ((¬ ∃ x : ℝ, ∀ r : ℝ, x ∈ Ioi r) ∧ ∃ 𝓕 : Set (Set ℝ), Proper 𝓕 ∧ ∀ r : ℝ, Ioi r ∈ 𝓕) ∧
    -- in the ring of all subsets of `X` the sum is the symmetric difference and the product is the
    -- intersection
    (∀ (X : Type*),
      (∀ S T : Set X, toBoolRing S + toBoolRing T = toBoolRing ((S \ T) ∪ (T \ S))) ∧
      (∀ S T : Set X, toBoolRing S * toBoolRing T = toBoolRing (S ∩ T)) ∧
      -- the complements of the sets of a filter form an ideal
      ∀ 𝓕 : Set (Set X), Laws 𝓕 →
        ∃ I : Ideal (AsBoolRing (Set X)), ∀ S : Set X, toBoolRing S ∈ I ↔ ∃ T ∈ 𝓕, S = Tᶜ) := by
  refine ⟨fun X _ 𝓢 => (exists_proper_iff 𝓢).trans (finitelyMeeting_iff 𝓢),
    ⟨fun ⟨x, h⟩ => lt_irrefl x (h x), _, rays_base.proper, fun r => ⟨_, ⟨r, rfl⟩, Subset.rfl⟩⟩,
    fun X => ⟨fun S T => rfl, fun S T => rfl, fun 𝓕 h => ⟨smallSets h, fun S => ⟨fun hS => ?_, ?_⟩⟩⟩⟩
  · exact ⟨Sᶜ, hS, (compl_compl S).symm⟩
  · rintro ⟨T, hT, rfl⟩
    change Tᶜᶜ ∈ 𝓕
    rwa [compl_compl]

end Arche.Developments.CloseEnough.Claim3
