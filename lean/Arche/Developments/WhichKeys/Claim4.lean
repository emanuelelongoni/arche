import Arche.Developments.WhichKeys.Claim2

set_option autoImplicit false

namespace Arche.Developments.WhichKeys.Claim4
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.First.W2Structures.Signatures Claim2
universe s u

/-!
Certificate for the claim `m4` of `dev.alg.structures.homomorphisms.which-keys`, stated in the
subsection "Nothing at all". `IsSub A S` says that the subset `S` is a subalgebra of `A`. "The
smallest" is Mathlib's `IsLeast`.
-/

/-- The step: `x + 2` for even `x`, and `x` for odd `x`. -/
def step (x : ℤ) : ℤ := if Even x then x + 2 else x

/-- The integers with the step as their only key, which has one place. -/
def stepAlg : Alg ⟨Unit, fun _ => 1⟩ := ⟨ℤ, fun _ a => step (a 0)⟩

/-- The common part of all subalgebras that contain `S`. -/
def generated {σ : Signature.{s}} (A : Alg.{s,u} σ) (S : Set A) : Set A :=
  ⋂₀ {U | IsSub A U ∧ S ⊆ U}

/-- The claim `m4`. -/
theorem certificate :
    -- the empty set is a subalgebra if and only if no symbol has zero places
    (∀ (σ : Signature.{s}) (A : Alg.{s,u} σ), IsSub A ∅ ↔ ¬ ∃ c, σ.places c = 0) ∧
    -- `{1}` and `{3}` are closed under the step and have no common element
    (IsSub stepAlg ({1} : Set ℤ) ∧ IsSub stepAlg ({3} : Set ℤ) ∧ ({1} ∩ {3} : Set ℤ) = ∅) ∧
    -- the intersection of all subalgebras that contain `S` is a subalgebra, contains `S`, and lies
    -- in each of them
    (∀ (σ : Signature.{s}) (A : Alg.{s,u} σ) (S : Set A),
      IsSub A (generated A S) ∧ S ⊆ generated A S ∧
        ∀ U, IsSub A U → S ⊆ U → generated A S ⊆ U) ∧
    -- the smallest set of integers that contains 6 and 10 and is closed under `+`, `-` and `0`
    (IsLeast {S : Set ℤ | IsSub (addAlg ℤ) S ∧ {6, 10} ⊆ S} {x | ∃ k : ℤ, x = 2 * k} ∧
      generated (addAlg ℤ) ({6, 10} : Set ℤ) = {x : ℤ | ∃ k : ℤ, x = 2 * k}) := by
  have gen : ∀ (σ : Signature.{s}) (A : Alg.{s,u} σ) (S : Set A),
      IsSub A (generated A S) ∧ S ⊆ generated A S ∧
        ∀ U, IsSub A U → S ⊆ U → generated A S ⊆ U := by
    intro σ A S
    refine ⟨(isSub_iff _ _).2 fun c a ha U hU => ?_, fun x hx U hU => hU.2 hx,
      fun U h1 h2 x hx => hx U ⟨h1, h2⟩⟩
    exact (isSub_iff A U).1 hU.1 c a fun i => ha i U hU
  have least : IsLeast {S : Set ℤ | IsSub (addAlg ℤ) S ∧ {6, 10} ⊆ S} {x | ∃ k : ℤ, x = 2 * k} := by
    refine ⟨⟨(isSub_addAlg _).2 ⟨?_, ?_, 0, rfl⟩, ?_⟩, ?_⟩
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      exact ⟨a + b, (mul_add 2 a b).symm⟩
    · rintro _ ⟨a, rfl⟩
      exact ⟨-a, (mul_neg 2 a).symm⟩
    · rintro x (rfl | rfl)
      · exact ⟨3, rfl⟩
      · exact ⟨5, rfl⟩
    · rintro S ⟨hS, h⟩ _ ⟨k, rfl⟩
      obtain ⟨ha, hn, h0⟩ := (isSub_addAlg S).1 hS
      let H : AddSubgroup ℤ :=
        { carrier := S, add_mem' := fun {x y} hx hy => ha x hx y hy, zero_mem' := h0
          neg_mem' := fun {x} hx => hn x hx }
      have h6 : 6 ∈ H := h (Set.mem_insert 6 _)
      have h10 : 10 ∈ H := h (Set.mem_insert_of_mem 6 (Set.mem_singleton 10))
      -- 2 = 6 + 6 - 10
      have h2 : 2 ∈ H := H.sub_mem (H.add_mem h6 h6) h10
      have := H.zsmul_mem h2 k
      rwa [smul_eq_mul, mul_comm] at this
  refine ⟨fun σ A => ?_, ⟨?_, ?_, ?_⟩, gen, least, ?_⟩
  · rw [isSub_iff]
    constructor
    · rintro h ⟨c, hc⟩
      exact h c (fun i => (Fin.cast hc i).elim0) fun i => (Fin.cast hc i).elim0
    · intro h c a ha
      exact ha ⟨0, Nat.pos_of_ne_zero fun hc => h ⟨c, hc⟩⟩
  · refine (isSub_iff _ _).2 fun c a ha => ?_
    have h : a 0 = (1 : ℤ) := ha 0
    change step (a 0) = 1
    rw [h]; decide
  · refine (isSub_iff _ _).2 fun c a ha => ?_
    have h : a 0 = (3 : ℤ) := ha 0
    change step (a 0) = 3
    rw [h]; decide
  · ext x
    refine ⟨?_, fun h => h.elim⟩
    rintro ⟨h1 : x = 1, h3 : x = 3⟩
    omega
  · refine Set.Subset.antisymm (fun x hx => hx _ least.1) fun x hx U hU => least.2 hU hx

end Arche.Developments.WhichKeys.Claim4
