import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.ExactlyOneWay.Claim7

/-!
Certificate for the claim `m7` of `dev.mod.free.basis.exactly-one-way`, stated in the section
"Which rings give every module a basis?".
A family is a basis if it is linearly independent and spans the whole module.
-/

open Submodule Module

/-- If a scalar `a ≠ 0` kills a module other than `0`, then no family is a basis of it. The ring need
not be commutative. -/
theorem no_basis {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M] {a : R} (ha : a ≠ 0)
    (kills : ∀ z : M, a • z = 0) (nonzero : ∃ z : M, z ≠ 0) (b : ι → M) :
    ¬ (LinearIndependent R b ∧ span R (Set.range b) = ⊤) := by
  rintro ⟨h₁, h₂⟩
  obtain ⟨z, hz⟩ := nonzero
  -- a member `b i` would be killed by `a`, so there are no members
  have none : IsEmpty ι := ⟨fun i => ha (Finsupp.single_eq_zero.1 (linearIndependent_iff.1 h₁
    (Finsupp.single i a) (by rw [Finsupp.linearCombination_single, kills])))⟩
  -- and the empty family generates only `0`
  rw [Set.range_eq_empty, span_empty] at h₂
  exact hz ((mem_bot R).1 (h₂ ▸ mem_top))

/-- The submodule `{0, 2}` of `ℤ/4`. -/
def even : Submodule (ZMod 4) (ZMod 4) where
  carrier := {0, 2}
  zero_mem' := Or.inl rfl
  add_mem' {a b} := by
    change (a = 0 ∨ a = 2) → (b = 0 ∨ b = 2) → a + b = 0 ∨ a + b = 2
    revert a b; decide
  smul_mem' r a := by
    change (a = 0 ∨ a = 2) → r * a = 0 ∨ r * a = 2
    revert r a; decide

theorem two_kills (z : even) : (2 : ZMod 4) • z = 0 := by
  obtain ⟨z, rfl | rfl⟩ := z <;> exact Subtype.ext (by decide)

/-- A `ℤ`-module with a basis has no element `x ≠ 0` that is killed by some `c ≠ 0`. -/
theorem torsion : ∀ (M ι : Type*) [AddCommGroup M] (b : ι → M),
    LinearIndependent ℤ b → span ℤ (Set.range b) = ⊤ →
    ¬ ∃ x : M, x ≠ 0 ∧ ∃ c : ℤ, c ≠ 0 ∧ c • x = 0 := by
  rintro M ι _ b h₁ h₂ ⟨x, hx, c, hc, h⟩
  let B := Basis.mk h₁ h₂.ge
  refine hx (B.repr.map_eq_zero_iff.1 (Finsupp.ext fun i => ?_))
  have e : c * B.repr x i = 0 := by
    have := DFunLike.congr_fun (congrArg B.repr h) i
    rwa [map_smul, map_zero] at this
  exact (mul_eq_zero.1 e).resolve_left hc

/-- The claim `m7`. -/
theorem certificate :
    -- `R/Ra` for `a ≠ 0` without an inverse: `Ra` is the set of multiples of `a`, the quotient is
    -- not `0`, `a` kills it, and no family is a basis of it
    (∀ (R : Type*) [CommRing R] (a : R), a ≠ 0 → (¬ ∃ c : R, c * a = 1) →
      (∀ r : R, r ∈ Ideal.span {a} ↔ ∃ c : R, r = c * a) ∧
      (∃ z : R ⧸ Ideal.span {a}, z ≠ 0) ∧ (∀ z : R ⧸ Ideal.span {a}, a • z = 0) ∧
      ∀ (ι : Type*) (b : ι → R ⧸ Ideal.span {a}),
        ¬ (LinearIndependent R b ∧ span R (Set.range b) = ⊤)) ∧
    -- over any ring, only `0` kills a member of an independent family
    (∀ (R M ι : Type*) [Ring R] [AddCommGroup M] [Module R M] (b : ι → M),
      LinearIndependent R b → ∀ (i : ι) (c : R), c • b i = 0 → c = 0) ∧
    -- a `ℤ`-module with a basis has no `x ≠ 0` that is killed by some `c ≠ 0`
    (∀ (M ι : Type*) [AddCommGroup M] (b : ι → M),
      LinearIndependent ℤ b → span ℤ (Set.range b) = ⊤ →
      ¬ ∃ x : M, x ≠ 0 ∧ ∃ c : ℤ, c ≠ 0 ∧ c • x = 0) ∧
    -- `ℤ/5` over `ℤ`
    (∀ (ι : Type*) (b : ι → ZMod 5), ¬ (LinearIndependent ℤ b ∧ span ℤ (Set.range b) = ⊤)) ∧
    -- `{0, 2}` in `ℤ/4` over `ℤ/4`
    ∃ N : Submodule (ZMod 4) (ZMod 4), (N : Set (ZMod 4)) = {0, 2} ∧
      ∀ (ι : Type*) (b : ι → N),
        ¬ (LinearIndependent (ZMod 4) b ∧ span (ZMod 4) (Set.range b) = ⊤) := by
  refine ⟨fun R _ a ha none => ?_, fun R M ι _ _ _ b hb i c h => ?_, torsion, fun ι b h => ?_,
    even, rfl,
    fun ι => no_basis (a := 2) (by decide) two_kills ⟨⟨2, Or.inr rfl⟩, by decide⟩⟩
  · have mem : ∀ r : R, r ∈ Ideal.span {a} ↔ ∃ c : R, r = c * a := fun r =>
      Ideal.mem_span_singleton'.trans (exists_congr fun c => eq_comm)
    have nonzero : (Ideal.Quotient.mk (Ideal.span {a}) 1) ≠ 0 := fun h => by
      obtain ⟨c, hc⟩ := (mem 1).1 (Ideal.Quotient.eq_zero_iff_mem.1 h)
      exact none ⟨c, hc.symm⟩
    have kills : ∀ z : R ⧸ Ideal.span {a}, a • z = 0 := fun z => by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact Ideal.Quotient.eq_zero_iff_mem.2 ((mem _).2 ⟨r, mul_comm a r⟩)
    exact ⟨mem, ⟨_, nonzero⟩, kills, fun ι => no_basis ha kills ⟨_, nonzero⟩⟩
  · have := linearIndependent_iff.1 hb (Finsupp.single i c)
      (by rw [Finsupp.linearCombination_single, h])
    exact Finsupp.single_eq_zero.1 this
  · exact torsion _ _ b h.1 h.2 ⟨1, by decide, 5, by decide, by decide⟩

end Arche.Developments.ExactlyOneWay.Claim7
