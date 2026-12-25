import Arche.Lessons.GroupProofs.FreeUniversal2.Unique
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeUniversal2.VisibleImage

open Arche.Lessons.GroupProofs.FreeUniversal2.Unique

universe u v

/-- `(1 2)`, with the three points named `0, 1, 2`. -/
def s : Equiv.Perm (Fin 3) := Equiv.swap 0 1

/-- `(1 2 3)`, with the three points named `0, 1, 2`. -/
def c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

theorem c_cycle : c 0 = 1 ∧ c 1 = 2 ∧ c 2 = 0 := by decide

/-- The two products of the text: `(1 2)(1 2 3) = (2 3)` and `(1 2 3)(1 2) = (1 3)`. -/
theorem products : s * c = Equiv.swap 1 2 ∧ c * s = Equiv.swap 0 2 := by decide

/-- `grp.free.free-group-small-rank.proof-map-onto-a-non-abelian-group`. For any group `F` free on
`X` by the universal property: if `x` is the only symbol, `n ↦ xⁿ` is an isomorphism from `ℤ`; if
there are two symbols, the group is not abelian, because their images in `S₃` do not commute. -/
theorem rank_one_and_nonabelian {X : Type u} {F : Type v} [Group F] {i : X → F}
    (hF : IsFreeOn F i) :
    (∀ x : X, (∀ y, y = x) →
      ∃ e : Multiplicative ℤ ≃* F, ∀ n : ℤ, e (Multiplicative.ofAdd n) = i x ^ n) ∧
    (∀ x y : X, x ≠ y → i x * i y ≠ i y * i x) := by
  classical
  constructor
  · intro x hx
    -- `x` generates
    have hgen (g : F) : ∃ n : ℤ, i x ^ n = g := by
      have hr : Set.range i = {i x} := by
        ext a
        exact ⟨by rintro ⟨y, rfl⟩; rw [hx y]; rfl, fun h => ⟨x, h.symm⟩⟩
      have hg : g ∈ Subgroup.closure (Set.range i) := closure_range hF ▸ Subgroup.mem_top g
      rw [hr, ← Subgroup.zpowers_eq_closure] at hg
      exact hg
    -- the homomorphism to `ℤ` with `x ↦ 1` separates the powers of `x`
    obtain ⟨f, hf⟩ := hF.extends (ULift.{v} (Multiplicative ℤ))
      fun _ => ULift.up (Multiplicative.ofAdd 1)
    have hpow (n : ℤ) : (f (i x ^ n)).down = Multiplicative.ofAdd n := by
      rw [map_zpow, hf]
      change (Multiplicative.ofAdd (1 : ℤ)) ^ n = _
      rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
    refine ⟨MulEquiv.ofBijective (zpowersHom F (i x)) ⟨fun m n h => ?_, fun g => ?_⟩,
      fun n => rfl⟩
    · have h' : i x ^ m.toAdd = i x ^ n.toAdd := h
      have := hpow m.toAdd
      rw [h', hpow] at this
      exact this.symm
    · obtain ⟨n, hn⟩ := hgen g
      exact ⟨Multiplicative.ofAdd n, hn⟩
  · intro x y hxy h
    obtain ⟨f, hf⟩ := hF.extends (ULift.{v} (Equiv.Perm (Fin 3)))
      fun z => ULift.up (if z = x then s else if z = y then c else 1)
    have hfx : (f (i x)).down = s := by rw [hf]; exact ite_eq_left rfl
    have hfy : (f (i y)).down = c := by
      rw [hf]; exact (ite_eq_right (Ne.symm hxy)).trans (ite_eq_left rfl)
    have h' : (f (i x)).down * (f (i y)).down = (f (i y)).down * (f (i x)).down :=
      congrArg ULift.down (((map_mul f _ _).symm.trans (congrArg f h)).trans (map_mul f _ _))
    rw [hfx, hfy, products.1, products.2] at h'
    exact absurd h' (by decide)

/-- The same for the group `F(X)` of reduced words. -/
theorem freeGroup_rank_one_and_nonabelian (X : Type u) :
    (∀ x : X, (∀ y, y = x) → ∃ e : Multiplicative ℤ ≃* FreeGroup X,
      ∀ n : ℤ, e (Multiplicative.ofAdd n) = FreeGroup.of x ^ n) ∧
    (∀ x y : X, x ≠ y → FreeGroup.of x * FreeGroup.of y ≠ FreeGroup.of y * FreeGroup.of x) :=
  rank_one_and_nonabelian (freeGroup_isFreeOn X)

end Arche.Lessons.GroupProofs.FreeUniversal2.VisibleImage
