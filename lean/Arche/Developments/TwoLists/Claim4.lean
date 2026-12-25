import Arche.Lessons.First.W2Closure.OrderFour

set_option autoImplicit false

namespace Arche.Developments.TwoLists.Claim4
open Arche.Lessons.First.W2Closure.OrderFour

/-!
Certificate for the claim `m4` of `dev.alg.closure.models-laws.two-lists`, the section "All groups with the laws of
the square".

The symmetry group of the square is Mathlib's `DihedralGroup 4`, with the rotations `r i` and the reflections
`sr i`; `r 1` and `r 3` are the rotations by `90°` in the two directions. `grpAlg G ∈ Satisfying n` says that all
laws of `ℤ/n` hold in the group `G`.
-/

/-- The remainder modulo `2`, from `ℤ/4` onto `ℤ/2`. -/
def rem : ZMod 4 →+ ZMod 2 := (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)).toAddMonoidHom

theorem rem_surjective : Function.Surjective rem := ZMod.ringHom_surjective _

/-- The remainder modulo `2` goes to its double. -/
def double : ZMod 2 →+ ZMod 4 where
  toFun x := 2 * (x.val : ZMod 4)
  map_zero' := by decide
  map_add' := by decide

theorem double_injective : Function.Injective double := by decide

theorem double_range : (double.range : Set (ZMod 4)) = {0, 2} := by
  ext x
  change (∃ y, double y = x) ↔ x ∈ ({0, 2} : Set (ZMod 4))
  revert x
  decide

/-- The pairs in `ℤ/4 × ℤ/4` whose second entry is `0` or `2`. -/
def pairs : AddSubgroup (ZMod 4 × ZMod 4) := (AddMonoidHom.id (ZMod 4) |>.prodMap double).range

theorem pairs_eq : (pairs : Set (ZMod 4 × ZMod 4)) = {p | p.2 = 0 ∨ p.2 = 2} := by
  ext ⟨x, y⟩
  change (∃ p : ZMod 4 × ZMod 2, (p.1, double p.2) = (x, y)) ↔ y = 0 ∨ y = 2
  revert x y
  decide

/-- The claim `m4`. -/
theorem certificate :
    -- `ℤ/2` is a quotient of `ℤ/4`, by the remainder modulo `2`, and isomorphic to the subgroup `{0, 2}`
    ((∃ f : ZMod 4 →+ ZMod 2, Function.Surjective f ∧ (∀ k : ℕ, f k = k) ∧
        Nonempty (ZMod 4 ⧸ f.ker ≃+ ZMod 2)) ∧
      ∃ H : AddSubgroup (ZMod 4), (H : Set (ZMod 4)) = {0, 2} ∧ Nonempty (ZMod 2 ≃+ H)) ∧
    -- `ℤ/4 × ℤ/2` is isomorphic to a subgroup of `ℤ/4 × ℤ/4`, the pairs whose second entry is `0` or `2`
    (∃ H : AddSubgroup (ZMod 4 × ZMod 4), (H : Set (ZMod 4 × ZMod 4)) = {p | p.2 = 0 ∨ p.2 = 2} ∧
      Nonempty (ZMod 4 × ZMod 2 ≃+ H)) ∧
    -- in `ℤ/8` not every `x` satisfies `4 x = 0`, for `4 · 1 ≠ 0`
    ((¬ ∀ x : ZMod 8, 4 • x = 0) ∧ 4 • (1 : ZMod 8) ≠ 0) ∧
    -- the symmetry group of the square is not commutative: no reflection commutes with a rotation by `90°`
    ((¬ ∀ g h : DihedralGroup 4, g * h = h * g) ∧
      ∀ i : ZMod 4, DihedralGroup.sr i * .r 1 ≠ .r 1 * .sr i ∧ DihedralGroup.sr i * .r 3 ≠ .r 3 * .sr i) ∧
    -- in `ℤ/2` the law `2 x = 0` holds and in `ℤ/4` it does not
    ((∀ x : ZMod 2, 2 • x = 0) ∧ ¬ ∀ x : ZMod 4, 2 • x = 0) ∧
    -- so `ℤ/2` and `ℤ/4 × ℤ/2` satisfy all laws of `ℤ/4`, and `ℤ/8` and the symmetries of the square do not
    (grpAlg (ZMod 2) ∈ Satisfying 4 ∧ grpAlg (ZMod 4 × ZMod 2) ∈ Satisfying 4 ∧
      grpAlg (ZMod 8) ∉ Satisfying 4 ∧ grpAlg (Additive (DihedralGroup 4)) ∉ Satisfying 4) ∧
    -- and `ℤ/4` does not satisfy all laws of `ℤ/2`
    grpAlg (ZMod 4) ∉ Satisfying 2 := by
  have four (G : Type) [AddGroup G] := group_iff four_means four_means G
  have noncomm : ¬ ∀ g h : DihedralGroup 4, g * h = h * g := by decide
  refine ⟨⟨⟨rem, rem_surjective, fun k => map_natCast (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)) k,
      ⟨QuotientAddGroup.quotientKerEquivOfSurjective rem rem_surjective⟩⟩,
      double.range, double_range, ⟨AddMonoidHom.ofInjective double_injective⟩⟩,
    ⟨pairs, pairs_eq, ⟨AddMonoidHom.ofInjective (f := (AddMonoidHom.id (ZMod 4)).prodMap double) ?_⟩⟩,
    by decide, ⟨noncomm, by decide⟩, by decide,
    ⟨(four _).mpr (by decide), (four _).mpr (by decide), fun h => absurd ((four _).mp h).2 (by decide),
      fun h => noncomm ((four _).mp h).1⟩,
    fun h => absurd ((group_iff two_means two_means _).mp h).2 (by decide)⟩
  exact Function.Injective.prodMap Function.injective_id double_injective

end Arche.Developments.TwoLists.Claim4
