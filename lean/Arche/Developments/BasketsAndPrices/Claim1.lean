import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.BasketsAndPrices.Claim1

open Module

/-!
Certificate for the claim `m1` of `dev.lin.dual.second.baskets-and-prices`, stated in the opening
and in the note on the million.
-/

variable {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The matching `J_B` of a basis `b`: the linear map from `V` to its dual space that sends each
`b i` to the coordinate functional `b_i^*`. -/
noncomputable def matching (b : Basis ι K V) : V →ₗ[K] Dual K V :=
  b.constr K fun i => b.coord i

theorem matching_basis (b : Basis ι K V) (i : ι) : matching b (b i) = b.coord i :=
  b.constr_basis K _ i

/-- If each `c i` is `t` times `b i`, then `t` times the coordinate for `c` is the one for `b`. -/
theorem smul_coord {b c : Basis ι K V} {t : K} (h : ∀ i, c i = t • b i) (i : ι) :
    t • c.coord i = b.coord i := by
  classical
  refine c.ext fun j => ?_
  rw [LinearMap.smul_apply, Basis.coord_apply, Basis.repr_self, h j, map_smul, Basis.coord_apply,
    Basis.repr_self]

/-- Scaling a basis by `t` divides its matching by `t ^ 2`. -/
theorem sq_smul_matching {b c : Basis ι K V} {t : K} (h : ∀ i, c i = t • b i) :
    t ^ 2 • matching c = matching b := by
  refine b.ext fun i => ?_
  rw [matching_basis, ← smul_coord h i, ← matching_basis c i, h i, map_smul, LinearMap.smul_apply,
    smul_smul, pow_two]

/-- The claim `m1`. -/
theorem certificate {ι : Type*} [Finite ι] :
    -- the matching sends `b i` to `b_i^*`, the functional with the value 1 at `b i` and 0 at
    -- the other members of the basis
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (b : Basis ι K V),
      (∀ i, matching b (b i) = b.coord i) ∧ (∀ i, b.coord i (b i) = 1) ∧
        ∀ i j, i ≠ j → b.coord i (b j) = 0) ∧
    -- for `t` other than 0 the family of all `t b_i` is a basis `c`, and `t^2 J_C = J_B`
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (b : Basis ι K V) (t : K), t ≠ 0 →
      ∃ c : Basis ι K V, (∀ i, c i = t • b i) ∧ t ^ 2 • matching c = matching b) ∧
    -- the same for every basis `c` with these members
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (b c : Basis ι K V) (t : K),
      (∀ i, c i = t • b i) → t ^ 2 • matching c = matching b) ∧
    -- a thousandth of the unit: the matching is a million times as large
    (∀ (V : Type*) [AddCommGroup V] [Module ℚ V] (b c : Basis ι ℚ V),
      (∀ i, c i = (1 / 1000 : ℚ) • b i) → matching c = (1000000 : ℚ) • matching b) := by
  refine ⟨fun K V _ _ _ b => ⟨matching_basis b, fun i => by simp, fun i j hij => ?_⟩,
    fun K V _ _ _ b t ht => ?_, fun K V _ _ _ b c t h => sq_smul_matching h,
    fun V _ _ b c h => ?_⟩
  · simp [Ne.symm hij]
  · have h : ∀ i, b.unitsSMul (fun _ => Units.mk0 t ht) i = t • b i := fun i => by
      rw [Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0]
    exact ⟨_, h, sq_smul_matching h⟩
  · rw [← sq_smul_matching h, smul_smul]
    norm_num

end Arche.Developments.BasketsAndPrices.Claim1
