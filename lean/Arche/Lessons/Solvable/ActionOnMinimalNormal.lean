import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic
import Arche.Lessons.Solvable.AbelianMinimalNormal

/-!
# The action on a minimal normal subgroup

`grp.solvable.minimal-normal-irreducible-action`: conjugation by `G` on a normal elementary abelian
`p`-subgroup `N` is linear over the field with `p` elements, the normal subgroups of `G` inside `N`
are the invariant subspaces, and `N` is minimal normal if and only if the action is irreducible.

The group `N`, written additively, is Mathlib's `Additive N`; `ofMul x` is the vector `x`.
-/

namespace Arche.Lessons.Solvable.ActionOnMinimalNormal

open Subgroup Arche.Lessons.GroupSeries.Defs
open Additive (ofMul toMul)
open scoped IsMulCommutative

universe u

variable {G : Type u} [Group G]

/-- A basis of a finite vector space `V` identifies `GL(V)` with the invertible matrices. -/
theorem generalLinear_equiv (p : ℕ) [Fact p.Prime] (V : Type*) [AddCommGroup V] [Module (ZMod p) V]
    [Finite V] : Nonempty (LinearMap.GeneralLinearGroup (ZMod p) V ≃*
      GL (Fin (Module.finrank (ZMod p) V)) (ZMod p)) := by
  have : Module.Finite (ZMod p) V := Module.Finite.of_finite
  exact ⟨Units.mapEquiv (LinearMap.toMatrixAlgEquiv (Module.finBasis (ZMod p) V)).toMulEquiv⟩

section Action

variable (p : ℕ) (N : Subgroup G) [hN : N.Normal] [IsMulCommutative N]
  [Module (ZMod p) (Additive N)]

/-- `c_g`, the map `x ↦ g x g⁻¹` of `N`. It respects sums, which are products, so it is linear. -/
def conjLinear (g : G) : Additive N →ₗ[ZMod p] Additive N :=
  AddMonoidHom.toZModLinearMap p
    { toFun := fun v => ofMul ⟨g * (toMul v : N) * g⁻¹, hN.conj_mem _ (toMul v).2 g⟩
      map_zero' := congrArg ofMul (Subtype.ext (by simp))
      map_add' := fun v w => congrArg ofMul (Subtype.ext (by simp)) }

theorem conjLinear_apply (g : G) (x : N) :
    conjLinear p N g (ofMul x) = ofMul ⟨g * x * g⁻¹, hN.conj_mem _ x.2 g⟩ := rfl

/-- `c_{gh} = c_g ∘ c_h` and `c_1 = 1`. -/
def conjHom : G →* (Additive N →ₗ[ZMod p] Additive N) where
  toFun := conjLinear p N
  map_one' := LinearMap.ext fun v => congrArg ofMul (Subtype.ext (by
    change 1 * ((toMul v : N) : G) * 1⁻¹ = (toMul v : N)
    group))
  map_mul' g h := LinearMap.ext fun v => congrArg ofMul (Subtype.ext (by
    change g * h * ((toMul v : N) : G) * (g * h)⁻¹ = g * (h * (toMul v : N) * h⁻¹) * g⁻¹
    group))

/-- `g ↦ c_g` as a homomorphism to `GL(N)`; the inverse of `c_g` is `c_{g⁻¹}`. -/
def action : G →* LinearMap.GeneralLinearGroup (ZMod p) (Additive N) := (conjHom p N).toHomUnits

theorem action_apply (g : G) (x : N) :
    (action p N g : Additive N →ₗ[ZMod p] Additive N) (ofMul x) =
      ofMul ⟨g * x * g⁻¹, hN.conj_mem _ x.2 g⟩ := rfl

/-- The kernel of the action is the centraliser of `N`. -/
theorem ker_action : (action p N).ker = centralizer (N : Set G) := by
  ext g
  rw [MonoidHom.mem_ker, mem_centralizer_iff]
  constructor
  · intro h x hx
    have h1 := action_apply p N g ⟨x, hx⟩
    rw [h] at h1
    have h2 : x = g * x * g⁻¹ := congrArg (fun v : Additive N => ((toMul v : N) : G)) h1
    exact (eq_mul_inv_iff_mul_eq.1 h2)
  · intro h
    refine Units.ext (LinearMap.ext fun v => ?_)
    refine congrArg ofMul (Subtype.ext ?_)
    change g * ((toMul v : N) : G) * g⁻¹ = (toMul v : N)
    rw [← h _ (toMul v).2, mul_inv_cancel_right]

/-- The subgroups of `G` inside `N` are the subspaces of `N`. -/
def subspaceEquiv : Submodule (ZMod p) (Additive N) ≃ {K : Subgroup G // K ≤ N} where
  toFun U :=
    ⟨{ carrier := {x | ∃ h : x ∈ N, ofMul (⟨x, h⟩ : N) ∈ U}
       one_mem' := ⟨N.one_mem, U.zero_mem⟩
       mul_mem' := fun ⟨h, hx⟩ ⟨h', hy⟩ => ⟨N.mul_mem h h', U.add_mem hx hy⟩
       inv_mem' := fun ⟨h, hx⟩ => ⟨N.inv_mem h, U.neg_mem hx⟩ }, fun _ hx => hx.1⟩
  invFun K := AddSubgroup.toZModSubmodule p
    { carrier := {v | ((toMul v : N) : G) ∈ K.1}
      zero_mem' := K.1.one_mem
      add_mem' := fun hx hy => K.1.mul_mem hx hy
      neg_mem' := fun hx => K.1.inv_mem hx }
  left_inv U := by
    ext v
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(toMul v).2, h⟩⟩
  right_inv K := by
    refine Subtype.ext (Subgroup.ext fun x => ?_)
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨K.2 h, h⟩⟩

omit hN in
theorem mem_subspaceEquiv (U : Submodule (ZMod p) (Additive N)) (x : N) :
    (x : G) ∈ (subspaceEquiv p N U).1 ↔ ofMul x ∈ U := ⟨fun ⟨_, h⟩ => h, fun h => ⟨x.2, h⟩⟩

/-- `U` is carried into itself by every `c_g`. -/
def Invariant (U : Submodule (ZMod p) (Additive N)) : Prop :=
  ∀ g : G, ∀ v ∈ U, (action p N g : Additive N →ₗ[ZMod p] Additive N) v ∈ U

theorem normal_iff_invariant (U : Submodule (ZMod p) (Additive N)) :
    (subspaceEquiv p N U).1.Normal ↔ Invariant p N U := by
  constructor
  · intro h g v hv
    exact (mem_subspaceEquiv p N U ⟨_, hN.conj_mem _ (toMul v).2 g⟩).1
      (h.conj_mem _ ((mem_subspaceEquiv p N U (toMul v)).2 hv) g)
  · exact fun h => ⟨fun x ⟨hx, hU⟩ g => ⟨hN.conj_mem x hx g, h g _ hU⟩⟩

/-- `N` is minimal normal if and only if `G` acts irreducibly. -/
theorem minimalNormal_iff : MinimalNormal N ↔
    N ≠ ⊥ ∧ ∀ U : Submodule (ZMod p) (Additive N), Invariant p N U → U = ⊥ ∨ U = ⊤ := by
  have hbot : (subspaceEquiv p N ⊥).1 = ⊥ := by
    refine (eq_bot_iff_forall _).2 fun x ⟨hx, h⟩ => ?_
    exact congrArg (fun v : Additive N => ((toMul v : N) : G)) ((Submodule.mem_bot _).1 h)
  have htop : (subspaceEquiv p N ⊤).1 = N :=
    le_antisymm (subspaceEquiv p N ⊤).2 fun x hx => ⟨hx, Submodule.mem_top⟩
  constructor
  · rintro ⟨-, h1, hmin⟩
    refine ⟨h1, fun U hU => ?_⟩
    rcases hmin _ ((normal_iff_invariant p N U).2 hU) (subspaceEquiv p N U).2 with h | h
    · exact Or.inl ((subspaceEquiv p N).injective (Subtype.ext (h.trans hbot.symm)))
    · exact Or.inr ((subspaceEquiv p N).injective (Subtype.ext (h.trans htop.symm)))
  · rintro ⟨h1, h⟩
    refine ⟨hN, h1, fun K hK hle => ?_⟩
    obtain ⟨U, hU⟩ := (subspaceEquiv p N).surjective ⟨K, hle⟩
    have hU : (subspaceEquiv p N U).1 = K := congrArg Subtype.val hU
    rcases h U ((normal_iff_invariant p N U).1 (hU.symm ▸ hK)) with rfl | rfl
    · exact Or.inl (hU.symm.trans hbot)
    · exact Or.inr (hU.symm.trans htop)

end Action

/-- `grp.solvable.minimal-normal-irreducible-action.proof-invariant-subspaces-are-normal-subgroups`.
`N` is a finite abelian normal subgroup of an arbitrary group `G` with `x ^ p = 1` for `x ∈ N`. -/
theorem invariant_subspaces_are_normal_subgroups (p : ℕ) [Fact p.Prime] (N : Subgroup G)
    [hN : N.Normal] [Finite N] [IsMulCommutative N] (hp : ∀ x ∈ N, x ^ p = 1) :
    -- `N`, written additively, is a vector space over the field with `p` elements
    ∃ (_ : Module (ZMod p) (Additive N))
      (c : G →* LinearMap.GeneralLinearGroup (ZMod p) (Additive N)),
      -- Part 1: the homomorphism `g ↦ c_g`, its kernel, the action of `G / N`, and the dimension
      (∀ (g : G) (x : N), (c g : Additive N →ₗ[ZMod p] Additive N) (ofMul x) =
        ofMul ⟨g * x * g⁻¹, hN.conj_mem _ x.2 g⟩) ∧
      c.ker = centralizer (N : Set G) ∧ N ≤ centralizer (N : Set G) ∧
      (∃ c' : G ⧸ N →* LinearMap.GeneralLinearGroup (ZMod p) (Additive N),
        ∀ g : G, c' (QuotientGroup.mk g) = c g) ∧
      Nonempty (G ⧸ centralizer (N : Set G) ≃* c.range) ∧
      (∃ d, Nat.card N = p ^ d ∧ Module.finrank (ZMod p) (Additive N) = d ∧
        Nonempty (LinearMap.GeneralLinearGroup (ZMod p) (Additive N) ≃* GL (Fin d) (ZMod p)) ∧
        ∃ L : Subgroup (GL (Fin d) (ZMod p)),
          Nonempty (G ⧸ centralizer (N : Set G) ≃* L)) ∧
      -- Part 2: subgroups of `N` are subspaces, and the normal ones are the invariant ones
      (∃ e : Submodule (ZMod p) (Additive N) ≃ {K : Subgroup G // K ≤ N},
        (∀ U (x : N), (x : G) ∈ (e U).1 ↔ ofMul x ∈ U) ∧
        ∀ U, (e U).1.Normal ↔
          ∀ g : G, ∀ v ∈ U, (c g : Additive N →ₗ[ZMod p] Additive N) v ∈ U) ∧
      -- Part 3
      (MinimalNormal N ↔ N ≠ ⊥ ∧ ∀ U : Submodule (ZMod p) (Additive N),
        (∀ g : G, ∀ v ∈ U, (c g : Additive N →ₗ[ZMod p] Additive N) v ∈ U) → U = ⊥ ∨ U = ⊤) := by
  let m : Module (ZMod p) (Additive N) :=
    AddCommGroup.zmodModule fun v => congrArg ofMul (Subtype.ext (hp _ (toMul v).2) :
      (toMul v : N) ^ p = 1)
  have hker := ker_action p N
  have hle : N ≤ centralizer (N : Set G) := le_centralizer N
  -- the first isomorphism theorem
  let i : G ⧸ centralizer (N : Set G) ≃* (action p N).range :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivRange (action p N))
  obtain ⟨t⟩ := generalLinear_equiv p (Additive N)
  refine ⟨m, action p N, action_apply p N, hker, hle,
    ⟨QuotientGroup.lift N (action p N) fun x hx => ?_, fun _ => rfl⟩, ⟨i⟩,
    ⟨_, AbelianMinimalNormal.card_eq_pow_dim (p := p) (Additive N), rfl, ⟨t⟩,
      (action p N).range.map t.toMonoidHom,
      ⟨i.trans ((action p N).range.equivMapOfInjective _ t.injective)⟩⟩,
    ⟨subspaceEquiv p N, mem_subspaceEquiv p N, normal_iff_invariant p N⟩, minimalNormal_iff p N⟩
  exact MonoidHom.mem_ker.1 (hker ▸ hle hx)

end Arche.Lessons.Solvable.ActionOnMinimalNormal
