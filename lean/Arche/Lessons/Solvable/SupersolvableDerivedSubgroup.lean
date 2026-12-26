import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.RingTheory.IntegralDomain
import Arche.Lessons.Solvable.SupersolvableChiefFactors

/-!
# The derived subgroup of a supersolvable group centralises the chief factors

`grp.solvable.supersolvable-derived-subgroup`: a finite supersolvable group acts on each chief
factor, a group of prime order, through a commutative group of automorphisms.
-/

namespace Arche.Lessons.Solvable.SupersolvableDerivedSubgroup

open scoped commutatorElement
open Subgroup Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Arche.Lessons.Solvable.SupersolvableChiefFactors

universe u

variable {G : Type u} [Group G]

/-- The homomorphism `α` from `G` to `Aut (H / K)`, where `H / K` is the subgroup of the elements
`hK` of `G / K`. -/
def action (H K : Subgroup G) [hH : H.Normal] [K.Normal] :
    G →* MulAut (H.map (QuotientGroup.mk' K)) :=
  have : (H.map (QuotientGroup.mk' K)).Normal := hH.map _ (QuotientGroup.mk'_surjective K)
  MulAut.conjNormal.comp (QuotientGroup.mk' K)

/-- `α_g (hK) = g h g⁻¹ K`. -/
theorem action_apply (H K : Subgroup G) [H.Normal] [K.Normal] (g h : G) (hh : h ∈ H) :
    (action H K g ⟨QuotientGroup.mk' K h, mem_map_of_mem _ hh⟩ : G ⧸ K) =
      QuotientGroup.mk' K (g * h * g⁻¹) := rfl

/-- The kernel of `α` consists of the `g` with `[g, h] ∈ K` for all `h ∈ H`. -/
theorem coe_ker_action (H K : Subgroup G) [H.Normal] [K.Normal] :
    ((action H K).ker : Set G) = factorCentraliser H K := by
  ext g
  have key : ∀ h (hh : h ∈ H), action H K g ⟨QuotientGroup.mk' K h, mem_map_of_mem _ hh⟩ =
      ⟨QuotientGroup.mk' K h, mem_map_of_mem _ hh⟩ ↔ g * h * g⁻¹ * h⁻¹ ∈ K := fun h hh => by
    rw [Subtype.ext_iff, action_apply H K g h hh, ← mul_inv_eq_one, ← map_inv, ← map_mul]
    exact QuotientGroup.eq_one_iff _
  rw [SetLike.mem_coe, MonoidHom.mem_ker]
  constructor
  · intro hg h hh
    exact (key h hh).1 (by rw [hg]; rfl)
  · intro hg
    refine MulEquiv.ext ?_
    rintro ⟨_, h, hh, rfl⟩
    exact (key h hh).2 (hg h hh)

/-- Part 1: for a chief factor `H / K` of prime order `p`, the centraliser `C` is normal, `G / C` is
cyclic of order dividing `p - 1`, and `G' ≤ C`. -/
theorem centraliser_of_chiefFactor [Finite G] (hG : IsSupersolvable G) {H K : Subgroup G}
    (h : IsChiefFactor H K) :
    ∃ p, p.Prime ∧ K.relIndex H = p ∧ (∀ g ∈ commutator G, ∀ x ∈ H, ⁅g, x⁆ ∈ K) ∧
      ∃ (C : Subgroup G) (_ : C.Normal), (C : Set G) = {g | ∀ x ∈ H, ⁅g, x⁆ ∈ K} ∧
        IsCyclic (G ⧸ C) ∧ Nat.card (G ⧸ C) ∣ p - 1 ∧ commutator G ≤ C := by
  have hH := h.1
  have hK := h.2.1
  have hp := primeFactor_iff.1 (prime_of_isChiefFactor hG h)
  have hcard : Nat.card (H.map (QuotientGroup.mk' K)) = K.relIndex H :=
    (relIndex_eq_card_map K H).symm
  have hf : Fact (Nat.card (H.map (QuotientGroup.mk' K))).Prime := ⟨hcard ▸ hp⟩
  have hcyc : IsCyclic (H.map (QuotientGroup.mk' K)) := isCyclic_of_prime_card rfl
  let e := IsCyclic.mulAutMulEquiv (H.map (QuotientGroup.mk' K))
  -- `G / C` embeds in the group of units modulo `p`
  let j : G ⧸ (action H K).ker →* (ZMod (Nat.card (H.map (QuotientGroup.mk' K))))ˣ :=
    e.toMonoidHom.comp (QuotientGroup.kerLift (action H K))
  have hj : Function.Injective j := e.injective.comp (QuotientGroup.kerLift_injective _)
  have hc : IsCyclic (G ⧸ (action H K).ker) := isCyclic_of_injective j hj
  have hC := coe_ker_action H K
  have hle : commutator G ≤ (action H K).ker := by
    refine (commutator_le.2 fun a _ b _ => ?_ : ⁅(⊤ : Subgroup G), ⊤⁆ ≤ _)
    refine (QuotientGroup.eq_one_iff _).1 ?_
    change QuotientGroup.mk' (action H K).ker ⁅a, b⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact hc.commGroup.mul_comm _ _
  refine ⟨_, hp, rfl, fun g hg => ?_, (action H K).ker, inferInstance, hC, hc, ?_, hle⟩
  · have : g ∈ ((action H K).ker : Set G) := hle hg
    rw [hC] at this
    exact this
  · have := Subgroup.card_dvd_of_injective j hj
    rwa [Nat.card_eq_fintype_card (α := (ZMod _)ˣ), ZMod.card_units, hcard] at this

/-- Part 2: the subgroups `Dᵢ = G' ∩ Gᵢ` for a chief series `G = G₀ > ⋯ > Gₙ = 1`. -/
theorem central_steps [Finite G] (hG : IsSupersolvable G) {S : Series G} (hS : S.IsChief) :
    commutator G ⊓ tm S 0 = commutator G ∧ commutator G ⊓ tm S S.length = ⊥ ∧
      (∀ i, commutator G ⊓ tm S (i + 1) ≤ commutator G ⊓ tm S i) ∧
      (∀ i, (commutator G ⊓ tm S i).Normal) ∧
      ∀ i < S.length,
        (∀ x ∈ commutator G, ∀ y ∈ commutator G ⊓ tm S i, ⁅x, y⁆ ∈ commutator G ⊓ tm S (i + 1)) ∧
        ∃ _ : ((commutator G ⊓ tm S (i + 1)).subgroupOf (commutator G)).Normal,
          ((commutator G ⊓ tm S i).subgroupOf (commutator G)).map (QuotientGroup.mk'
            ((commutator G ⊓ tm S (i + 1)).subgroupOf (commutator G))) ≤ center _ := by
  have hn : ∀ i, (commutator G ⊓ tm S i).Normal := fun i => by
    have := isNormal_iff.1 hS.1 i
    infer_instance
  refine ⟨by rw [tm_zero, inf_top_eq], by rw [tm_length, inf_bot_eq],
    fun i => inf_le_inf_left _ (tm_antitone S i.le_succ), hn, fun i hi => ?_⟩
  have step : ∀ x ∈ commutator G, ∀ y ∈ commutator G ⊓ tm S i,
      ⁅x, y⁆ ∈ commutator G ⊓ tm S (i + 1) := fun x hx y hy => by
    obtain ⟨_, _, _, h, _⟩ := centraliser_of_chiefFactor hG ((isChief_iff.1 hS).2 i hi)
    refine ⟨?_, h x hx y hy.2⟩
    rw [commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem hx hy.1) ((commutator G).inv_mem hx)) ((commutator G).inv_mem hy.1)
  refine ⟨step, normal_of_normal (hn _), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  refine mem_center_iff.2 fun x => ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ x
  rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).2 (mem_subgroupOf.2 (step x x.2 y hy))

/-- `grp.solvable.supersolvable-derived-subgroup.proof-automorphisms-of-a-group-of-prime-order`:
both parts of the theorem. -/
theorem derived_subgroup_centralises (G : Type u) [Group G] [Finite G] (hG : IsSupersolvable G) :
    (∀ H K : Subgroup G, IsChiefFactor H K →
      ∃ p, p.Prime ∧ K.relIndex H = p ∧ (∀ g ∈ commutator G, ∀ x ∈ H, ⁅g, x⁆ ∈ K) ∧
        ∃ (C : Subgroup G) (_ : C.Normal), (C : Set G) = {g | ∀ x ∈ H, ⁅g, x⁆ ∈ K} ∧
          IsCyclic (G ⧸ C) ∧ Nat.card (G ⧸ C) ∣ p - 1 ∧ commutator G ≤ C) ∧
    ∀ S : Series G, S.IsChief →
      commutator G ⊓ tm S 0 = commutator G ∧ commutator G ⊓ tm S S.length = ⊥ ∧
      (∀ i, commutator G ⊓ tm S (i + 1) ≤ commutator G ⊓ tm S i) ∧
      (∀ i, (commutator G ⊓ tm S i).Normal) ∧
      ∀ i < S.length,
        (∀ x ∈ commutator G, ∀ y ∈ commutator G ⊓ tm S i, ⁅x, y⁆ ∈ commutator G ⊓ tm S (i + 1)) ∧
        ∃ _ : ((commutator G ⊓ tm S (i + 1)).subgroupOf (commutator G)).Normal,
          ((commutator G ⊓ tm S i).subgroupOf (commutator G)).map (QuotientGroup.mk'
            ((commutator G ⊓ tm S (i + 1)).subgroupOf (commutator G))) ≤ center _ :=
  ⟨fun _ _ h => centraliser_of_chiefFactor hG h, fun _ hS => central_steps hG hS⟩

end Arche.Lessons.Solvable.SupersolvableDerivedSubgroup
