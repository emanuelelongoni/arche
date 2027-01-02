import Arche.Lessons.Nilpotent.ClosureOfNilpotency
import Mathlib.Tactic

/-!
# Nilpotency passes up from a central quotient

Two proofs of the bound `c + 1`: pulling a central series of `G/N` back to `G`, and pushing the
lower central series of `G` into `N`. In Mathlib's numbering the term `γ_{i+1}` of the prose is
`(⊤ : Subgroup G).lowerCentralSeries i`.
-/

namespace Arche.Lessons.Nilpotent.CentralQuotientCriterion

open Subgroup ClosureOfNilpotency
open scoped commutatorElement

universe u

/-- The theorem on central quotients, for every group. -/
def Criterion : Prop :=
  ∀ (G : Type u) [Group G],
    -- a subgroup of the centre is normal
    (∀ N : Subgroup G, N ≤ center G → N.Normal) ∧
    -- 1
    (∀ (N : Subgroup G) [N.Normal], N ≤ center G → Group.IsNilpotent (G ⧸ N) →
      Group.IsNilpotent G ∧ Group.nilpotencyClass G ≤ Group.nilpotencyClass (G ⧸ N) + 1) ∧
    -- 2
    (Group.IsNilpotent G ↔ Group.IsNilpotent (G ⧸ center G)) ∧
    (Group.IsNilpotent G → 1 ≤ Group.nilpotencyClass G →
      Group.nilpotencyClass (G ⧸ center G) = Group.nilpotencyClass G - 1)

theorem normal_of_le_center {G : Type*} [Group G] {N : Subgroup G} (h : N ≤ center G) :
    N.Normal :=
  ⟨fun n hn g => by rwa [mem_center_iff.1 (h hn) g, mul_inv_cancel_right]⟩

/-- `γ_c(G) ≤ Z(G)` if `G` has class `c ≥ 1`, because `[γ_c(G), G] = γ_{c+1}(G) = 1`. -/
theorem last_term_central {G : Type*} [Group G] [Group.IsNilpotent G]
    (hc : 1 ≤ Group.nilpotencyClass G) :
    (⊤ : Subgroup G).lowerCentralSeries (Group.nilpotencyClass G - 1) ≤ center G := by
  intro x hx
  refine mem_center_iff.2 fun g => (commutatorElement_eq_one_iff_mul_comm.1 ?_).symm
  have h : ⁅x, g⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (Group.nilpotencyClass G - 1 + 1) :=
    commutator_mem_commutator hx (mem_top g)
  rwa [Nat.sub_add_cancel hc, lowerCentralSeries_nilpotencyClass, mem_bot] at h

/-- Part 2, deduced from part 1 as in both proofs. -/
theorem criterion_of_part_one
    (one : ∀ (G : Type u) [Group G] (N : Subgroup G) [N.Normal], N ≤ center G →
      Group.IsNilpotent (G ⧸ N) →
      Group.IsNilpotent G ∧ Group.nilpotencyClass G ≤ Group.nilpotencyClass (G ⧸ N) + 1) :
    Criterion.{u} := by
  intro G _
  refine ⟨fun N => normal_of_le_center, fun N _ => one G N, ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · exact (lower_image (QuotientGroup.mk' (center G)) (QuotientGroup.mk'_surjective _)).1
  · exact (one G (center G) le_rfl h).1
  · intro h hc
    have hQ := (lower_image (QuotientGroup.mk' (center G)) (QuotientGroup.mk'_surjective _)).1
    have lower := (one G (center G) le_rfl hQ).2
    have upper : Group.nilpotencyClass (G ⧸ center G) ≤ Group.nilpotencyClass G - 1 := by
      refine (of_lower_eq_bot ?_).2
      rw [← lower_of_surjective (QuotientGroup.mk' (center G)) (QuotientGroup.mk'_surjective _),
        Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
      exact last_term_central hc
    omega

/-- The chain `1 ≤ N = M_0 ≤ M_1 ≤ ⋯ ≤ M_c = G` of preimages, preceded by the trivial group. -/
def pullBack {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (S : ℕ → Subgroup (G ⧸ N)) :
    ℕ → Subgroup G
  | 0 => ⊥
  | j + 1 => (S j).comap (QuotientGroup.mk' N)

/-- The preimages of a central series of `G/N`, with one more step from `1` to `N`, form a central
series of `G`. -/
theorem pullBack_centralSeries {G : Type*} [Group G] {N : Subgroup G} [N.Normal]
    (hN : N ≤ center G) {c : ℕ} {S : ℕ → Subgroup (G ⧸ N)} (h : CentralSeries (G ⧸ N) c S) :
    CentralSeries G (c + 1) (pullBack N S) where
  bottom := rfl
  top := by rw [pullBack, h.top, comap_top]
  mono i hi := by
    cases i with
    | zero => exact bot_le
    | succ j => exact comap_mono (h.mono j (by omega))
  central i hi := by
    rw [commutator_le]
    intro x hx g _
    cases i with
    | zero =>
      have hxN : x ∈ N := by
        rw [pullBack, h.bottom, MonoidHom.comap_bot, QuotientGroup.ker_mk'] at hx
        exact hx
      exact mem_bot.2 (commutatorElement_eq_one_iff_mul_comm.2 (mem_center_iff.1 (hN hxN) g).symm)
    | succ j =>
      change QuotientGroup.mk' N ⁅x, g⁆ ∈ S j
      rw [map_commutatorElement]
      exact h.central j (by omega) (commutator_mem_commutator hx (mem_top _))

/-- Certifies `grp.nilpotent.central-quotient-criterion.proof-pull-back-a-central-series`. -/
theorem pull_back_a_central_series : Criterion.{u} :=
  criterion_of_part_one fun G _ N _ hN hQ => by
    obtain ⟨S, hS⟩ := exists_centralSeries (G ⧸ N)
    exact (pullBack_centralSeries hN hS).bound

/-- Certifies `grp.nilpotent.central-quotient-criterion.proof-push-the-lower-series-into-n`. -/
theorem push_the_lower_series_into_N : Criterion.{u} :=
  criterion_of_part_one fun G _ N _ hN hQ => by
    set c := Group.nilpotencyClass (G ⧸ N) with hc
    -- `γ_{c+1}(G)` is trivial modulo `N`
    have into : (⊤ : Subgroup G).lowerCentralSeries c ≤ N := by
      have h := lower_of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) c
      rwa [hc, lowerCentralSeries_nilpotencyClass, Subgroup.map_eq_bot_iff,
        QuotientGroup.ker_mk'] at h
    -- one more commutator kills it
    refine of_lower_eq_bot (n := c + 1) (le_bot_iff.1 ?_)
    calc (⊤ : Subgroup G).lowerCentralSeries (c + 1)
        = ⁅(⊤ : Subgroup G).lowerCentralSeries c, (⊤ : Subgroup G)⁆ := rfl
      _ ≤ ⁅center G, (⊤ : Subgroup G)⁆ := commutator_mono (into.trans hN) le_rfl
      _ ≤ ⊥ := (commutator_center_left (⊤ : Subgroup G)).le

end Arche.Lessons.Nilpotent.CentralQuotientCriterion
