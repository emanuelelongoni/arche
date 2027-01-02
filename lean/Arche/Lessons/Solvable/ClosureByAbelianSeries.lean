import Mathlib.GroupTheory.Solvable
import Arche.Lessons.GroupSeries.InducedSeries

/-!
# Closure of solvability, by abelian series

`grp.solvable.closure-properties`, Proof B: intersect an abelian series with a subgroup, project it,
and splice a series of `G / N` with one of `N`. An abelian series is a subnormal series with abelian
factors.
-/

namespace Arche.Lessons.Solvable.ClosureByAbelianSeries

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Arche.Lessons.GroupSeries.InducedSeries
open Subgroup

universe u v

/-- The group `Q` is abelian. -/
def Ab (Q : Type u) [Group Q] : Prop := ∀ a b : Q, a * b = b * a

/-- `grp.solvable.solvable-group`: a subnormal series with abelian factors. (That the series is
subnormal is part of `FactorsHave`.) -/
def AbSeries {G : Type u} [Group G] (S : Series G) : Prop := S.FactorsHave fun Q _ => Ab Q

/-- `grp.solvable.derived-series`: the least `n` with `G⁽ⁿ⁾ = 1`, for solvable `G`. -/
noncomputable def derivedLength (G : Type u) [Group G] : ℕ :=
  sInf {n | Subgroup.derivedSeries G n = ⊥}

variable {G : Type u} [Group G]

theorem ab_of_iso (Q R : Type u) [Group Q] [Group R] (h : Nonempty (Q ≃* R)) (hQ : Ab Q) : Ab R := by
  obtain ⟨e⟩ := h
  exact fun a b => e.symm.injective (by rw [map_mul, map_mul, hQ])

/-! ### Abelian series and the derived series -/

/-- The derived series descends at least as fast as any abelian series. -/
theorem derivedSeries_le {S : Series G} (hS : AbSeries S) :
    ∀ i, Subgroup.derivedSeries G i ≤ tm S i := by
  intro i
  induction i with
  | zero => rw [tm_zero]; exact le_top
  | succ i ih =>
    rcases lt_or_ge i S.length with hi | hi
    · obtain ⟨_, hab⟩ := factorsHave_iff.1 hS i hi
      rw [Subgroup.derivedSeries_succ, commutator_le]
      intro a ha b hb
      have h := hab (QuotientGroup.mk ⟨b⁻¹, inv_mem (ih hb)⟩) (QuotientGroup.mk ⟨a⁻¹, inv_mem (ih ha)⟩)
      have h' := mem_subgroupOf.1 (QuotientGroup.eq.1 h)
      simpa [commutatorElement_def, mul_assoc] using h'
    · have e : Subgroup.derivedSeries G i = ⊥ := le_bot_iff.1 (ih.trans_eq (tm_of_le S hi))
      rw [Subgroup.derivedSeries_succ, e, commutator_bot_left]
      exact bot_le

/-- (F2): a group with an abelian series of length `n` is solvable, of derived length at most `n`. -/
theorem derivedLength_le {S : Series G} (hS : AbSeries S) :
    Group.IsSolvable G ∧ derivedLength G ≤ S.length := by
  have h : Subgroup.derivedSeries G S.length = ⊥ :=
    le_bot_iff.1 ((derivedSeries_le hS _).trans_eq (tm_length S))
  exact ⟨⟨⟨_, h⟩⟩, Nat.sInf_le (s := {n | Subgroup.derivedSeries G n = ⊥}) h⟩

/-- (F2): the derived series of a solvable group is an abelian series, of length the derived
length. -/
theorem exists_abSeries (h : Group.IsSolvable G) :
    ∃ S : Series G, AbSeries S ∧ S.length = derivedLength G := by
  have hn : Subgroup.derivedSeries G (derivedLength G) = ⊥ :=
    Nat.sInf_mem (s := {n | Subgroup.derivedSeries G n = ⊥}) h.solvable
  refine ⟨mkSeries (derivedLength G) (Subgroup.derivedSeries G)
    (Subgroup.derivedSeries_zero G) hn
    fun i _ => Subgroup.derivedSeries_antitone G i.le_succ, factorsHave_iff.2 fun i hi => ?_, rfl⟩
  replace hi : i < derivedLength G := hi
  rw [tm_mkSeries hi.le, tm_mkSeries hi]
  refine ⟨normal_of_normal inferInstance, ?_⟩
  rintro ⟨a⟩ ⟨b⟩
  refine QuotientGroup.eq.2 (mem_subgroupOf.2 ?_)
  have := commutator_mem_commutator (inv_mem b.2) (inv_mem a.2)
  rw [← Subgroup.derivedSeries_succ] at this
  simpa [commutatorElement_def, mul_assoc] using this

/-- Solvable means: there is an abelian series. -/
theorem solvable_iff : Group.IsSolvable G ↔ ∃ S : Series G, AbSeries S :=
  ⟨fun h => let ⟨S, hS, _⟩ := exists_abSeries h; ⟨S, hS⟩, fun ⟨_, hS⟩ => (derivedLength_le hS).1⟩

/-! ### The three operations on an abelian series -/

/-- Part 1: `Hᵢ / Hᵢ₊₁ ≅ Hᵢ Gᵢ₊₁ / Gᵢ₊₁ ≤ Gᵢ / Gᵢ₊₁`, by the second isomorphism theorem. -/
theorem restrict_ab {S : Series G} (hS : AbSeries S) (H : Subgroup G) : AbSeries (restrict S H) :=
  factorsHave_iff.2 fun i hi => by
    obtain ⟨_, _, _, a, b, ⟨e⟩⟩ :=
      (induced_by_isomorphism_theorems S (isSubnormal_of_factorsHave hS)).subgroup_factor H i hi
    obtain ⟨_, hP⟩ := factorsHave_iff.1 hS i hi
    refine ⟨a, fun x y => e.injective ?_⟩
    rw [map_mul, map_mul]
    exact Subtype.ext (hP _ _)

/-- Part 2: `Gᵢ / Gᵢ₊₁` maps onto `f(Gᵢ) / f(Gᵢ₊₁)`. -/
theorem image_ab {K : Type v} [Group K] {S : Series G} (hS : AbSeries S) (f : G →* K)
    (hf : Function.Surjective f) : AbSeries (image S f hf) :=
  factorsHave_iff.2 fun i hi => by
    obtain ⟨_, hP⟩ := factorsHave_iff.1 hS i hi
    rw [tm_image, tm_image]
    obtain ⟨a, ψ, hψ, _⟩ := image_factor_general f (tm_antitone S i.le_succ)
    refine ⟨a, fun x y => ?_⟩
    obtain ⟨x, rfl⟩ := hψ x
    obtain ⟨y, rfl⟩ := hψ y
    rw [← map_mul, ← map_mul, hP]

/-- `grp.solvable.closure-properties.proof-restrict-project-and-splice-a-series` -/
theorem closure_properties (G : Type u) [Group G] :
    (∀ H : Subgroup G, Group.IsSolvable G →
      Group.IsSolvable H ∧ derivedLength H ≤ derivedLength G) ∧
    ((∀ (K : Type v) [Group K] (f : G →* K), Group.IsSolvable G →
        Group.IsSolvable f.range ∧ derivedLength f.range ≤ derivedLength G) ∧
      ∀ (N : Subgroup G) [N.Normal], Group.IsSolvable G →
        Group.IsSolvable (G ⧸ N) ∧ derivedLength (G ⧸ N) ≤ derivedLength G) ∧
    (∀ (N : Subgroup G) [N.Normal], Group.IsSolvable N → Group.IsSolvable (G ⧸ N) →
      Group.IsSolvable G ∧ derivedLength G ≤ derivedLength N + derivedLength (G ⧸ N)) ∧
    (∀ (N : Subgroup G) [N.Normal],
      (Group.IsSolvable G ↔ Group.IsSolvable N ∧ Group.IsSolvable (G ⧸ N)) ∧
      (Group.IsSolvable G → max (derivedLength N) (derivedLength (G ⧸ N)) ≤ derivedLength G ∧
        derivedLength G ≤ derivedLength N + derivedLength (G ⧸ N))) := by
  have part1 : ∀ H : Subgroup G, Group.IsSolvable G →
      Group.IsSolvable H ∧ derivedLength H ≤ derivedLength G := fun H h => by
    obtain ⟨S, hS, hl⟩ := exists_abSeries h
    exact hl ▸ derivedLength_le (restrict_ab hS H)
  have part2 : ∀ (N : Subgroup G) [N.Normal], Group.IsSolvable G →
      Group.IsSolvable (G ⧸ N) ∧ derivedLength (G ⧸ N) ≤ derivedLength G := fun N _ h => by
    obtain ⟨S, hS, hl⟩ := exists_abSeries h
    exact hl ▸ derivedLength_le (image_ab hS _ (QuotientGroup.mk'_surjective N))
  have part3 : ∀ (N : Subgroup G) [N.Normal], Group.IsSolvable N → Group.IsSolvable (G ⧸ N) →
      Group.IsSolvable G ∧ derivedLength G ≤ derivedLength N + derivedLength (G ⧸ N) :=
    fun N _ hN hQ => by
      obtain ⟨T, hT, hTl⟩ := exists_abSeries hN
      obtain ⟨Q, hQ, hQl⟩ := exists_abSeries hQ
      have h := derivedLength_le (splice_factorsHave ab_of_iso hQ hT)
      rw [← hTl, ← hQl, add_comm]
      exact h
  refine ⟨part1, ⟨fun K _ f h => ?_, part2⟩, part3, fun N _ =>
    ⟨⟨fun h => ⟨(part1 N h).1, (part2 N h).1⟩, fun h => (part3 N h.1 h.2).1⟩, fun h =>
      ⟨max_le (part1 N h).2 (part2 N h).2, (part3 N (part1 N h).1 (part2 N h).1).2⟩⟩⟩
  obtain ⟨S, hS, hl⟩ := exists_abSeries h
  exact hl ▸ derivedLength_le (image_ab hS _ f.rangeRestrict_surjective)

end Arche.Lessons.Solvable.ClosureByAbelianSeries
