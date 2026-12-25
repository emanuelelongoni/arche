import Arche.Lessons.GroupSeries.InducedSeries

/-!
Groups with a subnormal series whose factors lie in a class of groups: subgroups, quotients and
extensions.
-/

namespace Arche.Lessons.GroupSeries.FactorsInAClass

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Arche.Lessons.GroupSeries.InducedSeries

universe u

/-- grp.series.poly-x: a class of groups contains the trivial groups and is closed under
isomorphism. -/
def IsClass (X : ∀ (Q : Type u) [Group Q], Prop) : Prop :=
  (∀ (Q : Type u) [Group Q] [Subsingleton Q], X Q) ∧
    ∀ (Q R : Type u) [Group Q] [Group R], Nonempty (Q ≃* R) → X Q → X R

/-- grp.series.poly-x: closed under subgroups. -/
def SubgroupClosed (X : ∀ (Q : Type u) [Group Q], Prop) : Prop :=
  ∀ (Q : Type u) [Group Q], X Q → ∀ H : Subgroup Q, X H

/-- grp.series.poly-x: closed under quotients. -/
def QuotientClosed (X : ∀ (Q : Type u) [Group Q], Prop) : Prop :=
  ∀ (Q : Type u) [Group Q], X Q → ∀ (N : Subgroup Q) [N.Normal], X (Q ⧸ N)

/-- grp.series.poly-x: closed under extensions. -/
def ExtensionClosed (X : ∀ (Q : Type u) [Group Q], Prop) : Prop :=
  ∀ (G : Type u) [Group G] (N : Subgroup G) [N.Normal], X N → X (G ⧸ N) → X G

/-- grp.series.poly-x: `G` has a subnormal series with all factors in `X`. (That the series is
subnormal is part of `FactorsHave`.) -/
def Poly (X : ∀ (Q : Type u) [Group Q], Prop) (G : Type u) [Group G] : Prop :=
  ∃ S : Series G, S.IsSubnormal ∧ S.FactorsHave X

variable {X : ∀ (Q : Type u) [Group Q], Prop} {G : Type u} [Group G]

/-- Part 1: each factor of the series `H ∩ Gᵢ` is isomorphic to a subgroup of `Gᵢ / Gᵢ₊₁`. -/
theorem poly_subgroup (hX : IsClass X) (hs : SubgroupClosed X) (hG : Poly X G) (H : Subgroup G) :
    Poly X H := by
  obtain ⟨S, hS, hF⟩ := hG
  have c := induced_by_isomorphism_theorems S hS
  refine ⟨restrict S H, (c.subgroup_series H).1, factorsHave_iff.2 fun i hi => ?_⟩
  obtain ⟨_, _, _, a, b, ⟨e⟩⟩ := c.subgroup_factor H i hi
  obtain ⟨_, hP⟩ := factorsHave_iff.1 hF i hi
  exact ⟨a, hX.2 _ _ ⟨e.symm⟩ (hs _ hP _)⟩

/-- Part 2: each factor of the series `GᵢN / N` is isomorphic to a quotient of `Gᵢ / Gᵢ₊₁`. -/
theorem poly_quotient (hX : IsClass X) (hq : QuotientClosed X) (hG : Poly X G) (N : Subgroup G)
    [N.Normal] : Poly X (G ⧸ N) := by
  obtain ⟨S, hS, hF⟩ := hG
  have c := induced_by_isomorphism_theorems S hS
  refine ⟨_, (c.quotient_series N).2.1, factorsHave_iff.2 fun i hi => ?_⟩
  obtain ⟨h1, h2, _, _, b, _, e⟩ := c.quotient_factor N i hi
  obtain ⟨_, hP⟩ := factorsHave_iff.1 hF i hi
  exact factorHas_of_iso hX.2 (factorIso_symm (factorIso_trans h1 h2))
    ⟨b, hX.2 _ _ (e.map MulEquiv.symm) (hq _ hP _)⟩

/-- Part 3: splice. -/
theorem poly_extension (hX : IsClass X) (N : Subgroup G) [N.Normal] (hN : Poly X N)
    (hQ : Poly X (G ⧸ N)) : Poly X G := by
  obtain ⟨T, hT, hTF⟩ := hN
  obtain ⟨Q, hQ, hQF⟩ := hQ
  exact ⟨splice Q T, splice_isSubnormal hQ hT, splice_factorsHave hX.2 hQF hTF⟩

/-- The groups that are poly-`X` form a class: carry the series across an isomorphism. -/
theorem poly_isClass (hX : IsClass X) : IsClass (Poly X) := by
  refine ⟨fun Q _ _ => ⟨trivialSeries Q, fun i => i.elim0, fun i => i.elim0⟩, ?_⟩
  rintro Q R _ _ ⟨e⟩ ⟨S, _, hF⟩
  have h := transport_factorsHave hX.2 hF e
  exact ⟨transport S e, isSubnormal_of_factorsHave h, h⟩

/-- grp.series.series-with-factors-in-a-class.proof-induce-and-splice -/
theorem poly_class (X : ∀ (Q : Type u) [Group Q], Prop) (hX : IsClass X) :
    (SubgroupClosed X → SubgroupClosed (Poly X)) ∧
    (QuotientClosed X → QuotientClosed (Poly X)) ∧
    (IsClass (Poly X) ∧ ExtensionClosed (Poly X)) ∧
    (SubgroupClosed X → QuotientClosed X → ∀ (G : Type u) [Group G] (N : Subgroup G) [N.Normal],
      Poly X G ↔ Poly X N ∧ Poly X (G ⧸ N)) :=
  ⟨fun hs _ _ hG H => poly_subgroup hX hs hG H,
    fun hq _ _ hG N _ => poly_quotient hX hq hG N,
    ⟨poly_isClass hX, fun _ _ N _ hN hQ => poly_extension hX N hN hQ⟩,
    fun hs hq _ _ N _ => ⟨fun hG => ⟨poly_subgroup hX hs hG N, poly_quotient hX hq hG N⟩,
      fun h => poly_extension hX N h.1 h.2⟩⟩

end Arche.Lessons.GroupSeries.FactorsInAClass
