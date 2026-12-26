import Arche.Lessons.GroupSeries.SimplePowers
import Arche.Lessons.GroupSeries.UnrefinableSeries
import Arche.Lessons.Solvable.ClosureByAbelianSeries
import Arche.Lessons.Solvable.SimpleSolvable

/-!
# Non-abelian simple sections

`grp.solvable.nonsolvable-section-criterion`: a solvable group has no non-abelian simple section, and
a finite group is solvable if and only if its composition factors have prime order.
-/

namespace Arche.Lessons.Solvable.NonabelianSimpleSections

open Subgroup Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Arche.Lessons.Solvable.ClosureByAbelianSeries Arche.Lessons.Solvable.SimpleSolvable

universe u

variable {G : Type u} [Group G]

/-- A simple solvable group is abelian: its derived subgroup is normal and not everything. -/
theorem ab_of_simple_solvable {S : Type u} [Group S] (hs : IsSimpleGroup S)
    (h : Group.IsSolvable S) : Ab S :=
  not_not.1 fun hn => not_isSolvable_of_perfect (perfect_of_not_commute hn) h

/-- Part (a): solvability passes to `H`, and then to `H / K`. -/
theorem not_solvable_of_section {H K : Subgroup G}
    (h : FactorHas (fun Q _ => IsSimpleGroup Q ∧ ¬ Ab Q) H K) : ¬ Group.IsSolvable G := by
  intro hG
  obtain ⟨hn, hs, hab⟩ := h
  have hH : Group.IsSolvable H := ((closure_properties.{u, u} G).1 H hG).1
  have hQ : Group.IsSolvable (Factor H K) := ((closure_properties.{u, u} H).2.1.2 _ hH).1
  exact hab (ab_of_simple_solvable hs hQ)

/-- In a solvable group, finite or not, each factor of a composition series is abelian and simple,
hence of prime order. -/
theorem factors_of_solvable (hG : Group.IsSolvable G) {S : Series G} (hS : S.IsComposition) :
    (S.FactorsHave fun Q _ => Ab Q) ∧ S.FactorsHave fun Q _ => (Nat.card Q).Prime := by
  have h : ∀ i : Fin S.length, FactorHas (fun Q _ => IsSimpleGroup Q ∧ Ab Q)
      (S.term i.castSucc) (S.term i.succ) := fun i => by
    obtain ⟨hn, hs⟩ := hS i
    exact ⟨hn, hs, not_not.1 fun hab => not_solvable_of_section ⟨hn, hs, hab⟩ hG⟩
  exact ⟨fun i => let ⟨hn, _, hab⟩ := h i; ⟨hn, hab⟩,
    fun i => let ⟨hn, _, hab⟩ := h i; ⟨hn, (prime_order_of_commute hab).2⟩⟩

/-- Factors of prime order are cyclic, so the series is an abelian series. -/
theorem ab_of_prime {S : Series G} (hS : S.FactorsHave fun Q _ => (Nat.card Q).Prime) :
    S.FactorsHave fun Q _ => Ab Q := fun i => by
  obtain ⟨hn, hp⟩ := hS i
  have : Fact (Nat.card (Factor (S.term i.castSucc) (S.term i.succ))).Prime := ⟨hp⟩
  exact ⟨hn, (isCyclic_of_prime_card rfl).commGroup.mul_comm⟩

/-- By the theorem of Jordan and Hölder the condition does not depend on the series. -/
theorem prime_transfer {S T : Series G} (hS : S.IsComposition) (hT : T.IsComposition)
    (h : S.FactorsHave fun Q _ => (Nat.card Q).Prime) :
    T.FactorsHave fun Q _ => (Nat.card Q).Prime := by
  obtain ⟨σ, hσ⟩ := Arche.Lessons.GroupSeries.SimplePowers.jordan_holder hT hS
  intro i
  obtain ⟨hn, hn', ⟨e⟩⟩ := hσ i
  obtain ⟨_, hp⟩ := h (σ i)
  exact ⟨hn, (Nat.card_congr e.toEquiv).symm.subst (motive := Nat.Prime) hp⟩

/-- `grp.solvable.nonsolvable-section-criterion.proof-simple-sections`: part (a) for an arbitrary
group; part (b) for a finite group, with one composition series, with every composition series, and
with "no composition factor is non-abelian". -/
theorem simple_sections (G : Type u) [Group G] :
    (∀ H K : Subgroup G, FactorHas (fun Q _ => IsSimpleGroup Q ∧ ¬ ∀ a b : Q, a * b = b * a) H K →
      ¬ Group.IsSolvable G) ∧
    (Finite G →
      (Group.IsSolvable G ↔ ∃ S : Series G, S.IsComposition ∧
        S.FactorsHave fun Q _ => (Nat.card Q).Prime) ∧
      (Group.IsSolvable G ↔ ∀ S : Series G, S.IsComposition →
        S.FactorsHave fun Q _ => (Nat.card Q).Prime) ∧
      (Group.IsSolvable G ↔ ∃ S : Series G, S.IsComposition ∧
        ∀ i : Fin S.length, ¬ FactorHas (fun Q _ => ¬ ∀ a b : Q, a * b = b * a)
          (S.term i.castSucc) (S.term i.succ)) ∧
      (Group.IsSolvable G ↔ ∀ S : Series G, S.IsComposition →
        ∀ i : Fin S.length, ¬ FactorHas (fun Q _ => ¬ ∀ a b : Q, a * b = b * a)
          (S.term i.castSucc) (S.term i.succ))) := by
  refine ⟨fun H K h => not_solvable_of_section h, fun _ => ?_⟩
  obtain ⟨S₀, h₀⟩ := Arche.Lessons.GroupSeries.UnrefinableSeries.exists_composition_by_descent G
  -- the converse direction, from one abelian series
  have back : ∀ {S : Series G}, S.IsComposition →
      (S.FactorsHave fun Q _ => (Nat.card Q).Prime) → Group.IsSolvable G :=
    fun _ h => solvable_iff.2 ⟨_, ab_of_prime h⟩
  -- a composition factor that is not non-abelian is abelian and simple, so of prime order
  have conv : ∀ {S : Series G}, S.IsComposition →
      (∀ i : Fin S.length, ¬ FactorHas (fun Q _ => ¬ ∀ a b : Q, a * b = b * a)
        (S.term i.castSucc) (S.term i.succ)) → S.FactorsHave fun Q _ => (Nat.card Q).Prime :=
    fun hS h i =>
      let ⟨hn, _⟩ := hS i
      ⟨hn, (prime_order_of_commute (not_not.1 fun hab => h i ⟨hn, hab⟩)).2⟩
  have forth : Group.IsSolvable G → ∀ S : Series G, S.IsComposition →
      ∀ i : Fin S.length, ¬ FactorHas (fun Q _ => ¬ ∀ a b : Q, a * b = b * a)
        (S.term i.castSucc) (S.term i.succ) := fun hG S hS i ⟨_, hab⟩ =>
    let ⟨_, h⟩ := (factors_of_solvable hG hS).1 i
    hab h
  have first : Group.IsSolvable G ↔ ∃ S : Series G, S.IsComposition ∧
      S.FactorsHave fun Q _ => (Nat.card Q).Prime :=
    ⟨fun hG => ⟨S₀, h₀, (factors_of_solvable hG h₀).2⟩, fun ⟨_, hS, h⟩ => back hS h⟩
  refine ⟨first, first.trans ⟨fun ⟨_, hS, h⟩ _ hT => prime_transfer hS hT h,
    fun h => ⟨S₀, h₀, h S₀ h₀⟩⟩, ?_, ?_⟩
  · exact ⟨fun hG => ⟨S₀, h₀, forth hG S₀ h₀⟩, fun ⟨_, hS, h⟩ => back hS (conv hS h)⟩
  · exact ⟨forth, fun h => back h₀ (conv h₀ (h S₀ h₀))⟩

end Arche.Lessons.Solvable.NonabelianSimpleSections
