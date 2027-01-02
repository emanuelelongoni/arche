import Arche.Lessons.Solvable.DerivedFunctoriality

namespace Arche.Lessons.Astra.SolvableDerivedSeries1.Length

open Subgroup Arche.Lessons.Solvable.DerivedFunctoriality
open scoped commutatorElement

variable {G : Type*} [Group G] {n : ℕ} {s : ℕ → Subgroup G}

/-- Only indices from 0 through n are part of the series. -/
def AbelianSeries (s : ℕ → Subgroup G) (n : ℕ) : Prop :=
  s 0 = ⊤ ∧ s n = ⊥ ∧
    ∀ i < n, s (i + 1) ≤ s i ∧ ∃ _ : ((s (i + 1)).subgroupOf (s i)).Normal,
      ∀ x y : s i ⧸ (s (i + 1)).subgroupOf (s i), x * y = y * x

/-- All terms are normal in G. The quotient groups in the last clause
use the restrictions of this ambient normality. -/
def NormalSeries (s : ℕ → Subgroup G) (n : ℕ) : Prop :=
  s 0 = ⊤ ∧ s n = ⊥ ∧ (∀ i ≤ n, (s i).Normal) ∧
    ∀ i < n, s (i + 1) ≤ s i ∧ ∀ _ : (s (i + 1)).Normal,
      ∀ x y : s i ⧸ (s (i + 1)).subgroupOf (s i), x * y = y * x

lemma derived_normal (h : Subgroup.derivedSeries G n = ⊥) : NormalSeries (Subgroup.derivedSeries G) n := by
  refine ⟨rfl,h,fun i _ => (derived_series_fully_invariant G i).2.2.2,fun i _ => ⟨?_,?_⟩⟩
  · rw [derivedSeries_succ_eq]
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  intro hn x y
  let A := Subgroup.derivedSeries G i
  let B := Subgroup.derivedSeries G (i+1)
  let π := QuotientGroup.mk' (B.subgroupOf A)
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (B.subgroupOf A) x
  obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective (B.subgroupOf A) y
  change π a * π b = π b * π a
  rw [← commutatorElement_eq_one_iff_mul_comm,← map_commutatorElement]
  apply (QuotientGroup.eq_one_iff _).mpr
  apply mem_subgroupOf.mpr
  change (⁅a,b⁆ : A).val ∈ Subgroup.derivedSeries G (i+1)
  rw [derivedSeries_succ_eq]
  exact ⟨⁅a,b⁆,Subgroup.commutator_mem_commutator (mem_top _) (mem_top _),rfl⟩

lemma normal_abelian (h : NormalSeries s n) : AbelianSeries s n := by
  refine ⟨h.1,h.2.1,fun i hi => ?_⟩
  have hn := h.2.2.1 (i+1) hi
  obtain ⟨le,ab⟩ := h.2.2.2 i hi
  exact ⟨le,inferInstance,ab hn⟩

lemma abelian_terminates (h : AbelianSeries s n) : Subgroup.derivedSeries G n = ⊥ := by
  have le := derived_series_descends_fastest G n s h.1 h.2.2 n le_rfl
  exact le_bot_iff.mp (le.trans_eq h.2.1)

theorem length (G : Type*) [Group G] :
    ((∃ n, Subgroup.derivedSeries G n = ⊥) ↔ ∃ n s, AbelianSeries (G := G) s n) ∧
    ((∃ n s, AbelianSeries (G := G) s n) ↔ ∃ n s, NormalSeries (G := G) s n) ∧
    ((∃ n, Subgroup.derivedSeries G n = ⊥) →
      ∃ d, IsLeast {n | Subgroup.derivedSeries G n = ⊥} d ∧
        IsLeast {n | ∃ s, AbelianSeries (G := G) s n} d ∧
        IsLeast {n | ∃ s, NormalSeries (G := G) s n} d ∧
        NormalSeries (Subgroup.derivedSeries G) d) := by
  classical
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · rintro ⟨n,h⟩
    exact ⟨n,_,normal_abelian (derived_normal h)⟩
  · rintro ⟨n,s,h⟩
    exact ⟨n,abelian_terminates h⟩
  · rintro ⟨n,s,h⟩
    exact ⟨n,_,derived_normal (abelian_terminates h)⟩
  · rintro ⟨n,s,h⟩
    exact ⟨n,s,normal_abelian h⟩
  intro h
  have stop := Nat.find_spec h
  have series := derived_normal stop
  refine ⟨Nat.find h,⟨stop,fun n hn => Nat.find_min' h hn⟩,
    ⟨⟨_,normal_abelian series⟩,?_⟩,⟨⟨_,series⟩,?_⟩,series⟩
  · rintro n ⟨s,hs⟩
    exact Nat.find_min' h (abelian_terminates hs)
  · rintro n ⟨s,hs⟩
    exact Nat.find_min' h (abelian_terminates (normal_abelian hs))

end Arche.Lessons.Astra.SolvableDerivedSeries1.Length
