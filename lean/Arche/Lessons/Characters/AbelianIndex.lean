import Mathlib

noncomputable section
namespace Arche.Lessons.Characters.AbelianIndex
open Representation Finset Module
open scoped Classical

open scoped IsMulCommutative
variable {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [IsIrreducible ρ]
  (A : Subgroup G) [IsMulCommutative A]

lemma eigenline : ∃ v : V, v ≠ 0 ∧ ∀ a : A, ∃ t : ℂ, t • v = ρ a v := by
  let σ : Representation ℂ A V := ρ.comp A.subtype
  have : Nontrivial σ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  have : NeZero (Nat.card A : ℂ) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  obtain ⟨S,hS⟩ := IsSemisimpleModule.exists_simple_submodule (MonoidAlgebra ℂ A) σ.asModule
  have : Nontrivial S := IsSimpleModule.nontrivial (MonoidAlgebra ℂ A) S
  obtain ⟨v,hv⟩ := exists_ne (0 : S)
  have : FiniteDimensional ℂ σ.asModule := σ.asModuleEquiv.symm.finiteDimensional
  have : FiniteDimensional ℂ S := Module.Finite.of_injective (S.subtype.restrictScalars ℂ) S.subtype_injective
  have hd := IsSimpleModule.finrank_eq_one_of_isMulCommutative (MonoidAlgebra ℂ A) S ℂ
  refine ⟨v.val,fun h => hv (Subtype.ext h),fun a => ?_⟩
  obtain ⟨t,ht⟩ := (finrank_eq_one_iff_of_ne_zero' v hv).mp hd
    (MonoidAlgebra.single a (1 : ℂ) • v)
  refine ⟨t,?_⟩
  have e : t • v.val = MonoidAlgebra.single a (1 : ℂ) • v.val := congrArg Subtype.val ht
  rw [σ.single_smul, one_smul] at e
  exact e

include ρ in
/-- grp.chars.abelian-index.proof. A transversal translates the eigenline to a spanning family. -/
theorem abelianIndex : finrank ℂ V ≤ A.index := by
  obtain ⟨v,hv,hline⟩ := eigenline ρ A
  let b (q : G ⧸ A) := ρ q.out v
  let S := Submodule.span ℂ (Set.range b)
  have mem (g : G) : ρ g v ∈ S := by
    let q : G ⧸ A := g
    let a : A := ⟨q.out⁻¹*g, QuotientGroup.eq.mp (QuotientGroup.out_eq' q)⟩
    obtain ⟨t,ht⟩ := hline a
    have e : t • b q = ρ g v := by
      unfold b
      rw [← map_smul, ht, ← mul_apply_eq_comp, ← map_mul]
      simp [a]
    exact e ▸ S.smul_mem t (Submodule.subset_span (Set.mem_range_self q))
  have inv (g : G) : S ≤ S.comap (ρ g) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨q,rfl⟩
    change ρ g (ρ q.out v) ∈ S
    rw [← mul_apply_eq_comp, ← map_mul]
    exact mem _
  let T : Subrepresentation ρ := ⟨S,fun g _ h => inv g h⟩
  have full : S = ⊤ := by
    rcases IsSimpleOrder.eq_bot_or_eq_top T.asSubmodule with h | h
    · have hmem : ρ.asModuleEquiv.symm v ∈ T.asSubmodule := by
        change v ∈ S
        simpa using mem 1
      rw [h, Submodule.mem_bot] at hmem
      exact (hv (ρ.asModuleEquiv.symm.map_eq_zero_iff.mp hmem)).elim
    · apply top_unique
      intro x _
      change ρ.asModuleEquiv.symm x ∈ T.asSubmodule
      rw [h]; trivial
  let := Fintype.ofFinite (G ⧸ A)
  have bound : finrank ℂ S ≤ Fintype.card (G ⧸ A) := finrank_range_le_card b
  rw [full, finrank_top] at bound
  simpa [Subgroup.index_eq_card, Nat.card_eq_fintype_card] using bound
