import Mathlib
import Arche.Lessons.Astra.ClassificationSimpleGroupsUpTo1.Filters

namespace Arche.Lessons.Astra.ClassificationSimpleGroupsUpTo1.OneTwenty
open Equiv Equiv.Perm

abbrev A := alternatingGroup (Fin 6)

lemma card : Nat.card A = 360 := by
  rw [nat_card_alternatingGroup,Nat.card_fin]
  rfl

lemma five (σ : Perm (Fin 6)) : orderOf σ = 5 ↔ σ.cycleType = {5} := by
  constructor
  · intro h
    have hc := isCycle_of_prime_order' (σ := σ) (by rw [h]; decide) (by rw [h]; decide)
    rw [hc.cycleType, ← hc.orderOf, h]
  · intro h
    rw [← lcm_cycleType,h]
    simp

lemma fixes (K : Subgroup A) (i : K.index = 3) (g : A) (o : orderOf g = 5) : g ∈ K := by
  let θ := MulAction.toPermHom A (A ⧸ K)
  have a : orderOf (θ g) ∣ 5 := (orderOf_map_dvd θ g).trans (o ▸ dvd_refl _)
  have b := orderOf_dvd_natCard (θ g)
  rw [Nat.card_perm,show Nat.card (A ⧸ K) = 3 from i] at b
  have trivial : θ g = 1 := orderOf_eq_one_iff.mp
    (Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 5 (Nat.factorial 3)) a b)
  have e : ((g * 1 : A) : A ⧸ K) = ((1 : A) : A ⧸ K) :=
    Equiv.congr_fun trivial ((1 : A) : A ⧸ K)
  simpa using QuotientGroup.eq.mp e.symm

lemma too_many (K : Subgroup A) (i : K.index = 3) : 144 ≤ Nat.card K := by
  let S := ({σ | σ.cycleType = {5}} : Finset (Perm (Fin 6)))
  have count : S.card = 144 := by
    exact (card_of_cycleType_singleton (α := Fin 6) (n := 5) (by decide) (by decide)).trans
      (by decide)
  have ct (σ : S) : σ.val.cycleType = {5} := (Finset.mem_filter.mp σ.property).2
  have even (σ : S) : σ.val ∈ A := by
    rw [mem_alternatingGroup, sign_of_cycleType, ct]
    decide
  let f : S → K := fun σ => ⟨⟨σ.val,even σ⟩, fixes K i _ (by
    rw [← Subgroup.orderOf_coe]
    exact (five _).mpr (ct σ))⟩
  have inj : Function.Injective f := fun _ _ e =>
    Subtype.ext (congrArg (fun x : K => x.val.val) e)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe,count] using Nat.card_le_card_of_injective f inj

open Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared

variable {G : Type*} [Group G] [Finite G]

lemma subgroup [IsSimpleGroup G] (h : Nat.card G = 120) :
    ∃ K : Subgroup A, K.index = 3 ∧ Nat.card K = 120 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 5 G := default
  have large : 2 < Nat.card G := by omega
  have more := (Filters.sylow large (by rw [h]; decide) 5 (by rw [h]; decide)).1
  have cP : Nat.card P = 5 := sylowCard (n := 1) (m := 24) h (by decide) P
  have idx : (P : Subgroup G).index = 24 := by
    have e := (P : Subgroup G).index_mul_card
    rw [cP,h] at e
    omega
  have dv := P.card_dvd_index
  rw [idx] at dv
  have mod5 := (allowed (p := 5) (G := G)).2
  have six : Nat.card (Sylow 5 G) = 6 := by
    have le := Nat.le_of_dvd (by decide) dv
    interval_cases Nat.card (Sylow 5 G) <;> omega
  obtain ⟨f,hf⟩ := Filters.embed large (Subgroup.normalizer (P : Set G)) 6
    (P.card_eq_index_normalizer.symm.trans six) (by decide)
  have size : Nat.card f.range = 120 :=
    (Nat.card_congr (MonoidHom.ofInjective hf).toEquiv).symm.trans h
  refine ⟨f.range,?_,size⟩
  have e := f.range.index_mul_card
  rw [size,card] at e
  omega

open Arche.Lessons.Catalogue.Sylow.SimpleInAlternating

theorem index_three (h : Nat.card G = 120) : ¬ IsSimpleGroup G := by
  intro simple
  obtain ⟨K,i,_⟩ := subgroup h
  have : IsSimpleGroup A := alternatingGroup.isSimpleGroup (by simp)
  have bound := Nat.card_le_card_of_injective _ (faithful (moves_cosets K (by omega)))
  rw [Nat.card_perm,show Nat.card (A ⧸ K) = 3 from i,card] at bound
  exact absurd bound (by decide)

theorem cycles (h : Nat.card G = 120) : ¬ IsSimpleGroup G := by
  intro simple
  obtain ⟨K,i,c⟩ := subgroup h
  have := too_many K i
  omega

end Arche.Lessons.Astra.ClassificationSimpleGroupsUpTo1.OneTwenty
