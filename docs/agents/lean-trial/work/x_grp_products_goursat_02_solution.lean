import Mathlib

namespace Trial

open Equiv Equiv.Perm Subgroup

abbrev S3 := Perm (Fin 3)
abbrev C2 := Multiplicative (ZMod 2)

def σ : S3 := c[0, 1, 2]
def aC : C2 := Multiplicative.ofAdd 1
def xGen : S3 × C2 := (σ, 1)
def yGen : S3 × C2 := (1, aC)
def gGen : S3 × C2 := (σ, aC)
def M : Subgroup (S3 × C2) := closure {xGen, yGen}

lemma isThreeCycle_σ : IsThreeCycle σ := by decide

lemma σ_mem_A3 : σ ∈ alternatingGroup (Fin 3) :=
  IsThreeCycle.mem_alternatingGroup isThreeCycle_σ

lemma σ_pow_two_mem_A3 : σ ^ 2 ∈ alternatingGroup (Fin 3) :=
  (alternatingGroup (Fin 3)).pow_mem σ_mem_A3 _

lemma one_mem_A3 : (1 : S3) ∈ alternatingGroup (Fin 3) := one_mem _

lemma orderOf_σ : orderOf σ = 3 := isThreeCycle_σ.orderOf

lemma orderOf_aC : orderOf aC = 2 := by decide

lemma A3_eq_zpowers : alternatingGroup (Fin 3) = zpowers σ := by
  apply le_antisymm
  · -- A3 has order 3 and ⟨σ⟩ has order 3, and ⟨σ⟩ ≤ A3
    have hle : zpowers σ ≤ alternatingGroup (Fin 3) :=
      zpowers_le.2 σ_mem_A3
    have hcard : Nat.card (zpowers σ) = Nat.card (alternatingGroup (Fin 3)) := by
      rw [Nat.card_zpowers, orderOf_σ, nat_card_alternatingGroup, Nat.card_eq_fintype_card,
        Fintype.card_fin]
      norm_num
    exact (Subgroup.eq_iff_card.2 ⟨hle, hcard.symm⟩).ge |>.le  -- wait, messy
    -- simpler: card A3 = 3, ⟨σ⟩ ≤ A3 and card ⟨σ⟩ = 3
    have : zpowers σ = alternatingGroup (Fin 3) :=
      eq_of_le_of_card_eq hle (by
        rw [Nat.card_zpowers, orderOf_σ, nat_card_alternatingGroup, Nat.card_eq_fintype_card,
          Fintype.card_fin]
        norm_num)
    exact this.ge
  · exact zpowers_le.2 σ_mem_A3

lemma card_A3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
  rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
  norm_num

lemma card_C2 : Nat.card C2 = 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

lemma card_prod_A3_C2 :
    Nat.card ((alternatingGroup (Fin 3)).prod (⊤ : Subgroup C2)) = 6 := by
  rw [Nat.card_congr (((alternatingGroup (Fin 3)).prodEquiv (⊤ : Subgroup C2)).toEquiv),
    Nat.card_prod, card_A3, Nat.card_top, card_C2]

lemma xGen_mem_prod : xGen ∈ (alternatingGroup (Fin 3)).prod (⊤ : Subgroup C2) := by
  simp [xGen, mem_prod, σ_mem_A3]

lemma yGen_mem_prod : yGen ∈ (alternatingGroup (Fin 3)).prod (⊤ : Subgroup C2) := by
  simp [yGen, mem_prod, one_mem]

lemma M_le_prod : M ≤ (alternatingGroup (Fin 3)).prod (⊤ : Subgroup C2) := by
  unfold M
  exact closure_le.2 <| by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact xGen_mem_prod
    · exact yGen_mem_prod

lemma xGen_mem : xGen ∈ M := subset_closure (by simp [xGen])
lemma yGen_mem : yGen ∈ M := subset_closure (by simp)

lemma gGen_mem : gGen ∈ M := by
  have : gGen = xGen * yGen := by simp [gGen, xGen, yGen]
  rw [this]
  exact mul_mem xGen_mem yGen_mem

lemma xGen_pow (i : ℕ) : xGen ^ i = (σ ^ i, (1 : C2)) := by
  simp [xGen]

lemma listed_subset_M :
    ({1, (σ, (1 : C2)), (σ ^ 2, 1), (1, aC), (σ, aC), (σ ^ 2, aC)} : Set (S3 × C2)) ⊆ M := by
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_mem M
  · exact xGen_mem
  · have : (σ ^ 2, (1 : C2)) = xGen ^ 2 := by simp [xGen]
    rw [this]
    exact pow_mem xGen_mem 2
  · exact yGen_mem
  · exact gGen_mem
  · have : (σ ^ 2, aC) = xGen ^ 2 * yGen := by simp [xGen, yGen]
    rw [this]
    exact mul_mem (pow_mem xGen_mem 2) yGen_mem

lemma listed_eq_prod_carrier :
    ({1, (σ, (1 : C2)), (σ ^ 2, 1), (1, aC), (σ, aC), (σ ^ 2, aC)} : Set (S3 × C2)) =
      ((alternatingGroup (Fin 3)).prod (⊤ : Subgroup C2) : Set (S3 × C2)) := by
  apply Set.eq_of_subset_of_ncard_le
  · intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact xGen_mem_prod
    · simp [mem_prod, σ_pow_two_mem_A3]
    · exact yGen_mem_prod
    · simp [mem_prod, σ_mem_A3]
    · simp [mem_prod, σ_pow_two_mem_A3]
  · -- ncard of the product is 6, listed has 6
    have hfin : ((alternatingGroup (Fin 3)).prod (⊤ : Subgroup C2) : Set (S3 × C2)).Finite :=
      (inferInstance : Finite _).finite
    rw [Set.ncard_eq_toFinset_card, Set.ncard_eq_toFinset_card]
    -- product card
    have : Nat.card ((alternatingGroup (Fin 3)).prod (⊤ : Subgroup C2)) = 6 := card_prod_A3_C2
    -- convert
    simp only [Nat.card_eq_fintype_card] at this
    -- decide the listed finset has 6 elements
    have h6 : ({1, (σ, (1 : C2)), (σ ^ 2, 1), (1, aC), (σ, aC), (σ ^ 2, aC)} : Finset (S3 × C2)).card = 6 :=
      by decide
    -- relate set toFinset to this finset
    change (listedSet.toFinset).card ≤ _ 
    sorry

end Trial
