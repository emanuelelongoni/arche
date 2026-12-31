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
def P : Subgroup (S3 × C2) := (alternatingGroup (Fin 3)).prod (⊤ : Subgroup C2)

lemma σ_apply : σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0 := by decide

lemma isThreeCycle_σ : IsThreeCycle σ := by
  rw [← card_supportFinset_eq_three_iff]
  have hs : σ.supportFinset = {0, 1, 2} := by
    ext i
    simp only [mem_supportFinset_iff, Finset.mem_insert, Finset.mem_singleton]
    fin_cases i <;> simp [σ_apply]
  rw [hs]
  decide

lemma σ_mem_A3 : σ ∈ alternatingGroup (Fin 3) :=
  IsThreeCycle.mem_alternatingGroup isThreeCycle_σ

lemma orderOf_σ : orderOf σ = 3 := isThreeCycle_σ.orderOf

lemma aC_sq : aC ^ 2 = 1 := by
  apply (Equiv.injective Multiplicative.toAdd)
  simp [aC, pow_two]
  decide

lemma aC_ne_one : aC ≠ (1 : C2) := by
  intro h
  have := congrArg Multiplicative.toAdd h
  simp [aC] at this

lemma orderOf_aC : orderOf aC = 2 := orderOf_eq_prime aC_sq aC_ne_one

lemma σ_ne_one : σ ≠ (1 : S3) := isThreeCycle_σ.ne_one

lemma σ_ne_sq : σ ≠ σ ^ 2 := by
  intro h
  have h1 : σ⁻¹ * σ = σ⁻¹ * σ ^ 2 := congrArg (fun z => σ⁻¹ * z) h
  simp [pow_two] at h1
  exact σ_ne_one h1.symm

lemma σ_sq_ne_one : σ ^ 2 ≠ (1 : S3) := by
  intro h
  have hdvd : orderOf σ ∣ 2 := orderOf_dvd_of_pow_eq_one h
  rw [orderOf_σ] at hdvd
  omega

lemma card_A3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
  rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
  norm_num

lemma card_C2 : Nat.card C2 = 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

lemma card_P : Nat.card P = 6 := by
  unfold P
  rw [Nat.card_congr ((alternatingGroup (Fin 3)).prodEquiv (⊤ : Subgroup C2)).toEquiv,
    Nat.card_prod, card_A3, card_top, card_C2]

lemma xGen_mem_P : xGen ∈ P := ⟨σ_mem_A3, trivial⟩
lemma yGen_mem_P : yGen ∈ P := ⟨one_mem _, trivial⟩

lemma M_le_P : M ≤ P := by
  rw [M, closure_le]
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl
  · exact xGen_mem_P
  · exact yGen_mem_P

lemma xGen_mem_M : xGen ∈ M := subset_closure (Set.mem_insert _ _)
lemma yGen_mem_M : yGen ∈ M :=
  subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))

lemma listed_mem_M :
    (1 : S3 × C2) ∈ M ∧
    (σ, (1 : C2)) ∈ M ∧
    (σ ^ 2, (1 : C2)) ∈ M ∧
    ((1 : S3), aC) ∈ M ∧
    (σ, aC) ∈ M ∧
    (σ ^ 2, aC) ∈ M := by
  refine ⟨one_mem M, xGen_mem_M, ?_, yGen_mem_M, ?_, ?_⟩
  · have h : (σ ^ 2, (1 : C2)) = xGen ^ 2 := by simp [xGen]
    rw [h]; exact pow_mem xGen_mem_M 2
  · have h : (σ, aC) = xGen * yGen := by simp [xGen, yGen]
    rw [h]; exact mul_mem xGen_mem_M yGen_mem_M
  · have h : (σ ^ 2, aC) = xGen ^ 2 * yGen := by simp [xGen, yGen]
    rw [h]; exact mul_mem (pow_mem xGen_mem_M 2) yGen_mem_M

def listed : Fin 6 → S3 × C2 :=
  ![1, (σ, (1 : C2)), (σ ^ 2, 1), (1, aC), (σ, aC), (σ ^ 2, aC)]

lemma listed_mem (i : Fin 6) : listed i ∈ M := by
  fin_cases i
  · exact listed_mem_M.1
  · exact listed_mem_M.2.1
  · exact listed_mem_M.2.2.1
  · exact listed_mem_M.2.2.2.1
  · exact listed_mem_M.2.2.2.2.1
  · exact listed_mem_M.2.2.2.2.2

set_option linter.unusedTactic false in
lemma listed_inj : Function.Injective listed := by
  intro i j hij
  have hf := congrArg Prod.fst hij
  have hs := congrArg Prod.snd hij
  fin_cases i <;> fin_cases j
  all_goals (try rfl)
  all_goals (simp [listed] at hf hs)
  all_goals
    try exact (σ_ne_one hf).elim
    try exact (σ_ne_one hf.symm).elim
    try exact (σ_ne_sq hf).elim
    try exact (σ_ne_sq hf.symm).elim
    try exact (σ_sq_ne_one hf).elim
    try exact (σ_sq_ne_one hf.symm).elim
    try exact (aC_ne_one hs).elim
    try exact (aC_ne_one hs.symm).elim

lemma six_le_card_M : 6 ≤ Nat.card M := by
  have : Finite M := inferInstance
  simpa using
    Nat.card_le_card_of_injective (fun i : Fin 6 => (⟨listed i, listed_mem i⟩ : M))
      (fun i j h => listed_inj (Subtype.ext_iff.mp h))

lemma card_M_le_card_P : Nat.card M ≤ Nat.card P :=
  Nat.card_le_card_of_injective (inclusion M_le_P) (inclusion_injective M_le_P)

lemma card_M : Nat.card M = 6 := by
  have h1 := six_le_card_M
  have h2 := card_M_le_card_P
  have h3 := card_P
  omega

lemma M_eq_P : M = P :=
  eq_of_le_of_card_ge M_le_P (by rw [card_P, card_M])

lemma orderOf_gGen : orderOf gGen = 6 := by
  unfold gGen
  rw [Prod.orderOf_mk, orderOf_σ, orderOf_aC]
  decide

lemma gGen_mem_M : gGen ∈ M := by
  have h : gGen = xGen * yGen := by simp [gGen, xGen, yGen]
  rw [h]; exact mul_mem xGen_mem_M yGen_mem_M

lemma M_eq_zpowers : M = zpowers gGen := by
  have hle : zpowers gGen ≤ M := zpowers_le.2 gGen_mem_M
  have hcard : Nat.card M ≤ Nat.card (zpowers gGen) := by
    rw [Nat.card_zpowers, orderOf_gGen, card_M]
  exact (eq_of_le_of_card_ge hle hcard).symm

lemma isCyclic_M : IsCyclic M :=
  isCyclic_of_orderOf_eq_card (⟨gGen, gGen_mem_M⟩ : M)
    (by simp [orderOf_mk, orderOf_gGen, card_M])

lemma commute_gens : Commute xGen yGen := by
  simp [xGen, yGen, Commute, SemiconjBy]

lemma A3_carrier : (alternatingGroup (Fin 3) : Set S3) = {1, σ, σ ^ 2} := by
  have hle : zpowers σ ≤ alternatingGroup (Fin 3) := zpowers_le.2 σ_mem_A3
  have heq : zpowers σ = alternatingGroup (Fin 3) :=
    eq_of_le_of_card_ge hle (by rw [Nat.card_zpowers, orderOf_σ, card_A3])
  rw [← heq]
  ext x
  constructor
  · intro hx
    rw [SetLike.mem_coe, mem_zpowers_iff_mem_range_orderOf] at hx
    simp only [orderOf_σ, Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    interval_cases k <;> simp
  · intro hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact one_mem _
    · exact mem_zpowers _
    · exact pow_mem (mem_zpowers σ) 2

lemma C2_eq (t : C2) : t = 1 ∨ t = aC := by
  have hval := ZMod.val_lt (Multiplicative.toAdd t)
  interval_cases hv : (Multiplicative.toAdd t).val
  · left
    apply Equiv.injective Multiplicative.toAdd
    exact (ZMod.val_eq_zero _).mp hv
  · right
    apply Equiv.injective Multiplicative.toAdd
    have : Multiplicative.toAdd t = 1 := by
      rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd t), hv]
      simp
    simpa [aC] using this

lemma P_carrier :
    (P : Set (S3 × C2)) =
      {1, (σ, (1 : C2)), (σ ^ 2, 1), (1, aC), (σ, aC), (σ ^ 2, aC)} := by
  unfold P
  ext z
  constructor
  · intro hz
    rcases z with ⟨c, t⟩
    have hc : c ∈ ({1, σ, σ ^ 2} : Set S3) := by
      simpa [A3_carrier] using hz.1
    have ht := C2_eq t
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl <;> rcases ht with rfl | rfl <;> simp
  · intro hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact ⟨σ_mem_A3, trivial⟩
    · exact ⟨pow_mem σ_mem_A3 2, trivial⟩
    · exact ⟨one_mem _, trivial⟩
    · exact ⟨σ_mem_A3, trivial⟩
    · exact ⟨pow_mem σ_mem_A3 2, trivial⟩

theorem main :
    ((M : Set (S3 × C2)) =
        {1, (σ, (1 : C2)), (σ ^ 2, 1), (1, aC), (σ, aC), (σ ^ 2, aC)}) ∧
    M = (alternatingGroup (Fin 3)).prod (⊤ : Subgroup C2) ∧
    Commute xGen yGen ∧
    xGen ^ 3 = 1 ∧
    yGen ^ 2 = 1 ∧
    (∀ i j : ℕ, xGen ^ i * yGen ^ j = (σ ^ i, aC ^ j)) ∧
    M = zpowers gGen ∧
    orderOf gGen = 6 ∧
    IsCyclic M ∧
    Nat.card M = 6 := by
  refine ⟨?_, M_eq_P, commute_gens, ?_, ?_, ?_, M_eq_zpowers, orderOf_gGen, isCyclic_M, card_M⟩
  · rw [M_eq_P, P_carrier]
  · have h : σ ^ 3 = 1 := by simpa [orderOf_σ] using pow_orderOf_eq_one σ
    simp [xGen, h]
  · simp [yGen, aC_sq]
  · intro i j
    simp [xGen, yGen]

end Trial
