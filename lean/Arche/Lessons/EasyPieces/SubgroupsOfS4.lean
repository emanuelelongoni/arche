import Mathlib

/-! Certificate of `grp.abelian.eg-s4-is-clt`. Written by DeepSeek V4.1 Flash, read against the text by two Opus 5.6 readers. -/

open Equiv Equiv.Perm

namespace Arche.Lessons.EasyPieces.SubgroupsOfS4

abbrev S4 := Equiv.Perm (Fin 4)

def IsCLT (G : Type*) [Group G] : Prop :=
  ∀ d : ℕ, 0 < d → d ∣ Nat.card G → ∃ H : Subgroup G, Nat.card H = d

def rho : S4 := c[0, 1, 2, 3]
def tau : S4 := Equiv.swap (0 : Fin 4) 2

lemma s4_fcard : Fintype.card S4 = 24 := by
  rw [Fintype.card_perm]
  norm_num

lemma s4_card : Nat.card S4 = 24 := by
  rw [Nat.card_eq_fintype_card]
  exact s4_fcard

lemma h1_card : Nat.card (⊥ : Subgroup S4) = 1 := by
  simp

lemma swap_order : orderOf (Equiv.swap (0 : Fin 4) 1) = 2 := by
  apply Equiv.Perm.IsSwap.orderOf
  rw [Equiv.Perm.swap_isSwap_iff]
  decide

lemma h2_card : Nat.card (Subgroup.zpowers (Equiv.swap (0 : Fin 4) 1)) = 2 := by
  rw [Nat.card_zpowers]
  exact swap_order

lemma c3_isCycle : (c[0, 1, 2] : S4).IsCycle := by
  change (List.formPerm ([0, 1, 2] : List (Fin 4))).IsCycle
  exact List.isCycle_formPerm (by decide) (by decide)

lemma c3_support : (c[0, 1, 2] : S4).supportFinset = {0, 1, 2} := by
  change (List.formPerm ([0, 1, 2] : List (Fin 4))).supportFinset = _
  rw [List.supportFinset_formPerm_of_nodup]
  · simp
  · decide
  · intro x hx
    simp at hx

lemma c3_order : orderOf (c[0, 1, 2] : S4) = 3 := by
  rw [c3_isCycle.orderOf, c3_support]
  decide

lemma h3_card : Nat.card (Subgroup.zpowers (c[0, 1, 2] : S4)) = 3 := by
  rw [Nat.card_zpowers]
  exact c3_order

lemma c4_isCycle : rho.IsCycle := by
  change (List.formPerm ([0, 1, 2, 3] : List (Fin 4))).IsCycle
  exact List.isCycle_formPerm (by decide) (by decide)

lemma c4_support : rho.supportFinset = {0, 1, 2, 3} := by
  change (List.formPerm ([0, 1, 2, 3] : List (Fin 4))).supportFinset = _
  rw [List.supportFinset_formPerm_of_nodup]
  · simp
  · decide
  · intro x hx
    simp at hx

lemma c4_order : orderOf rho = 4 := by
  rw [c4_isCycle.orderOf, c4_support]
  decide

lemma h4_card : Nat.card (Subgroup.zpowers rho) = 4 := by
  rw [Nat.card_zpowers]
  exact c4_order

lemma h6_card : Nat.card (MulAction.stabilizer S4 (3 : Fin 4)) = 6 := by
  have hidx : (MulAction.stabilizer S4 (3 : Fin 4)).index = 4 := by
    rw [MulAction.index_stabilizer_of_transitive]
    simp
  have hmul : Fintype.card (MulAction.stabilizer S4 (3 : Fin 4)) * 4 = 24 := by
    simpa [hidx, s4_fcard] using
      Subgroup.card_mul_index (H := MulAction.stabilizer S4 (3 : Fin 4)) (G := S4)
  have hmul' : Fintype.card (MulAction.stabilizer S4 (3 : Fin 4)) * 4 = 6 * 4 := by
    rw [show (6 : ℕ) * 4 = 24 by norm_num]
    exact hmul
  have h6 : Fintype.card (MulAction.stabilizer S4 (3 : Fin 4)) = 6 :=
    mul_right_cancel₀ (by norm_num : (4 : ℕ) ≠ 0) hmul'
  rw [Nat.card_eq_fintype_card]
  exact h6

def d4Hom : DihedralGroup 4 →* S4 where
  toFun x := match x with
    | DihedralGroup.r i => rho ^ i.val
    | DihedralGroup.sr i => tau * rho ^ i.val
  map_one' := by decide
  map_mul' := by decide

lemma d4Hom_injective : Function.Injective d4Hom := by
  dsimp only [Function.Injective, d4Hom]
  decide

def H8 : Subgroup S4 := Subgroup.closure {rho, tau}

lemma d4Hom_range : d4Hom.range = H8 := by
  have hmem_rho : rho ∈ H8 := Subgroup.subset_closure (by simp)
  have hmem_tau : tau ∈ H8 := Subgroup.subset_closure (by simp)
  apply le_antisymm
  · intro y hy
    rcases hy with ⟨x, rfl⟩
    rcases x with i | i
    · dsimp [d4Hom]
      exact pow_mem hmem_rho i.val
    · dsimp [d4Hom]
      exact H8.mul_mem hmem_tau (pow_mem hmem_rho i.val)
  · rw [H8, Subgroup.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · refine ⟨DihedralGroup.r 1, ?_⟩
      change rho ^ (1 : ZMod 4).val = rho
      have hval : (1 : ZMod 4).val = 1 := by
        simpa using ZMod.val_natCast 4 1
      rw [hval]
      simp
    · exact ⟨DihedralGroup.sr 0, by simp [d4Hom]⟩

lemma h8_card : Nat.card H8 = 8 := by
  rw [← d4Hom_range, Nat.card_eq_fintype_card]
  rw [Fintype.card_coeSort_range d4Hom_injective]
  rw [DihedralGroup.card]

lemma a4_card : Nat.card (alternatingGroup (Fin 4)) = 12 := by
  exact alternatingGroup.card_of_card_eq_four (by simp)

lemma h24_card : Nat.card (⊤ : Subgroup S4) = 24 := by
  rw [Subgroup.card_top]
  exact s4_card

lemma s4_center_eq_bot : Subgroup.center S4 = ⊥ := by
  have h : ∀ σ : S4, σ ∈ Subgroup.center S4 → σ = 1 := by
    decide
  rw [eq_bot_iff]
  intro σ hσ
  simpa using h σ hσ

lemma s4_center_index : (Subgroup.center S4).index = 24 := by
  rw [s4_center_eq_bot, Subgroup.index_bot]
  exact s4_card

lemma divisors_24 (d : ℕ) :
    d ∣ 24 ↔ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6 ∨ d = 8 ∨ d = 12 ∨ d = 24 := by
  constructor
  · intro h
    have hle : d ≤ 24 := Nat.le_of_dvd (by norm_num) h
    interval_cases d <;> norm_num at h
    all_goals norm_num
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num

lemma alternating_no_order_six :
    ¬ ∃ H : Subgroup (alternatingGroup (Fin 4)), Nat.card H = 6 := by
  rintro ⟨H, hH⟩
  have hidx : H.index = 2 := by
    calc
      H.index = Nat.card (alternatingGroup (Fin 4)) / Nat.card H :=
        Subgroup.index_eq_card_div H
      _ = 12 / 6 := by rw [a4_card, hH]
      _ = 2 := by norm_num
  have hnormal : H.Normal := Subgroup.normal_of_index_eq_two hidx
  have hqcard : Nat.card (alternatingGroup (Fin 4) ⧸ H) = 2 := by
    rw [← Subgroup.index_eq_card, hidx]
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  haveI : IsCyclic (alternatingGroup (Fin 4) ⧸ H) :=
    isCyclic_of_prime_card (p := 2) hqcard
  haveI : IsMulCommutative (alternatingGroup (Fin 4) ⧸ H) := inferInstance
  have hcomm : commutator (alternatingGroup (Fin 4)) ≤ H :=
    (Subgroup.Normal.quotient_commutative_iff_commutator_le (N := H)).mp inferInstance
  have hFin4 : Nat.card (Fin 4) = 4 := by simp
  have hKcard : Nat.card (alternatingGroup.kleinFour (Fin 4)) = 4 :=
    alternatingGroup.kleinFour_card_of_card_eq_four hFin4
  have hKle : alternatingGroup.kleinFour (Fin 4) ≤ H := by
    rw [alternatingGroup.kleinFour_eq_commutator hFin4]
    exact hcomm
  have hdvd : Nat.card (alternatingGroup.kleinFour (Fin 4)) ∣ Nat.card H :=
    Subgroup.card_dvd_of_le hKle
  rw [hKcard, hH] at hdvd
  norm_num at hdvd

lemma alternating_not_clt : ¬ IsCLT (alternatingGroup (Fin 4)) := by
  intro h
  have hdvd : 6 ∣ Nat.card (alternatingGroup (Fin 4)) := by
    rw [a4_card]
    norm_num
  rcases h 6 (by norm_num) hdvd with ⟨H, hH⟩
  exact alternating_no_order_six ⟨H, hH⟩

lemma s4_is_clt : IsCLT S4 := by
  intro d hdpos hd
  rw [s4_card] at hd
  have hle : d ≤ 24 := Nat.le_of_dvd (by norm_num) hd
  interval_cases d <;> norm_num at hd
  · exact ⟨⊥, h1_card⟩
  · exact ⟨Subgroup.zpowers (Equiv.swap (0 : Fin 4) 1), h2_card⟩
  · exact ⟨Subgroup.zpowers (c[0, 1, 2] : S4), h3_card⟩
  · exact ⟨Subgroup.zpowers rho, h4_card⟩
  · exact ⟨MulAction.stabilizer S4 (3 : Fin 4), h6_card⟩
  · exact ⟨H8, h8_card⟩
  · exact ⟨alternatingGroup (Fin 4), a4_card⟩
  · exact ⟨⊤, h24_card⟩

theorem main :
    Nat.card S4 = 24 ∧
    (∀ d : ℕ, d ∣ 24 ↔
      d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6 ∨ d = 8 ∨ d = 12 ∨ d = 24) ∧
    (Nat.card (⊥ : Subgroup S4) = 1 ∧
     Nat.card (Subgroup.zpowers (Equiv.swap (0 : Fin 4) 1)) = 2 ∧
     Nat.card (Subgroup.zpowers (c[0, 1, 2] : S4)) = 3 ∧
     Nat.card (Subgroup.zpowers rho) = 4 ∧
     Nat.card (MulAction.stabilizer S4 (3 : Fin 4)) = 6 ∧
     Nat.card H8 = 8 ∧
     Function.Injective d4Hom ∧ d4Hom.range = H8 ∧
     Nat.card (alternatingGroup (Fin 4)) = 12 ∧
     Nat.card (⊤ : Subgroup S4) = 24) ∧
    IsCLT S4 ∧
    Nat.card (alternatingGroup (Fin 4)) = 12 ∧
    ¬ IsCLT (alternatingGroup (Fin 4)) ∧
    Subgroup.center S4 = ⊥ ∧
    (Subgroup.center S4).index = 24 := by
  refine ⟨s4_card, divisors_24, ?_, s4_is_clt, a4_card, alternating_not_clt,
    s4_center_eq_bot, s4_center_index⟩
  exact ⟨h1_card, h2_card, h3_card, h4_card, h6_card, h8_card,
    d4Hom_injective, d4Hom_range, a4_card, h24_card⟩

end Arche.Lessons.EasyPieces.SubgroupsOfS4