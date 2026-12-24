import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Data.Fintype.Pigeonhole

namespace Arche.Developments.ActionsNFactorialSmallIndex.Check02
open MulAction Subgroup Equiv
variable {G : Type*} [Group G]

lemma bound (H : Subgroup G) [H.FiniteIndex] :
    H.normalCore.relIndex H ∣ (H.index-1).factorial := by
  apply Nat.dvd_of_mul_dvd_mul_left H.index_pos
  rw [mul_comm H.index, relIndex_mul_index H.normalCore_le,
    Nat.mul_factorial_pred H.index_pos.ne']
  exact H.index_normalCore_dvd_factorial_index

lemma point {n : ℕ} (x : Fin n) :
    (stabilizer (Perm (Fin n)) x).index = n ∧
    (stabilizer (Perm (Fin n)) x).normalCore = ⊥ := by
  refine ⟨by rw [index_stabilizer_of_transitive, Nat.card_fin], bot_unique ?_⟩
  intro g hg
  apply Perm.ext
  intro y
  let a := swap x y
  have fix : (a⁻¹ * g * (a⁻¹)⁻¹) • x = x := hg a⁻¹
  have eq := congrArg (a • ·) fix
  simpa [mul_smul, a, Perm.smul_def] using eq

abbrev C3 := Multiplicative (ZMod 3)

theorem certificate (H : Subgroup G) [H.FiniteIndex] :
    (H.index ∣ H.normalCore.index ∧ H.normalCore.index ∣ H.index.factorial ∧
      H.normalCore.relIndex H ∣ (H.index-1).factorial) ∧
    (let B : Subgroup C3 := ⊥
     (¬ B.index-1 ∣ B.normalCore.index) ∧ (¬ B.index.factorial ∣ B.normalCore.index)) ∧
    (let A := alternatingGroup (Fin 3)
     ¬ Nat.card A ∣ A.normalCore.index) ∧
    (let S := stabilizer (Perm (Fin 3)) (2 : Fin 3)
     (¬ S.normalCore.index ∣ S.index) ∧ (¬ S.normalCore.index ∣ (S.index-1).factorial) ∧
       (¬ S.normalCore.index ∣ S.index ^ S.index)) ∧
    (let T := stabilizer (Perm (Fin 4)) (3 : Fin 4)
     (¬ T.normalCore.relIndex T ∣ T.index-1) ∧ (¬ T.normalCore.relIndex T ∣ T.index) ∧
       (¬ T.normalCore.relIndex T ∣ Nat.card T.normalCore)) ∧
    Infinite (Multiplicative ℤ) ∧ (⊤ : Subgroup (Multiplicative ℤ)).FiniteIndex := by
  refine ⟨⟨index_dvd_of_le H.normalCore_le, H.index_normalCore_dvd_factorial_index, bound H⟩,
    ?_, ?_, ?_, ?_, inferInstance, inferInstance⟩
  · intro B
    have card : Nat.card C3 = 3 := by rw [Nat.card_eq_fintype_card]; rfl
    simp only [B, normalCore_eq_self, index_bot, card]
    decide
  · intro A
    rw [normalCore_eq_self, index_eq_card_div, nat_card_alternatingGroup,
      Nat.card_perm, Nat.card_fin]
    decide
  · intro S
    obtain ⟨i,k⟩ := point (2 : Fin 3)
    simp only [S, i, k, index_bot, Nat.card_perm, Nat.card_fin]
    decide
  · intro T
    obtain ⟨i,k⟩ := point (3 : Fin 4)
    have t := relIndex_mul_index T.normalCore_le
    change T.index = 4 at i
    change T.normalCore = ⊥ at k
    rw [i, k, index_bot, Nat.card_perm, Nat.card_fin] at t
    change _ * 4 = 24 at t
    have v : (⊥ : Subgroup (Perm (Fin 4))).relIndex T = 6 := by omega
    rw [i, k, v, card_bot]
    decide

#print axioms certificate
end Arche.Developments.ActionsNFactorialSmallIndex.Check02
