import Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes1.Search

namespace Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes1.Four
open Shared Finset
noncomputable section
open scoped Classical
variable {n : ℕ}

open Search
abbrev Stage := Fin 4 → Row 4 → ℕ

/-- Cumulative numbers of distinct boxes opened after each player.
We even allow the turn lengths to depend on the entire arrangement. -/
def Legal (d : Stage) : Prop :=
  (∀ a, d 0 a ≤ 2) ∧ (∀ i a, d i a ≤ 4) ∧
  ∀ i j : Fin 4, i.val + 1 = j.val → ∀ a, d i a ≤ d j a ∧ d j a ≤ d i a + 2

def win (p : Plan 4) (d : Stage) (a : Row 4) : Prop :=
  ∀ i, i ∈ seen (d i a) (rows p a)

def straight : Plan 4 where
  order := fun _ => Equiv.refl _
  next := by intros; rfl

/-- Open boxes 0,1 regardless of their contents. The other two are
opened as soon as a later player does not already see their name. -/
def help : Stage := fun i a =>
  if ∀ j : Fin 4, 0 < j → j ≤ i → j ∈ seen 2 a then 2 else 4

lemma first (a : Row 4) : help 0 a = 2 := by
  apply ite_eq_left
  intro j hj hj'
  exact (hj.not_ge hj').elim

lemma legal_help : Legal help := by
  refine ⟨fun a => (first a).le,fun i a => ?_,?_⟩
  · unfold help; split <;> omega
  intro i j hij a
  unfold help
  split_ifs with hi hj hj
  · omega
  · omega
  · exact (hi fun k hk hki => hj k hk (hki.trans (by omega))).elim
  · omega

theorem certificate :
    Fintype.card (Row 4) = 24 ∧
    (∀ (p : Plan 4) (d : Stage), Legal d → chance (win p d) ≤ 1/2) ∧
    Legal help ∧ (∀ a, help 0 a = 2) ∧
    (∀ a, win straight help a ↔ (a 0 = 0 ∨ a 1 = 0)) ∧
    chance (win straight help) = 1/2 := by
  have h (a : Row 4) : win straight help a ↔ 0 ∈ seen 2 a := by
    constructor
    · intro hw
      have h0 := hw 0
      rw [first] at h0
      exact h0
    intro h0 i
    change i ∈ seen (help i a) a
    unfold help
    split
    · next hs =>
        by_cases hi : i = 0
        · exact hi.symm ▸ h0
        exact hs i (lt_of_le_of_ne (Fin.zero_le _) (Ne.symm hi)) le_rfl
    · exact mem_map.mpr ⟨a.symm i,mem_filter.mpr ⟨mem_univ _,(a.symm i).isLt⟩,a.apply_symm_apply i⟩
  refine ⟨by rw [Fintype.card_perm,Fintype.card_fin]; decide,?_,legal_help,first,?_,?_⟩
  · intro p d hd
    have b := (Search.certificate p 0 (m := 2) (by decide) (by decide) (d 0) hd.1).1
    norm_num at b
    apply le_trans _ b
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (mono (fun a hw => hw 0))) (by positivity)
  · intro a
    rw [h]
    simp [seen, ← Equiv.eq_symm_apply]
    omega
  · have e : win straight help = found straight (fun _ => 2) 0 :=
      funext fun a => propext (h a)
    rw [e]
    have b := (Search.certificate straight 0 (m := 2) (by decide) (by decide)
      (fun _ => 2) (by simp)).2 (by simp)
    norm_num at b
    exact b
end
end Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes1.Four
