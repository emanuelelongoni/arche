import Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes1.Shared

namespace Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes1.Turns
open Shared Finset
noncomputable section
open scoped Classical
variable {n : ℕ}

/-- Start at the first entry or immediately after a cut. -/
def Start (r : Row n) (s : Fin n) : Prop :=
  s.val = 0 ∨ ∃ j, Ends r j ∧ j.val + 1 = s.val

/-- The visible row is scanned until the first cut at or after s. -/
def Block (r : Row n) (s i : Fin n) : Prop :=
  s ≤ i ∧ Ends r i ∧ ∀ k, s ≤ k → k < i → ¬ Ends r k

def Good (m : ℕ) (r : Row n) : Prop :=
  ∀ s i, Start r s → Block r s i → i.val + 1 - s.val ≤ m

theorem cut (r : Row n) (s i : Fin n) :
    Block r s i ↔ s ≤ i ∧ ∀ j, s ≤ j → r i ≤ r j := by
  constructor
  · rintro ⟨hs,he,hb⟩
    refine ⟨hs, ?_⟩
    obtain ⟨k,hk,hmin⟩ := Finset.exists_min_image (Ici s) r ⟨s,mem_Ici.mpr le_rfl⟩
    have H : ∀ j, s ≤ j → r k ≤ r j := fun j hj => hmin j (mem_Ici.mpr hj)
    have sk := mem_Ici.mp hk
    have ek : Ends r k := fun j hj =>
      lt_of_le_of_ne (H j (sk.trans hj.le)) (r.injective.ne hj.ne)
    rcases lt_trichotomy k i with h|h|h
    · exact (hb k sk h ek).elim
    · exact h ▸ H
    · exact ((he k h).not_ge (H i hs)).elim
  · rintro ⟨hs,h⟩
    exact ⟨hs, fun j hj => lt_of_le_of_ne (h j (hs.trans hj.le)) (r.injective.ne hj.ne),
      fun k hk hki e => (e i hki).not_ge (h k hk)⟩

theorem certificate (p q : Plan n) :
    Function.Bijective (readRow p) ∧ Fintype.card (Row n) = n.factorial ∧
    (∀ (r : Row n) s, ∃! i, Block r s i) ∧
    (∀ (r : Row n) s i, Block r s i ↔ s ≤ i ∧
      ∀ x : Fin n, (∀ j, j < s → r j ≠ x) → r i ≤ x) ∧
    ∀ m, (univ.filter fun a => Good m (readRow p a)).card =
      (univ.filter fun a => Good m (readRow q a)).card := by
  refine ⟨Finite.injective_iff_bijective.mp (recover p), by simp [Row, Fintype.card_perm], ?_, ?_, ?_⟩
  · intro r s
    obtain ⟨k,hk,hmin⟩ := Finset.exists_min_image (Ici s) r ⟨s,mem_Ici.mpr le_rfl⟩
    refine ⟨k,(cut r s k).mpr ⟨mem_Ici.mp hk,fun j hj => hmin j (mem_Ici.mpr hj)⟩,?_⟩
    intro i hi
    obtain ⟨hsi,h⟩ := (cut r s i).mp hi
    exact r.injective (le_antisymm (h k (mem_Ici.mp hk)) (hmin i (mem_Ici.mpr hsi)))
  · intro r s i
    rw [cut]
    apply and_congr_right
    intro _
    constructor
    · intro h x hx
      obtain ⟨j,rfl⟩ := r.surjective x
      exact h j (le_of_not_gt fun hj => hx j hj rfl)
    · exact fun h j hj => h (r j) fun k hk => r.injective.ne (hk.trans_le hj).ne
  · intro m
    have E (u : Plan n) : (univ.filter fun a => Good m (readRow u a)) =
        (univ.filter (Good m)).map (rows u).symm.toEmbedding := by
      ext a
      simp [show readRow u = ⇑(rows u) from rfl]
    rw [E p, E q, card_map, card_map]
end
end Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes1.Turns
