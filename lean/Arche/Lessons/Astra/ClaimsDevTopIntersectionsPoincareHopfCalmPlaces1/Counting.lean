import Arche.Lessons.VectorFields.PoincareHopf

namespace Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces1.Counting
open Arche.Lessons.VectorFields.Surfaces Arche.Lessons.VectorFields.PoincareHopf
open Classical in
theorem certificate {ι : Type*} [Fintype ι] {M : Surface ι} [Fintype M.Corner]
    (f : M.Field) {r : ℝ} (hr : M.Small r) (Z : Finset M.Corner)
    (off : ∀ x ∉ Z, M.ind f r x = 0)
    (signs : ∀ x ∈ Z, M.ind f r x = 1 ∨ M.ind f r x = -1)
    {c : ℤ} (hc : (Fintype.card M.Corner : ℤ) - M.edges + Fintype.card ι = c) :
    let k := (Z.filter fun x => M.ind f r x = 1).card
    let l := (Z.filter fun x => M.ind f r x = -1).card
    (k : ℤ) - l = c ∧ |c| ≤ (Z.card : ℤ) := by
  intro k l
  have count : (k : ℝ) - l = c := by
    have h := (poincareHopf f).2.2.1 r hr
    rw [← hc]
    push_cast
    rw [← h,← Finset.sum_subset (Finset.subset_univ Z) (fun x _ hx => off x hx)]
    dsimp only [k,l]
    rw [← Finset.sum_boole,← Finset.sum_boole,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rcases signs x hx with e|e <;> simp [e] <;> norm_num
  have eq : (k : ℤ) - l = c := by exact_mod_cast count
  have u : k ≤ Z.card := Finset.card_filter_le _ _
  have v : l ≤ Z.card := Finset.card_filter_le _ _
  exact ⟨eq,abs_le.mpr (by omega)⟩
end Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces1.Counting
