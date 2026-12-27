import Arche.Lessons.Reciprocity.Squares

namespace Arche.Lessons.Astra.ClaimsDevLinFormsFiniteCircleOnAClock3.Overlap

open Finset Arche.Lessons.Reciprocity.Squares
open scoped Classical

theorem certificate {s : ℕ} [Fact s.Prime] (ho : Odd s) (a b c : ℤ)
    (ha : ¬ (s : ℤ) ∣ a) (hb : ¬ (s : ℤ) ∣ b) :
    let L := univ.image (fun x : ZMod s => (a : ZMod s)*x^2)
    let R := univ.image (fun y : ZMod s => (c : ZMod s) - (b : ZMod s)*y^2)
    L.card = (s+1)/2 ∧ R.card = (s+1)/2 ∧ (L ∩ R).Nonempty := by
  have an := mt (ZMod.intCast_zmod_eq_zero_iff_dvd a s).mp ha
  have bn := mt (ZMod.intCast_zmod_eq_zero_iff_dvd b s).mp hb
  have odd := Nat.odd_iff.mp ho
  have sq : univ.image (fun x : ZMod s => x^2) = insert 0 (S s) := by
    ext y
    simp only [mem_image, mem_univ, true_and, mem_insert, S, U, mem_filter, mem_erase,
      isSquare_iff_exists_sq]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases h : x^2 = 0
      · exact Or.inl h
      · exact Or.inr ⟨⟨h, trivial⟩, x, rfl⟩
    · rintro (rfl|⟨_,x,rfl⟩)
      · exact ⟨0, by simp⟩
      · exact ⟨x,rfl⟩
  have size (f : ZMod s → ZMod s) (inj : Function.Injective f) :
      (univ.image (fun x : ZMod s => f (x^2))).card = (s+1)/2 := by
    have eq := congrArg Finset.card (image_image (s := univ) (f := fun x : ZMod s => x^2) (g := f))
    rw [card_image_of_injective _ inj, sq, card_insert_of_notMem (by simp [S,U]),
      (half ho).1] at eq
    exact eq.symm.trans (by omega)
  intro L R
  have left : L.card = (s+1)/2 := size (fun x => a*x) (fun _ _ h => mul_left_cancel₀ an h)
  have right : R.card = (s+1)/2 := size (fun x => c-b*x)
    (fun _ _ h => mul_left_cancel₀ bn (sub_right_injective h))
  refine ⟨left, right, card_pos.mp ?_⟩
  have bound := card_le_univ (L ∪ R)
  rw [ZMod.card] at bound
  have both := card_union_add_card_inter L R
  omega

end Arche.Lessons.Astra.ClaimsDevLinFormsFiniteCircleOnAClock3.Overlap
