import Mathlib
open Finset
namespace Arche.Lessons.Incidence.Lines
open scoped Classical
noncomputable section
variable {α β : Type*}

lemma count (P : Finset α) (L : Finset β) (R : α → β → Prop) (b : ℕ)
    (h : ∀ x y : α, x ≠ y → #(L.filter fun l => R x l ∧ R y l) ≤ b) :
    (∑ l ∈ L, (#(P.filter fun x => R x l) : ℝ)) ≤
      L.card + Real.sqrt ((L.card : ℝ) * (P.card ^ 2 * (b : ℝ))) := by
  let S := fun l => P.filter fun x => R x l
  let k := fun l => ((S l).card : ℝ)
  let I := ∑ l ∈ L, k l
  have pairs : ∑ l ∈ L, ((S l).offDiag.card : ℝ) ≤ (P.card : ℝ)^2 * b := by
    have e (l : β) : (S l).offDiag =
        (P ×ˢ P).filter fun z => z.1 ≠ z.2 ∧ R z.1 l ∧ R z.2 l := by
      ext z
      simp only [S, mem_offDiag, mem_filter, mem_product]
      tauto
    simp_rw [e, ← sum_boole]
    rw [sum_comm]
    calc
      _ ≤ ∑ _z ∈ P ×ˢ P, (b : ℝ) := by
        apply sum_le_sum
        intro z _
        by_cases hz : z.1 = z.2
        · simp [hz]
        · simp only [hz, ne_eq, not_false_eq_true, true_and, sum_boole]
          exact_mod_cast h _ _ hz
      _ = _ := by simp [sq]
  have squares : ∑ l ∈ L, (k l)^2 ≤ P.card ^ 2 * (b : ℝ) + I := by
    rw [← sub_le_iff_le_add]
    unfold I
    rw [← sum_sub_distrib]
    convert pairs using 1
    apply sum_congr rfl
    intro l _
    rw [offDiag_card, Nat.cast_sub (by nlinarith : (S l).card ≤ (S l).card * (S l).card)]
    simp [k, sq]
  have cs : I^2 ≤ L.card * (∑ l ∈ L, (k l)^2) := by
    simpa [I] using sum_mul_sq_le_sq_mul_sq L (fun _ => (1 : ℝ)) k
  change I ≤ _
  by_cases hi : I ≤ L.card
  · exact hi.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hs : (I - L.card)^2 ≤ (L.card : ℝ) * (P.card ^ 2 * (b : ℝ)) := by
    nlinarith [cs.trans (mul_le_mul_of_nonneg_left squares (Nat.cast_nonneg L.card)),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) L.card) (sub_nonneg.mpr (le_of_not_ge hi))]
  linarith [Real.le_sqrt_of_sq_le hs]
variable {F : Type*} [Field F]
-- Vertical lines and graphs of affine functions.
abbrev Line (F : Type*) := F ⊕ (F × F)
def onLine (p : F × F) : Line F → Prop
  | .inl a => p.1 = a
  | .inr m => p.2 = m.1 * p.1 + m.2

lemma uniqueLine (p q : F × F) (hp : p ≠ q) (l m : Line F)
    (a : onLine p l) (b : onLine q l) (c : onLine p m) (d : onLine q m) : l = m := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  rcases l with r | ⟨r,s⟩ <;> rcases m with t | ⟨t,w⟩ <;>
    simp [onLine] at *
  · exact a.symm.trans c
  · grind
  · grind
  · have hx : x ≠ u := by grind
    have hr : r = t := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr hx)
      linear_combination -a + b + c - d
    grind

/-- comb.incidence.lines.proof, counting both ways. -/
theorem lines (P : Finset (F × F)) (L : Finset (Line F)) :
    let I := ∑ l ∈ L, (#(P.filter fun p => onLine p l) : ℝ)
    I ≤ L.card + P.card * Real.sqrt L.card ∧
    I ≤ P.card + L.card * Real.sqrt P.card := by
  dsimp only
  constructor
  · have h := count P L onLine 1 (by
      intro p q hp
      rw [card_le_one]
      simp only [mem_filter]
      exact fun l a m b => uniqueLine p q hp l m a.2.1 a.2.2 b.2.1 b.2.2)
    simpa [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _), mul_comm] using h
  · have h := count L P (fun l p => onLine p l) 1 (by
      intro l m hl
      rw [card_le_one]
      simp only [mem_filter]
      intro p a q b
      exact by_contra fun hp => hl (uniqueLine p q hp l m a.2.1 b.2.1 a.2.2 b.2.2))
    simp_rw [← sum_boole]
    rw [sum_comm]
    simp_rw [sum_boole]
    simpa [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _), mul_comm] using h
end
end Arche.Lessons.Incidence.Lines
