import Arche.Lessons.Astra.ClaimsHelly1.Shared

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsHelly1.Sheep
noncomputable section

open Shared Finset
variable {ι : Type*}
abbrev Point := Fin 2 → ℝ
abbrev Coeff := Fin 3 → ℝ

def val (c : Coeff) (p : Point) := c 0 * p 0 + c 1 * p 1 + c 2
def good (p : Point) (red : Bool) : Set Coeff :=
  {c | if red then 0 < val c p else val c p < 0}
def separates (s : Finset ι) (p : ι → Point) (red : ι → Bool) :=
  ∃ c : Coeff, (c 0 ≠ 0 ∨ c 1 ≠ 0) ∧ ∀ i ∈ s, c ∈ good (p i) (red i)

lemma cv (p : Point) (red : Bool) : Convex ℝ (good p red) := by
  intro x hx y hy a b ha hb e
  have eq : val (a • x + b • y) p = a*val x p + b*val y p := by
    simp [val]; ring
  cases red <;> simp only [good,Set.mem_ofPred_eq,Bool.false_eq_true,
    ite_false,ite_true,eq] at hx hy ⊢ <;>
    rcases ha.eq_or_lt with h|h
  · subst a; rw [zero_add] at e; simpa [e] using hy
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h hx)
      (mul_nonpos_of_nonneg_of_nonpos hb hy.le)
  · subst a; rw [zero_add] at e; simpa [e] using hy
  · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hb hy.le)

lemma all_four (s : Finset ι) (size : 4 ≤ s.card) (p : ι → Point) (red : ι → Bool)
    (test : ∀ t ⊆ s, t.card = 4 → separates t p red) : separates s p red := by
  obtain ⟨c,hc⟩ := meet s (fun i => good (p i) (red i)) (by simp [Coeff]) size
    (fun _ _ => cv _ _) (by
      intro t sub card
      obtain ⟨c,_,h⟩ := test t sub card
      exact ⟨c,h⟩)
  by_cases ne : c 0 ≠ 0 ∨ c 1 ≠ 0
  · exact ⟨c,ne,hc⟩
  push Not at ne
  obtain ⟨M,hm⟩ := (s.finite_toSet.image (fun i => |p i 0|)).bddAbove
  refine ⟨![1,0,if 0 < c 2 then M+1 else -M-1],Or.inl one_ne_zero,?_⟩
  intro i hi
  have b := abs_le.mp (show |p i 0| ≤ M from hm ⟨i,hi,rfl⟩)
  specialize hc i hi
  cases h : red i <;> simp [h,good,val,ne.1,ne.2] at hc ⊢ <;> split <;> linarith

def square : Fin 4 → Point := ![![0,0],![1,0],![0,1],![1,1]]
def colours : Fin 4 → Bool := ![true,false,false,true]
def line : Fin 4 → Coeff := ![![2,2,-3],![2,-2,1],![-2,2,1],![-2,-2,1]]

lemma three (t : Finset (Fin 4)) (ht : t.card = 3) : separates t square colours := by
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card
    (show t.card < (univ : Finset (Fin 4)).card by simp [ht])
  refine ⟨line j,Or.inl ?_,?_⟩
  · fin_cases j <;> norm_num [line]
  intro i hi
  have ne : i ≠ j := by rintro rfl; contradiction
  fin_cases i <;> fin_cases j <;> norm_num [line,square,colours,good,val] at *

lemma fail : ¬ separates univ square colours := by
  rintro ⟨c,_,hc⟩
  have a := hc 0 (mem_univ _)
  have b := hc 1 (mem_univ _)
  have d := hc 2 (mem_univ _)
  have e := hc 3 (mem_univ _)
  norm_num [square,colours,good,val] at a b d e
  linarith

theorem certificate :
    (∀ (s : Finset ι), 4 ≤ s.card → ∀ (p : ι → Point) (red : ι → Bool),
      (∀ t ⊆ s, t.card = 4 → separates t p red) → separates s p red) ∧
    (∀ t : Finset (Fin 4), t.card = 3 → separates t square colours) ∧
    ¬ separates univ square colours := ⟨all_four,three,fail⟩

end
end Arche.Lessons.Astra.ClaimsHelly1.Sheep
