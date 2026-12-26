import Mathlib
import Arche.Lessons.Astra.FreePingPong1.Shared
import Arche.Lessons.Astra.FreePingPong1.Factors


namespace Arche.Lessons.Astra.FreePingPong1.Signs

open Mobius Shared ModularGroup
open scoped Pointwise

def X (i : Bool) : Set Ω := if i then {z | z.val < 0} else {z | 0 < z.val}

lemma ping : Pairwise fun i j => ∀ h : Cy i, h ≠ 1 → inc i h • X j ⊆ X i := by
  intro i j ij h hn
  rintro _ ⟨z,hz,rfl⟩
  cases i <;> cases j <;> try exact (ij rfl).elim
  · have eq : h = unitGen false := (by decide : ∀ a : Cy false, a ≠ 1 → a = unitGen false) h hn
    rw [eq,show inc false (unitGen false) = bar S from pow_one _]
    change 0 < (bar S • z).val
    rw [smul_S]
    exact div_pos_of_neg_of_neg (by norm_num) hz
  · have e : inc true (unitGen true) = bar U := pow_one _
    have hpos : 0 < z.val := hz
    have eq : h = unitGen true ∨ h = unitGen true ^ 2 :=
      (by decide : ∀ a : Cy true, a ≠ 1 → a = unitGen true ∨ a = unitGen true ^ 2) h hn
    change (inc true h • z).val < 0
    rcases eq with rfl|rfl
    · rw [e,smul_U]
      exact div_neg_of_neg_of_pos (by norm_num) (by linarith)
    · rw [map_pow,e,smul_U_sq]
      linarith [one_div_pos.mpr hpos]

theorem certificate : Claim := by
  refine Shared.conclude (Factors.two inc ⟨true,?_⟩ X ?_ ?_ ping)
  · change 3 ≤ Cardinal.mk (ZMod 3)
    rw [Cardinal.mk_fintype,ZMod.card]; norm_num
  · have pos : 0 < Real.sqrt 2 := by positivity
    intro i
    cases i
    · exact ⟨⟨_,irrational_sqrt_two⟩,pos⟩
    · exact ⟨⟨_,irrational_sqrt_two.neg⟩,neg_neg_of_pos pos⟩
  · intro i j ij
    apply Set.disjoint_left.mpr
    intro x h g
    cases i <;> cases j <;> try exact ij rfl
    · exact lt_asymm (show 0 < x.val from h) g
    · exact lt_asymm (show x.val < 0 from h) g

end Arche.Lessons.Astra.FreePingPong1.Signs
