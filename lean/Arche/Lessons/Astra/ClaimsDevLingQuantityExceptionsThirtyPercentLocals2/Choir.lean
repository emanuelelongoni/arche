import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLingQuantityExceptionsThirtyPercentLocals2.Choir

variable {α : Type*} [DecidableEq α]

def percentage (base part : Finset α) : ℚ :=
  100 * ((base ∩ part).card : ℚ) / base.card

theorem certificate (students choir newcomers : Finset α)
    (hs : students.card = 200) (hc : choir.card = 50)
    (hb : (students ∩ choir).card = 20) (hn : newcomers.card = 30)
    (fresh : Disjoint choir newcomers) (outside : Disjoint students newcomers) :
    percentage students choir = 10 ∧ percentage choir students = 40 ∧
    (choir ∪ newcomers).card = 80 ∧
    students ∩ (choir ∪ newcomers) = students ∩ choir ∧
    percentage (choir ∪ newcomers) students = 25 ∧
    percentage students (choir ∪ newcomers) = 10 := by
  have size : (choir ∪ newcomers).card = 80 := by
    rw [Finset.card_union_of_disjoint fresh, hc, hn]
  have same : students ∩ (choir ∪ newcomers) = students ∩ choir := by
    rw [Finset.inter_union_distrib_left, Finset.disjoint_iff_inter_eq_empty.mp outside,
      Finset.union_empty]
  refine ⟨?_, ?_, size, same, ?_, ?_⟩ <;>
    norm_num [percentage, Finset.inter_comm choir students,
      Finset.inter_comm (choir ∪ newcomers) students, same, hb, hs, hc, size]

end Arche.Lessons.Astra.ClaimsDevLingQuantityExceptionsThirtyPercentLocals2.Choir
