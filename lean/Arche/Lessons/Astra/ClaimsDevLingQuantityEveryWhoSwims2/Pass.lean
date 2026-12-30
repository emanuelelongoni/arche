import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLingQuantityEveryWhoSwims2.Pass

variable {E : Type*}

def Conservative [DecidableEq E] (Q : Finset E → Finset E → Prop) : Prop :=
  ∀ A B, Q A B ↔ Q A (A ∩ B)

def same (A B : Finset E) : Prop := A.card = B.card

def outside (A B : Finset E) : Prop := ∀ x : E, x ∉ A → x ∈ B

theorem which_pass (E : Type*) [Fintype E] [DecidableEq E] (h : 2 ≤ Fintype.card E) :
    Conservative (fun A B : Finset E => (A ∩ B).card = 2) ∧
    ¬ Conservative (same (E := E)) ∧
    Conservative (fun A B : Finset E => A.card ≤ 2 * (A ∩ B).card) ∧
    ¬ Conservative (outside (E := E)) ∧
    (∃ a b : E, a ≠ b ∧ same {a} {b} ∧ ¬ same {a} ({a} ∩ {b})) ∧
    outside (E := E) ∅ Finset.univ ∧ ¬ outside (E := E) ∅ (∅ ∩ Finset.univ) := by
  have : Nontrivial E := Fintype.one_lt_card_iff_nontrivial.mp h
  obtain ⟨a, b, hab⟩ := exists_pair_ne E
  have h₁ : same {a} {b} := by simp [same]
  have h₂ : ¬ same {a} ({a} ∩ {b}) := by
    have disj : ({a} : Finset E) ∩ {b} = ∅ := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      exact fun hx => hab (hx.1.symm.trans hx.2)
    simp [same, disj]
  have h₃ : outside (E := E) ∅ Finset.univ := fun x _ => Finset.mem_univ x
  have h₄ : ¬ outside (E := E) ∅ (∅ ∩ Finset.univ) := fun q =>
    Finset.notMem_empty a (Finset.mem_inter.mp (q a (Finset.notMem_empty a))).1
  refine ⟨?_, fun q => h₂ ((q {a} {b}).mp h₁), ?_, fun q => h₄ ((q ∅ Finset.univ).mp h₃),
    ⟨a, b, hab, h₁, h₂⟩, h₃, h₄⟩
  all_goals intro A B; simp only [← Finset.inter_assoc, Finset.inter_self]

end Arche.Lessons.Astra.ClaimsDevLingQuantityEveryWhoSwims2.Pass
