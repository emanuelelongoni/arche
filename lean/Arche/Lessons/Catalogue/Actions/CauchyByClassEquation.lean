import Arche.Lessons.Catalogue.Actions.CauchyAbelian
import Arche.Lessons.Catalogue.Sylow.ExistenceByClassEquation

/-! # Cauchy's theorem by strong induction through the class equation -/

namespace Arche.Lessons.Catalogue.Actions.CauchyByClassEquation

open Subgroup
open Arche.Lessons.Catalogue.Sylow.ExistenceByClassEquation (dvd_center)

universe u

/-- The strong induction on the order of the group. -/
lemma step {p : ℕ} (hp : p.Prime) (N : ℕ) : ∀ (G : Type u) [Group G] [Finite G],
    Nat.card G = N → p ∣ Nat.card G → ∃ g : G, orderOf g = p := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro G _ _ hN hd
  by_cases h : ∃ a : G, centralizer {a} ≠ ⊤ ∧ p ∣ Nat.card (centralizer {a})
  · -- Case 1: a smaller centraliser has order divisible by `p`
    obtain ⟨a, ha, hpa⟩ := h
    have less : Nat.card (centralizer {a}) < N := by
      rw [← hN]
      exact lt_of_le_of_ne (card_le_card_group _) fun e => ha (eq_top_of_card_eq _ e)
    obtain ⟨g, hg⟩ := ih _ less (centralizer {a}) rfl hpa
    exact ⟨g, by rw [Subgroup.orderOf_coe, hg]⟩
  · -- Case 2: `p` divides the size of every class with more than one element, hence `|Z(G)|`
    push Not at h
    have hc : p ∣ Nat.card (center G) := dvd_center hd fun a ha =>
      (hp.dvd_mul.mp ((centralizer {a}).card_mul_index ▸ hd)).resolve_left (h a ha)
    let _ : CommGroup (center G) :=
      { (inferInstance : Group (center G)) with mul_comm := fun a b => mul_comm' a b }
    obtain ⟨z, hz⟩ := CauchyAbelian.by_cyclic_quotient (G := center G) hp hc
    exact ⟨z, by rw [Subgroup.orderOf_coe, hz]⟩

/-- Atom: `grp.actions.cauchy.proof-induction-with-the-class-equation`. -/
theorem cauchy {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hd : p ∣ Nat.card G) :
    ∃ g : G, orderOf g = p ∧ Nat.card (zpowers g) = p := by
  obtain ⟨g, hg⟩ := step hp _ G rfl hd
  exact ⟨g, hg, by rw [Nat.card_zpowers, hg]⟩

end Arche.Lessons.Catalogue.Actions.CauchyByClassEquation
