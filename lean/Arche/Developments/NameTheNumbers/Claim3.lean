import Arche.Lessons.First.W1Types.Heyting

set_option autoImplicit false

namespace Arche.Developments.NameTheNumbers.Claim3

/-!
Certificate for the claim `m3` of `dev.logic.objects.evidence.name-the-numbers`, stated in the section
"How does one show that there is no term?".

In Mathlib's notation `a ⊓ b`, `a ⊔ b`, `a ⇨ b`, `aᶜ`, `⊥`, `⊤` are the page's `a ∧ b`, `a ∨ b`,
`a → b`, `¬ a`, `0`, `1`. The three values `0 < ½ < 1` are `0 < 1 < 2` in `Fin 3`. The values of
formulas and the theorem about them are those of the certificate of `logic.typed.heyting-complete`.
-/

open Arche.Lessons.Lambda.Kripke (F D neg)
open Arche.Lessons.First.W1Types.Terms (Ty Tm Has)
open Arche.Lessons.First.W1Types.Heyting
open TopologicalSpace (Opens)

universe u

/-- Proof by cases loses nothing, by the argument of the page: the arrow moves `g` to the other side. -/
theorem by_cases_rule {H : Type u} [HeytingAlgebra H] {g a b c : H} (h : g ≤ a ⊔ b)
    (ha : g ⊓ a ≤ c) (hb : g ⊓ b ≤ c) : g ≤ c := by
  have ha' : a ≤ g ⇨ c := le_himp_iff.2 (inf_comm g a ▸ ha)
  have hb' : b ≤ g ⇨ c := le_himp_iff.2 (inf_comm g b ▸ hb)
  have hg : g ≤ g ⇨ c := h.trans (sup_le ha' hb')
  have hgg : g ⊓ g ≤ c := le_himp_iff.1 hg
  exact (le_inf le_rfl le_rfl).trans hgg

/-- The claim `m3`. -/
theorem certificate :
    -- the condition for the arrow, and `¬ a` is `a → 0`, in every Heyting algebra
    (∀ (H : Type u) [HeytingAlgebra H] (a b c : H), (c ≤ a ⇨ b ↔ c ⊓ a ≤ b) ∧ aᶜ = a ⇨ ⊥) ∧
    -- the rule of proof by cases, in every Heyting algebra
    (∀ (H : Type u) [HeytingAlgebra H] (g a b c : H),
      g ≤ a ⊔ b → g ⊓ a ≤ c → g ⊓ b ≤ c → g ≤ c) ∧
    -- three values: the operations are those of the page
    (∀ a b : Fin 3, a ⊓ b = min a b ∧ a ⊔ b = max a b ∧ a ⇨ b = if a ≤ b then 2 else b) ∧
    -- `¬½ = 0`, `¬¬½ = 1`, `½ ∨ ¬½ = ½`, `¬¬½ → ½ = ½`
    ((1 : Fin 3)ᶜ = 0 ∧ (1 : Fin 3)ᶜᶜ = 2 ∧ (1 : Fin 3) ⊔ 1ᶜ = 1 ∧ ((1 : Fin 3)ᶜᶜ ⇨ 1) = 1) ∧
    -- for the third formula three values are not enough: `¬p ∨ ¬¬p` always has the value `1` there
    (∀ a : Fin 3, aᶜ ⊔ aᶜᶜ = 2) ∧
    -- open sets of the line: `¬U` is the largest open set that does not meet `U`
    (∀ U : Opens ℝ, IsGreatest {W : Opens ℝ | (W : Set ℝ) ∩ U = ∅} Uᶜ) ∧
    -- for `U = {x > 0}`: `¬U = {x < 0}`, `¬¬U = U`, and the point `0` is not in the union of the two
    ((pos : Set ℝ) = {x | 0 < x} ∧ ((posᶜ : Opens ℝ) : Set ℝ) = {x | x < 0} ∧ posᶜᶜ = pos ∧
      (0 : ℝ) ∉ posᶜ ⊔ posᶜᶜ ∧ posᶜ ⊔ posᶜᶜ ≠ ⊤) ∧
    -- the three parts of `logic.typed.heyting-complete`: what can be deduced respects the order,
    (((∀ (H : Type u) [HeytingAlgebra H] (v : ℕ → H) (Γ : List F) (B : F),
        D {a | a ∈ Γ} B → (Γ.map (val v)).foldr (· ⊓ ·) ⊤ ≤ val v B) ∧
      ∀ (H : Type u) [HeytingAlgebra H] (v : ℕ → H) (B : F), D ∅ B → val v B = ⊤) ∧
    -- what always has the value `1` can be deduced,
    (∀ B : F, (∀ (H : Type) [HeytingAlgebra H] (v : ℕ → H), val v B = ⊤) → D ∅ B) ∧
    -- and the three formulas cannot be deduced; so no term has the type `P + ¬P`, `P` a basic type
    (∀ i : ℕ, ¬ D ∅ (.disj (.p i) (neg (.p i))) ∧ ¬ D ∅ (.imp (neg (neg (.p i))) (.p i)) ∧
      ¬ D ∅ (.disj (neg (.p i)) (neg (neg (.p i))))) ∧
    ∀ i : ℕ, ¬ ∃ t : Tm, Has [] t (.sum (.base i) (Ty.base i).not)) ∧
    -- `p ∨ ¬p` is true for both truth values, so two values are not enough
    (∀ b : Bool, (b || !b) = true) ∧
    (∀ (v : ℕ → Bool) (i : ℕ), val v (.disj (.p i) (neg (.p i))) = true) ∧
    ¬ ∀ B : F, (∀ v : ℕ → Bool, val v B = true) → D ∅ B := by
  have two (v : ℕ → Bool) (i : ℕ) : val v (.disj (.p i) (neg (.p i))) = true := by
    simp only [val, neg]
    generalize v i = b
    revert b
    decide
  have zero : (0 : ℝ) ∉ posᶜ ⊔ posᶜᶜ := by
    rw [compl_pos, compl_negative]
    rintro (h | h)
    · exact lt_irrefl (0 : ℝ) h
    · exact lt_irrefl (0 : ℝ) h
  refine ⟨fun H _ a b c => ⟨le_himp_iff, (himp_bot a).symm⟩,
    fun H _ g a b c => by_cases_rule, three_values, by decide, by decide, fun U => ⟨?_, fun W hW => ?_⟩,
    ⟨rfl, by rw [compl_pos]; rfl, by rw [compl_pos, compl_negative], zero,
      fun h => zero (h ▸ Opens.mem_top 0)⟩,
    heyting_complete, by decide, two,
    fun h => (heyting_complete.{0}.2.2.1 0).1 (h _ fun v => two v 0)⟩
  · change ((Uᶜ : Opens ℝ) : Set ℝ) ∩ U = ∅
    rw [← Opens.coe_inf, compl_inf_self, Opens.coe_bot]
  · refine le_compl_iff_disjoint_right.2 (disjoint_iff.2 (Opens.ext ?_))
    rw [Opens.coe_inf, Opens.coe_bot]
    exact hW

end Arche.Developments.NameTheNumbers.Claim3
