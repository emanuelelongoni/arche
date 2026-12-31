import Mathlib

/-! Certificate of `grp.free.false-substitution-preserves-reducedness.witness`. Written by DeepSeek V4.1 Flash, read against the text by two Opus 5.6 readers. -/

namespace Arche.Lessons.EasyPieces.SubstitutionInWords

open FreeGroup

/-- Extend a substitution on the free generators to a list of signed letters by
substituting `σ a` for `(a, true)` and `(σ a)⁻¹` for `(a, false)`. -/
def substWord {α β : Type*} (σ : α → List (β × Bool)) :
    List (α × Bool) → List (β × Bool)
  | [] => []
  | (a, b) :: L =>
      (if b then σ a else FreeGroup.invRev (σ a)) ++ substWord σ L

/-- The false claim: substituting reduced words for the free generators sends
every reduced word to a reduced word. -/
def SubstitutionPreservesReducedness : Prop :=
  ∀ {α β : Type} (σ : α → List (β × Bool)) (L : List (α × Bool)),
    (∀ a, FreeGroup.IsReduced (σ a)) →
    FreeGroup.IsReduced L →
    FreeGroup.IsReduced (substWord σ L)

-- On the source, `0` is `a` and `1` is `b`; on the target, `0` is `x` and `1` is `y`.
def sigma : Fin 2 → List (Fin 2 × Bool)
  | a => if a = 0 then [(0, true), (1, true)] else [(1, false)]

def original : List (Fin 2 × Bool) := [(0, true), (1, true)]

def result : List (Fin 2 × Bool) := [(0, true), (1, true), (1, false)]

lemma original_reduced : FreeGroup.IsReduced original := by
  rw [original, FreeGroup.isReduced_cons_cons]
  refine ⟨?_, FreeGroup.IsReduced.singleton⟩
  intro h
  exact absurd h (by decide)

lemma sigma_zero_eq : sigma 0 = [(0, true), (1, true)] := by
  simp [sigma]

lemma sigma_one_eq : sigma 1 = [(1, false)] := by
  simp [sigma]

lemma sigma_zero_reduced : FreeGroup.IsReduced (sigma 0) := by
  simp [sigma]

lemma sigma_one_reduced : FreeGroup.IsReduced (sigma 1) := by
  simp [sigma]

lemma sigma_all_reduced : ∀ a, FreeGroup.IsReduced (sigma a) := by
  intro a
  fin_cases a
  · exact sigma_zero_reduced
  · exact sigma_one_reduced

lemma substituted_eq : substWord sigma original = result := by
  simp [substWord, original, sigma, result]

lemma result_not_reduced : ¬ FreeGroup.IsReduced result := by
  intro h
  rw [result, FreeGroup.isReduced_cons_cons] at h
  have htail := h.2
  rw [FreeGroup.isReduced_cons_cons] at htail
  have hv : (true : Bool) = false := htail.1 rfl
  contradiction

lemma substituted_not_reduced :
    ¬ FreeGroup.IsReduced (substWord sigma original) := by
  rw [substituted_eq]
  exact result_not_reduced

theorem main :
    FreeGroup.IsReduced original ∧
    (sigma 0 = [((0 : Fin 2), true), ((1 : Fin 2), true)]) ∧
    (sigma 1 = [((1 : Fin 2), false)]) ∧
    FreeGroup.IsReduced (sigma 0) ∧
    FreeGroup.IsReduced (sigma 1) ∧
    (substWord sigma original =
      [((0 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), false)]) ∧
    ¬ FreeGroup.IsReduced (substWord sigma original) ∧
    ¬ SubstitutionPreservesReducedness := by
  refine ⟨original_reduced, sigma_zero_eq, sigma_one_eq, sigma_zero_reduced,
    sigma_one_reduced, ?_, substituted_not_reduced, ?_⟩
  · simpa [result] using substituted_eq
  · intro H
    exact substituted_not_reduced (H sigma original sigma_all_reduced original_reduced)

end Arche.Lessons.EasyPieces.SubstitutionInWords
