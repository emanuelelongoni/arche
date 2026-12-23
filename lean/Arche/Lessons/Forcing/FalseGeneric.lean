import Arche.Lessons.Forcing.FiniteFunctions
import Arche.Lessons.Forcing.Dense

/-! No filter of finite functions meets every dense set. -/

namespace Arche.Lessons.Forcing.FalseGeneric

open Set FiniteFunctions

universe u

section General
variable {P : Type u} [PartialOrder P]

/-- If each condition has two incompatible conditions below it, one of them is outside the filter. -/
lemma dense_compl (h : ∀ p : P, ∃ q r, q ≤ p ∧ r ≤ p ∧ ¬ Compatible q r) {G : Set P}
    (hG : IsFilter G) : IsDense Gᶜ := by
  intro p
  obtain ⟨q, r, hq, hr, hqr⟩ := h p
  by_cases hqG : q ∈ G
  · refine ⟨r, fun hrG => hqr ?_, hr⟩
    obtain ⟨s, -, hs⟩ := hG.down hqG hrG
    exact ⟨s, hs⟩
  · exact ⟨q, hqG, hq⟩

/-- If no two conditions below `p` are incompatible, the conditions compatible with `p` form a
filter that meets every dense set. -/
lemma compatible_filter {p : P} (h : ∀ q r, q ≤ p → r ≤ p → Compatible q r) :
    IsFilter {q | Compatible q p} ∧ ∀ D : Set P, IsDense D →
      ({q | Compatible q p} ∩ D).Nonempty := by
  refine ⟨⟨⟨p, p, le_rfl, le_rfl⟩, ?_, ?_⟩, ?_⟩
  · rintro q r ⟨s, hsq, hsp⟩ hqr
    exact ⟨s, hsq.trans hqr, hsp⟩
  · rintro q r ⟨s, hsq, hsp⟩ ⟨t, htr, htp⟩
    obtain ⟨x, hxs, hxt⟩ := h s t hsp htp
    exact ⟨x, ⟨x, le_rfl, hxs.trans hsp⟩, hxs.trans hsq, hxt.trans htr⟩
  · intro D hD
    obtain ⟨q, hq, hqp⟩ := hD p
    exact ⟨q, ⟨q, le_rfl, hqp⟩, hq⟩

end General

/-- The two extensions of `p` by `0` and `1` at a new place are incompatible. -/
lemma two_extensions (p : Fn ℕ Bool) : ∃ q r, q ≤ p ∧ r ≤ p ∧ ¬ Compatible q r := by
  obtain ⟨n, hn⟩ := p.exists_new
  refine ⟨p.extend n false, p.extend n true, Fn.extend_le hn _, Fn.extend_le hn _, fun h => ?_⟩
  exact Bool.false_ne_true (Fn.agree h (p.extend_self n false) (p.extend_self n true))

/-- The refuted claim: every nonempty order has a filter that meets every dense set. -/
def Claim : Prop := ∀ (P : Type) [PartialOrder P] [Nonempty P],
  ∃ G : Set P, IsFilter G ∧ ∀ D : Set P, IsDense D → (G ∩ D).Nonempty

/-- logic.forcing.false-generic.witness. In `Fn(ℕ, {0, 1})` the complement of any filter is dense,
so the claim is false. Then the statements under "What is true": the same argument in general, the
case of a condition without incompatible conditions below it, and countably many dense sets. -/
theorem falseGeneric :
    (∀ G : Set (Fn ℕ Bool), IsFilter G → IsDense Gᶜ ∧ ¬ (G ∩ Gᶜ).Nonempty) ∧
    ¬ Claim ∧
    (∀ (P : Type u) [PartialOrder P], (∀ p : P, ∃ q r, q ≤ p ∧ r ≤ p ∧ ¬ Compatible q r) →
      ∀ G : Set P, IsFilter G → IsDense Gᶜ ∧ ¬ (G ∩ Gᶜ).Nonempty) ∧
    (∀ (P : Type u) [PartialOrder P] (p : P), (∀ q r, q ≤ p → r ≤ p → Compatible q r) →
      IsFilter {q | Compatible q p} ∧ ∀ D : Set P, IsDense D →
        ({q | Compatible q p} ∩ D).Nonempty) ∧
    ∀ (P : Type u) [PartialOrder P] [Nonempty P] (D : ℕ → Set P), (∀ n, IsDense (D n)) →
      ∃ G : Set P, IsFilter G ∧ ∀ n, (G ∩ D n).Nonempty := by
  have fin (G : Set (Fn ℕ Bool)) (hG : IsFilter G) : IsDense Gᶜ ∧ ¬ (G ∩ Gᶜ).Nonempty :=
    ⟨dense_compl two_extensions hG, by simp⟩
  refine ⟨fin, fun h => ?_, fun P _ h G hG => ⟨dense_compl h hG, by simp⟩,
    fun P _ p h => compatible_filter h, fun P _ _ D hD => ?_⟩
  · obtain ⟨G, hG, hm⟩ := h (Fn ℕ Bool)
    exact (fin G hG).2 (hm _ (fin G hG).1)
  · obtain ⟨G, hG, -, hm⟩ := Dense.genericFilter (Classical.arbitrary P) D hD
    exact ⟨G, hG, hm⟩

end Arche.Lessons.Forcing.FalseGeneric
