import Mathlib.Logic.Relation
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.Choose
import Mathlib.Tactic.ByContra

/-! The confluence lemma: a terminating and locally confluent rewriting system has unique
irreducible forms. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeWords1.Confluence

open Relation

variable {W : Type*} (R : W → W → Prop)

/-- No element is a one-step rewrite of `w`. -/
def Irreducible (w : W) : Prop := ¬ ∃ v, R w v

/-- `t` is an irreducible form of `w`. -/
def FormOf (t w : W) : Prop := Irreducible R t ∧ ReflTransGen R w t

/-- There is no infinite chain of rewriting steps. -/
def Terminating : Prop := ¬ ∃ f : ℕ → W, ∀ n, R (f n) (f (n + 1))

/-- Two one-step rewrites of the same element have a common descendant. -/
def LocallyConfluent : Prop :=
  ∀ w u₁ u₂, R w u₁ → R w u₂ → ∃ s, ReflTransGen R u₁ s ∧ ReflTransGen R u₂ s

variable {R}

/-- A property that every element without it passes on to some one-step rewrite holds for every
element of a terminating system: otherwise repeated choice gives an infinite chain. -/
theorem no_bad (term : Terminating R) (Good : W → Prop)
    (step : ∀ w, ¬ Good w → ∃ v, R w v ∧ ¬ Good v) (w : W) : Good w := by
  by_contra hw
  choose! next h₁ h₂ using step
  have bad : ∀ n : ℕ, ¬ Good (next^[n] w) := by
    intro n
    induction n with
    | zero => exact hw
    | succ n ih => rw [Function.iterate_succ_apply']; exact h₂ _ ih
  refine term ⟨fun n => next^[n] w, fun n => ?_⟩
  change R (next^[n] w) (next^[n + 1] w)
  rw [Function.iterate_succ_apply']
  exact h₁ _ (bad n)

/-- Existence: rewriting as long as possible stops at an irreducible form. -/
theorem exists_form (term : Terminating R) (w : W) : ∃ t, FormOf R t w := by
  refine no_bad term (fun w => ∃ t, FormOf R t w) (fun w hw => ?_) w
  have : ∃ v, R w v := by
    by_contra irr
    exact hw ⟨w, irr, .refl⟩
  obtain ⟨v, hv⟩ := this
  exact ⟨v, hv, fun ⟨t, irr, ht⟩ => hw ⟨t, irr, .head hv ht⟩⟩

/-- `w` is good if it has at most one irreducible form. -/
def Good (R : W → W → Prop) (w : W) : Prop :=
  ∀ t₁ t₂, FormOf R t₁ w → FormOf R t₂ w → t₁ = t₂

/-- The step (H): if every one-step rewrite of `w` is good, then `w` is good. -/
theorem good_of_steps (term : Terminating R) (conf : LocallyConfluent R) (w : W)
    (h : ∀ v, R w v → Good R v) : Good R w := by
  rintro t₁ t₂ ⟨irr₁, h₁⟩ ⟨irr₂, h₂⟩
  rcases h₁.cases_head with e₁ | ⟨u₁, s₁, r₁⟩
  · subst e₁
    rcases h₂.cases_head with e₂ | ⟨u₂, s₂, _⟩
    · exact e₂
    · exact (irr₁ ⟨u₂, s₂⟩).elim
  · rcases h₂.cases_head with e₂ | ⟨u₂, s₂, r₂⟩
    · subst e₂
      exact (irr₂ ⟨u₁, s₁⟩).elim
    · obtain ⟨s, a₁, a₂⟩ := conf w u₁ u₂ s₁ s₂
      obtain ⟨t, irr, ht⟩ := exists_form term s
      have e₁ : t₁ = t := h u₁ s₁ t₁ t ⟨irr₁, r₁⟩ ⟨irr, a₁.trans ht⟩
      have e₂ : t₂ = t := h u₂ s₂ t₂ t ⟨irr₂, r₂⟩ ⟨irr, a₂.trans ht⟩
      exact e₁.trans e₂.symm

/-- `grp.free.confluence-lemma.proof-induction-along-rewriting`: in a terminating and locally
confluent rewriting system every element has exactly one irreducible form. -/
theorem confluence (term : Terminating R) (conf : LocallyConfluent R) (w : W) :
    ∃! t, FormOf R t w := by
  have good : Good R w := by
    refine no_bad term (Good R) (fun w hw => ?_) w
    by_contra none
    refine hw (good_of_steps term conf w fun v hv => ?_)
    by_contra bad
    exact none ⟨v, hv, bad⟩
  obtain ⟨t, ht⟩ := exists_form term w
  exact ⟨t, ht, fun t' ht' => good t' t ht' ht⟩

end Arche.Lessons.GroupProofs.FreeWords1.Confluence
