import Arche.Lessons.Forcing.Cohen
import Arche.Lessons.Forcing.CountableChain
import Mathlib.SetTheory.Cardinal.Aleph

/-! Two limits of Martin's axiom. -/

namespace Arche.Lessons.Forcing.Continuum

open Set Cardinal FiniteFunctions

/-- Step 1. For `κ ≥ 2 ^ ℵ₀` the axiom would give a function different from all functions. -/
lemma below_continuum (κ : Cardinal.{0}) (hκ : MartinAt.{0} κ) : κ < 2 ^ ℵ₀ := by
  by_contra h
  have card : #((ℕ → Bool) ⊕ ℕ) = 2 ^ ℵ₀ := by
    have e : #(ℕ → Bool) = 2 ^ ℵ₀ := by simp
    rw [mk_sum, lift_id, lift_id, e, mk_nat]
    exact add_eq_left (cantor ℵ₀).le (cantor ℵ₀).le
  obtain ⟨G, hG, hm⟩ := hκ Cohen.P CountableChain.chainCondition ((ℕ → Bool) ⊕ ℕ)
    (Sum.elim Cohen.differ fun n => {p : Cohen.P | n ∈ p.dom})
    (card.trans_le (not_lt.mp h)) (by
      rintro (f | n)
      · exact Cohen.dense_differ f
      · exact Fn.dense_dom n)
  obtain ⟨g, hg⟩ := Fn.exists_isUnion hG fun n => hm (.inr n)
  exact Cohen.ne_of_meets hg (hm (.inl g)) rfl

/-- The first uncountable ordinal number, as the type of all smaller ordinal numbers. -/
abbrev Omega1 : Type := (Ordinal.omega 1).ToType

lemma card_omega1 : #Omega1 = ℵ₁ := by simp [Omega1]

instance : Uncountable Omega1 := by
  rw [← aleph0_lt_mk_iff, card_omega1]
  exact aleph0_lt_aleph_one

/-- `E_α`: the conditions that take the value `α`. -/
def takes (α : Omega1) : Set (Fn ℕ Omega1) := {p | ∃ n, p.val n = some α}

/-- Step 2. Write `α` at a new place. -/
lemma dense_takes (α : Omega1) : IsDense (takes α) := by
  intro p
  obtain ⟨n, hn⟩ := p.exists_new
  exact ⟨p.extend n α, ⟨n, p.extend_self n α⟩, Fn.extend_le hn α⟩

/-- Different values give different sets. -/
lemma takes_injective : Function.Injective takes := by
  intro α β h
  have hα : (Fn.empty : Fn ℕ Omega1).extend 0 α ∈ takes α := ⟨0, Fn.extend_self ..⟩
  rw [h] at hα
  obtain ⟨n, hn⟩ := hα
  by_cases h0 : n = 0
  · subst h0
    exact Option.some.inj ((Fn.extend_self _ 0 α).symm.trans hn)
  · rw [Fn.extend_of_ne _ _ h0] at hn
    simp [Fn.empty] at hn

/-- Step 2. A filter that meets all `E_α` would map a set of natural numbers onto `ω₁`. -/
lemma no_filter {G : Set (Fn ℕ Omega1)} (hG : IsFilter G) :
    ¬ ∀ α, (G ∩ takes α).Nonempty := by
  intro h
  have place (α : Omega1) : ∃ n, (n, α) ∈ Fn.union G := by
    obtain ⟨p, hp, n, hn⟩ := h α
    exact ⟨n, p, hp, hn⟩
  choose n hn using place
  have inj : Function.Injective n := fun α β e =>
    Fn.union_unique hG (hn α) (by rw [e]; exact hn β)
  exact not_countable inj.countable

/-- logic.forcing.continuum.proof. Part (a), part (b) with the `ℵ₁` sets `E_α`, and the last
sentence: `MA` for `ℵ₁` without the countable chain condition is false. -/
theorem continuum :
    (∀ κ : Cardinal.{0}, MartinAt.{0} κ → κ < 2 ^ ℵ₀) ∧
    (∃ 𝒟 : Set (Set (Fn ℕ Omega1)), #𝒟 = ℵ₁ ∧ (∀ D ∈ 𝒟, IsDense D) ∧
      ¬ ∃ G : Set (Fn ℕ Omega1), IsFilter G ∧ ∀ D ∈ 𝒟, (G ∩ D).Nonempty) ∧
    ¬ ∀ (P : Type) [PartialOrder P] [Nonempty P] (ι : Type) (D : ι → Set P), #ι ≤ ℵ₁ →
      (∀ i, IsDense (D i)) → ∃ G : Set P, IsFilter G ∧ ∀ i, (G ∩ D i).Nonempty := by
  refine ⟨below_continuum, ⟨range takes, ?_, ?_, ?_⟩, fun h => ?_⟩
  · rw [mk_range_eq _ takes_injective, card_omega1]
  · rintro _ ⟨α, rfl⟩
    exact dense_takes α
  · rintro ⟨G, hG, hm⟩
    exact no_filter hG fun α => hm _ (mem_range_self α)
  · obtain ⟨G, hG, hm⟩ := h (Fn ℕ Omega1) Omega1 takes card_omega1.le dense_takes
    exact no_filter hG hm

end Arche.Lessons.Forcing.Continuum
