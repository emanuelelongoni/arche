import Arche.Lessons.GroupProofs.Order.ZornsLemma
import Mathlib.SetTheory.Ordinal.FixedPointApproximants
import Mathlib.Tactic

/-!
# Climbing along the ordinals

Zorn's lemma and the well-ordering theorem by transfinite recursion. Both proofs quote three facts
on ordinals: (O1) they are well-ordered, (O2) a map can be defined on them by recursion, (O3) no map
from the ordinals below `h(X)` to `X` is injective. The first and the third come from Mathlib, the
second is derived here from recursion along a well-founded relation.
-/

namespace Arche.Lessons.GroupProofs.Order.OrdinalClimbs

open Arche.Lessons.GroupProofs.Order.ChoiceEquivalents Set

universe u

/-- The ordinal `h(X)`. -/
noncomputable def hartogs (X : Type u) : Ordinal.{u} := (Order.succ (Cardinal.mk X)).ord

/-- (O3): no map from the ordinals below `h(X)` to `X` is injective. -/
theorem not_injOn_hartogs {X : Type u} (x : Ordinal.{u} → X) : ¬ InjOn x (Iio (hartogs X)) :=
  Cardinal.not_injective_limitation_set x

/-- (O2): a map on the ordinals can be defined by prescribing each value from the index and the set of
the earlier values. -/
theorem exists_recursion {X : Type u} (F : Ordinal.{u} → Set X → X) :
    ∃ x : Ordinal.{u} → X, ∀ α, x α = F α {y | ∃ β < α, x β = y} := by
  let step : ∀ α : Ordinal.{u}, (∀ β, β < α → X) → X :=
    fun α ih => F α {y | ∃ β, ∃ h : β < α, ih β h = y}
  refine ⟨(wellFounded_lt (α := Ordinal.{u})).fix step, fun α => ?_⟩
  rw [WellFounded.fix_eq]
  change F α _ = F α _
  congr 1
  ext y
  simp only [mem_ofPred_eq, exists_prop]

/-- Atom `grp.order.zorn.proof-transfinite-climb`. If no element is maximal, every chain has a strict
upper bound; a choice function picks one for all chains, and the recursion starting at `p` gives a
strictly increasing map from the ordinals below `h(P)` to `P`, against (O3). -/
theorem zorn_by_climbing :
    (∀ (P : Type u) [PartialOrder P], Nonempty P →
      (∀ C : Set P, Chain C → ∃ b, ∀ x ∈ C, x ≤ b) → ∃ m : P, ∀ x, m ≤ x → x = m) ∧
    ZornsLemma.Remarks.{u} := by
  refine ⟨fun P _ hP hb => ?_, ZornsLemma.remarks⟩
  classical
  by_contra hno
  obtain ⟨p⟩ := hP
  -- the set of strict upper bounds of a chain is nonempty
  let S : Set P → Set P := fun C => {y | ∀ x ∈ C, x < y}
  have hS : ∀ C, Chain C → (S C).Nonempty := by
    intro C hC
    obtain ⟨b, hbC⟩ := hb C hC
    obtain ⟨y, hby, hne⟩ : ∃ y, b ≤ y ∧ y ≠ b := by
      by_contra h
      exact hno ⟨b, fun x hx => by_contra fun hne => h ⟨x, hx, hne⟩⟩
    exact ⟨y, fun x hx => (hbC x hx).trans_lt (lt_of_le_of_ne hby hne.symm)⟩
  -- the choice function
  obtain ⟨c, hc⟩ : ∃ c : Set P → P, ∀ A : Set P, A.Nonempty → c A ∈ A :=
    ⟨fun A => if h : A.Nonempty then h.choose else p, fun A h => by
      simp only [dite_eq_left h]; exact h.choose_spec⟩
  -- the climb
  obtain ⟨x, hx⟩ := exists_recursion fun (α : Ordinal.{u}) (A : Set P) =>
    if α = 0 then p else if Chain A then c (S A) else p
  have climb : ∀ α, ∀ β < α, x β < x α := by
    intro α
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      intro β hβ
      have h0 : α ≠ 0 := (zero_le.trans_lt hβ).ne'
      -- the earlier terms increase strictly, so they form a chain
      have hch : Chain {y | ∃ β < α, x β = y} := by
        refine ⟨⟨x β, β, hβ, rfl⟩, ?_⟩
        rintro _ ⟨γ, hγ, rfl⟩ _ ⟨δ, hδ, rfl⟩
        rcases lt_trichotomy γ δ with h | rfl | h
        · exact Or.inl (ih δ hδ γ h).le
        · exact Or.inl le_rfl
        · exact Or.inr (ih γ hγ δ h).le
      have hval : x α = c (S {y | ∃ β < α, x β = y}) := by
        rw [hx α, ite_eq_right h0, ite_eq_left hch]
      have hmem : x α ∈ S {y | ∃ β < α, x β = y} := by
        rw [hval]; exact hc _ (hS _ hch)
      exact hmem _ ⟨β, hβ, rfl⟩
  refine not_injOn_hartogs x fun α _ β _ hαβ => ?_
  rcases lt_trichotomy α β with h | h | h
  · exact absurd hαβ (climb β α h).ne
  · exact h
  · exact absurd hαβ (climb α β h).ne'

/-- Atom `grp.order.well-ordering-theorem.proof-choose-the-next-element`. The recursion takes at each
stage the chosen element of what is not yet listed. By (O3) the listing exhausts `X`; at the least
stage `α` where it does, `β ↦ x_β` is a bijection from the ordinals below `α` to `X`, and it carries
the well-ordering of `α` over. -/
theorem well_ordering_by_listing (X : Type u) : ∃ r : X → X → Prop, WellOrdering r := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ _ => True, fun x => hX.elim x, fun x => hX.elim x, fun x => hX.elim x,
      fun x => hX.elim x, fun S hS => hS.elim fun x _ => hX.elim x⟩
  -- the choice function
  obtain ⟨c, hc⟩ : ∃ c : Set X → X, ∀ A : Set X, A.Nonempty → c A ∈ A :=
    ⟨fun A => if h : A.Nonempty then h.choose else x₀, fun A h => by
      simp only [dite_eq_left h]; exact h.choose_spec⟩
  -- the listing
  obtain ⟨x, hx⟩ := exists_recursion fun (_ : Ordinal.{u}) (A : Set X) =>
    if Aᶜ.Nonempty then c Aᶜ else c univ
  let listed : Ordinal.{u} → Set X := fun α => {y | ∃ β < α, x β = y}
  have hnew : ∀ α, (listed α)ᶜ.Nonempty → x α ∉ listed α := by
    intro α h
    have hval : x α = c (listed α)ᶜ := (hx α).trans (ite_eq_left h)
    rw [hval]
    exact hc _ h
  -- the listing runs out
  have hout : ∃ α, listed α = univ := by
    by_contra hno
    have hne : ∀ α, (listed α)ᶜ.Nonempty := fun α =>
      nonempty_compl.mpr fun h => hno ⟨α, h⟩
    refine not_injOn_hartogs x fun α _ β _ hαβ => ?_
    rcases lt_trichotomy α β with h | h | h
    · exact absurd ⟨α, h, hαβ⟩ (hnew β (hne β))
    · exact h
    · exact absurd ⟨β, h, hαβ.symm⟩ (hnew α (hne α))
  -- (O1): the least stage at which it has run out
  obtain ⟨α, hα, hmin⟩ : ∃ α, listed α = univ ∧ ∀ β < α, listed β ≠ univ :=
    ⟨_, (wellFounded_lt (α := Ordinal.{u})).min_mem {α | listed α = univ} hout,
      fun β hβ h => (wellFounded_lt (α := Ordinal.{u})).not_lt_min {α | listed α = univ} h hβ⟩
  have hsurj : ∀ y, ∃ β < α, x β = y := fun y => by
    have : y ∈ listed α := by rw [hα]; trivial
    exact this
  have hinj : ∀ β < α, ∀ γ < α, x β = x γ → β = γ := by
    intro β hβ γ hγ h
    rcases lt_trichotomy β γ with h' | h' | h'
    · exact absurd ⟨β, h', h⟩ (hnew γ (nonempty_compl.mpr (hmin γ hγ)))
    · exact h'
    · exact absurd ⟨γ, h', h.symm⟩ (hnew β (nonempty_compl.mpr (hmin β hβ)))
  -- copy the order
  refine ⟨fun y z => ∃ β γ, β < α ∧ γ < α ∧ x β = y ∧ x γ = z ∧ β ≤ γ, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨β, hβ, rfl⟩ := hsurj y
    exact ⟨β, β, hβ, hβ, rfl, rfl, le_rfl⟩
  · rintro _ _ ⟨β, γ, hβ, hγ, rfl, rfl, h⟩ ⟨γ', β', hγ', hβ', e, e', h'⟩
    rw [hinj γ' hγ' γ hγ e, hinj β' hβ' β hβ e'] at h'
    rw [le_antisymm h h']
  · rintro _ _ _ ⟨β, γ, hβ, hγ, rfl, rfl, h⟩ ⟨γ', δ, hγ', hδ, e, rfl, h'⟩
    rw [hinj γ' hγ' γ hγ e] at h'
    exact ⟨β, δ, hβ, hδ, rfl, rfl, h.trans h'⟩
  · intro y z
    obtain ⟨β, hβ, rfl⟩ := hsurj y
    obtain ⟨γ, hγ, rfl⟩ := hsurj z
    rcases le_total β γ with h | h
    · exact Or.inl ⟨β, γ, hβ, hγ, rfl, rfl, h⟩
    · exact Or.inr ⟨γ, β, hγ, hβ, rfl, rfl, h⟩
  · rintro S ⟨s, hs⟩
    let B : Set Ordinal.{u} := {β | β < α ∧ x β ∈ S}
    have hB : B.Nonempty := by
      obtain ⟨β, hβ, rfl⟩ := hsurj s
      exact ⟨β, hβ, hs⟩
    obtain ⟨hμ, hμS⟩ := (wellFounded_lt (α := Ordinal.{u})).min_mem B hB
    refine ⟨x _, hμS, fun t ht => ?_⟩
    obtain ⟨γ, hγ, rfl⟩ := hsurj t
    exact ⟨_, γ, hμ, hγ, rfl, rfl,
      not_lt.mp ((wellFounded_lt (α := Ordinal.{u})).not_lt_min B ⟨hγ, ht⟩)⟩

end Arche.Lessons.GroupProofs.Order.OrdinalClimbs
