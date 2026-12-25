import Arche.Lessons.Automata.MyhillNerode

/-! The word problem of a finitely generated group and finite automata (Anisimov). -/

namespace Arche.Lessons.Next.N13Memory.WordProblem

open Arche.Lessons.Automata
open scoped Pointwise

variable {G : Type} [Group G] (S : Set G)

/-- The alphabet `S ∪ S⁻¹`. -/
abbrev Letter := {g : G // g ∈ S ∪ S⁻¹}

/-- The value `π(u)` of a word: the product of its letters. -/
def value (u : List (Letter S)) : G := (u.map Subtype.val).prod

/-- The language of the words with the value 1. -/
def W : Language (Letter S) := {u | value S u = 1}

lemma value_append (u w : List (Letter S)) : value S (u ++ w) = value S u * value S w := by
  simp [value]

/-- Since `S` generates `G`, every element is the value of a word. -/
lemma value_surjective (gen : Subgroup.closure S = ⊤) : Function.Surjective (value S) := by
  intro g
  have hg : g ∈ Submonoid.closure (S ∪ S⁻¹) := by
    rw [← Subgroup.closure_toSubmonoid, gen]
    trivial
  obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hg
  exact ⟨l.pmap (fun g h => ⟨g, h⟩) hl, by simp [value, List.map_pmap]⟩

/-- A word is in the future of `u` exactly if its value is the inverse of that of `u`. -/
lemma mem_future (u w : List (Letter S)) :
    w ∈ MyhillNerode.res (W S) u ↔ value S w = (value S u)⁻¹ := by
  change value S (u ++ w) = 1 ↔ _
  rw [value_append, mul_eq_one_iff_inv_eq, eq_comm]

/-- Step 1. Two words have the same future if and only if they have the same value. -/
theorem future_eq_iff (gen : Subgroup.closure S = ⊤) (u v : List (Letter S)) :
    MyhillNerode.res (W S) u = MyhillNerode.res (W S) v ↔ value S u = value S v := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := value_surjective S gen (value S u)⁻¹
    have hv : w ∈ MyhillNerode.res (W S) v := h ▸ (mem_future S u w).mpr hw
    exact inv_injective (hw.symm.trans ((mem_future S v w).mp hv))
  · intro h
    ext w
    rw [mem_future, mem_future, h]

/-- Step 2. The futures correspond to the elements of `G`. -/
theorem futures_equiv (gen : Subgroup.closure S = ⊤) :
    ∃ e : MyhillNerode.R (W S) ≃ G,
      ∀ u, e ⟨MyhillNerode.res (W S) u, u, rfl⟩ = value S u := by
  let f : MyhillNerode.R (W S) → G := fun r => value S r.property.choose
  have hf (u) : f ⟨MyhillNerode.res (W S) u, u, rfl⟩ = value S u :=
    (future_eq_iff S gen _ _).mp
      (Subtype.property (⟨_, u, rfl⟩ : MyhillNerode.R (W S))).choose_spec
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨_, u, rfl⟩ ⟨_, v, rfl⟩ h
      rw [hf, hf] at h
      exact Subtype.ext ((future_eq_iff S gen u v).mpr h)
    · intro g
      obtain ⟨u, rfl⟩ := value_surjective S gen g
      exact ⟨_, hf u⟩
  exact ⟨Equiv.ofBijective f bij, hf⟩

/-- The group as an automaton: the letter `s` leads from `g` to `gs`. -/
def cayley : DFA (Letter S) G where
  step g s := g * s.val
  start := 1
  accept := {1}

lemma cayley_eval (u : List (Letter S)) : (cayley S).eval u = value S u := by
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton u s ih =>
    rw [DFA.eval_append_singleton, ih, value_append]
    simp [cayley, value]

lemma cayley_accepts : (cayley S).accepts = W S := by
  ext u
  rw [DFA.mem_accepts, cayley_eval]
  rfl

/-- logic.finite.word-problem.proof. Let the finite set `S` generate `G`. The language of the words
over `S ∪ S⁻¹` with the value 1 is regular if and only if `G` is finite, and then the least number
of states of a deterministic automaton for it is `|G|`. The last part is the remark: the automaton
on the group itself has the least number of states, and any other such automaton is the same up to
the names of the states. -/
theorem word_problem (_fin : S.Finite) (gen : Subgroup.closure S = ⊤) :
    ((W S).IsRegular ↔ Finite G) ∧
    (Finite G →
      (∃ (P : Type) (_ : Fintype P) (D : DFA (Letter S) P),
        D.accepts = W S ∧ Fintype.card P = Nat.card G) ∧
      ∀ (P : Type) [Fintype P] (D : DFA (Letter S) P), D.accepts = W S →
        Nat.card G ≤ Fintype.card P) ∧
    ((cayley S).accepts = W S ∧ (Finite G →
      ∀ (P : Type) [Fintype P] (D : DFA (Letter S) P), D.accepts = W S →
        Fintype.card P = Nat.card G → MyhillNerode.Iso D (cayley S))) := by
  obtain ⟨e, -⟩ := futures_equiv S gen
  have card : Nat.card (MyhillNerode.R (W S)) = Nat.card G := Nat.card_congr e
  obtain ⟨reg, small⟩ := MyhillNerode.cert (W S)
  refine ⟨reg.trans e.finite_iff, fun h => ?_, cayley_accepts S, fun h P _ D hD hP => ?_⟩
  · have hR : Finite (MyhillNerode.R (W S)) := e.finite_iff.mpr h
    obtain ⟨can, low, -⟩ := small hR
    let := Fintype.ofFinite (MyhillNerode.R (W S))
    refine ⟨⟨MyhillNerode.R (W S), inferInstance, MyhillNerode.canonical (W S), can, ?_⟩, ?_⟩
    · rw [← card, Nat.card_eq_fintype_card]
    · intro P _ D hD
      rw [← card]
      exact low P D hD
  · have hR : Finite (MyhillNerode.R (W S)) := e.finite_iff.mpr h
    have : Fintype G := Fintype.ofFinite G
    exact (small hR).2.2 P G D (cayley S) hD (cayley_accepts S) (hP.trans card.symm)
      (by rw [card, Nat.card_eq_fintype_card])

end Arche.Lessons.Next.N13Memory.WordProblem
