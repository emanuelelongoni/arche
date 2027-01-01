import Mathlib

open Set

namespace Arche.Lessons.Astra.ClaimsDevSetChoiceSymmetryFinitelyManyNames1.Pairs

noncomputable section

def pairSwap {α : Type*} (a : (ℕ × Bool) ↪ α) (n : ℕ) : Equiv.Perm α :=
  open Classical in Equiv.swap (a (n, false)) (a (n, true))

private theorem swap_iff {α : Type*} (a : (ℕ × Bool) ↪ α) (A : Set α) (n : ℕ) :
    pairSwap a n '' A = A ↔ (a (n, false) ∈ A ↔ a (n, true) ∈ A) := by
  classical
  constructor
  · intro h
    constructor
    · intro ha
      rw [← h]
      exact ⟨_, ha, Equiv.swap_apply_left _ _⟩
    · intro ha
      rw [← h]
      exact ⟨_, ha, Equiv.swap_apply_right _ _⟩
  · intro h
    have mem (x : α) : pairSwap a n x ∈ A ↔ x ∈ A := by
      by_cases h₁ : x = a (n, false)
      · subst x
        simpa [pairSwap] using h.symm
      by_cases h₂ : x = a (n, true)
      · subst x
        simpa [pairSwap] using h
      rw [pairSwap, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (mem y).2 hy
    · intro hx
      exact ⟨pairSwap a n x, (mem x).2 hx, Equiv.swap_apply_self _ _ _⟩

theorem swap_support {α : Type*} (a : (ℕ × Bool) ↪ α) (A : Set α) :
    (∀ n, pairSwap a n '' A = A ↔
      (a (n, false) ∈ A ∧ a (n, true) ∈ A) ∨ (a (n, false) ∉ A ∧ a (n, true) ∉ A)) ∧
    ((∃ D : Finset ℕ, ∀ n ∉ D, pairSwap a n '' A = A) ↔
      {n | (a (n, false) ∈ A ∧ a (n, true) ∉ A) ∨
        (a (n, true) ∈ A ∧ a (n, false) ∉ A)}.Finite) := by
  classical
  constructor
  · intro n
    rw [swap_iff]
    tauto
  · constructor
    · rintro ⟨D, hD⟩
      apply D.finite_toSet.subset
      intro n hn
      by_contra hnD
      have h := (swap_iff a A n).mp (hD n hnD)
      change (_ ∧ _) ∨ (_ ∧ _) at hn
      tauto
    · intro hf
      refine ⟨hf.toFinset, fun n hn => (swap_iff a A n).mpr ?_⟩
      rw [Finite.mem_toFinset, mem_ofPred_eq] at hn
      tauto

abbrev Atom := ℕ × Bool

def swapAll (b : ℕ → Bool) (x : Atom) : Atom :=
  (x.1, if b x.1 then !x.2 else x.2)

private theorem swapAll_invol (b : ℕ → Bool) (x : Atom) : swapAll b (swapAll b x) = x := by
  rcases x with ⟨n, x⟩
  cases h : b n <;> simp [swapAll, h]

def choices : Set (ℕ → Atom) := {f | ∀ n, (f n).1 = n}

def HasSupport (f : ℕ → Atom) : Prop :=
  ∃ D : Finset ℕ, ∀ b : ℕ → Bool, (∀ n ∈ D, b n = false) → ∀ i, swapAll b (f i) = f i

def graph (f : ℕ → Atom) : Set (ℕ × Atom) :=
  Set.range fun n => (n, f n)

theorem graph_support (f : ℕ → Atom) :
    HasSupport f ↔ ∃ D : Finset ℕ, ∀ b : ℕ → Bool, (∀ n ∈ D, b n = false) →
      (fun x : ℕ × Atom => (x.1, swapAll b x.2)) '' graph f = graph f := by
  constructor
  · rintro ⟨D, hD⟩
    refine ⟨D, fun b hb => ?_⟩
    have e : swapAll b ∘ f = f := funext (hD b hb)
    change (fun x : ℕ × Atom => (x.1, swapAll b x.2)) '' Set.range (fun n => (n, f n)) = graph f
    rw [← Set.range_comp']
    exact congrArg graph e
  · rintro ⟨D, hD⟩
    refine ⟨D, fun b hb i => ?_⟩
    have hi : (i, swapAll b (f i)) ∈ graph f := by
      rw [← hD b hb]
      exact ⟨(i, f i), ⟨i, rfl⟩, rfl⟩
    obtain ⟨j, hj⟩ := hi
    have ji := congrArg Prod.fst hj
    change j = i at ji
    subst j
    exact (congrArg Prod.snd hj).symm

private theorem fixed_atom_in_support {f : ℕ → Atom} (D : Finset ℕ)
    (h : ∀ b : ℕ → Bool, (∀ n ∈ D, b n = false) → ∀ i, swapAll b (f i) = f i)
    (i : ℕ) : (f i).1 ∈ D := by
  classical
  by_contra hn
  let only : ℕ → Bool := fun n => decide (n = (f i).1)
  have hc : ∀ n ∈ D, only n = false := by
    intro n hD
    simp [only, show n ≠ (f i).1 by intro e; exact hn (e ▸ hD)]
  have he := congrArg Prod.snd (h only hc i)
  simp [swapAll, only] at he

theorem all_choices :
    (∀ b : ℕ → Bool, (fun f : ℕ → Atom => swapAll b ∘ f) '' choices = choices) ∧
    ∀ f ∈ choices, ¬ HasSupport f := by
  constructor
  · intro b
    ext f
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact hg
    · intro hf
      refine ⟨swapAll b ∘ f, hf, ?_⟩
      funext i
      exact swapAll_invol b (f i)
  · rintro f hf ⟨D, hD⟩
    obtain ⟨n, hn⟩ := D.exists_notMem
    have hm := fixed_atom_in_support D hD n
    exact hn ((hf n) ▸ hm)

theorem no_list : ¬ ∃ f : ℕ → Atom, HasSupport f ∧ Function.Surjective f := by
  rintro ⟨f, ⟨D, hD⟩, hs⟩
  obtain ⟨n, hn⟩ := D.exists_notMem
  obtain ⟨i, hi⟩ := hs (n, false)
  have hm := fixed_atom_in_support D hD i
  rw [hi] at hm
  exact hn hm

end

end Arche.Lessons.Astra.ClaimsDevSetChoiceSymmetryFinitelyManyNames1.Pairs
