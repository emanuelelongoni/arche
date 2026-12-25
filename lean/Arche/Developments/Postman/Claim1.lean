import Arche.Lessons.First.W1Numbers.Recursion

set_option autoImplicit false

namespace Arche.Developments.Postman.Claim1

/-!
Certificate for the claim `m1` of `dev.set.numbers.recursion.postman`, stated in the section "Three
towns with a fault". A town is a type with an element `zero` and a map `s` to itself.
-/

open Function Arche.Lessons.First.W1Numbers.Recursion

/-- The town `0 → 1 → 2 → 3 → 4 → 2`. -/
def lasso : Fin 5 → Fin 5 := ![1, 2, 3, 4, 2]

/-- The natural numbers with one more house `none`, whose sign points to itself. -/
def stray : Option ℕ → Option ℕ := Option.map Nat.succ

theorem lasso_induction : SubsetInduction 0 lasso := by
  intro A h0 hs
  have h1 : (1 : Fin 5) ∈ A := hs 0 h0
  have h2 : (2 : Fin 5) ∈ A := hs 1 h1
  have h3 : (3 : Fin 5) ∈ A := hs 2 h2
  have h4 : (4 : Fin 5) ∈ A := hs 3 h3
  refine Set.eq_univ_of_forall fun n => ?_
  fin_cases n
  exacts [h0, h1, h2, h3, h4]

/-- The claim `m1`. -/
theorem certificate :
    -- the three postulates
    (∀ (N : Type*) (zero : N) (s : N → N), Postulates zero s ↔
      (∀ n, s n ≠ zero) ∧ Injective s ∧
        ∀ A : Set N, zero ∈ A → (∀ n, n ∈ A → s n ∈ A) → A = Set.univ) ∧
    -- the circle `0 → 1 → 2 → 0` violates only the first
    ((circle 0 = 1 ∧ circle 1 = 2 ∧ circle 2 = 0) ∧
      (¬ ∀ n, circle n ≠ 0) ∧ Injective circle ∧ SubsetInduction 0 circle) ∧
    -- `0 → 1 → 2 → 3 → 4 → 2` violates only the second
    ((lasso 0 = 1 ∧ lasso 1 = 2 ∧ lasso 2 = 3 ∧ lasso 3 = 4 ∧ lasso 4 = 2) ∧
      (∀ n, lasso n ≠ 0) ∧ ¬ Injective lasso ∧ SubsetInduction 0 lasso) ∧
    -- the natural numbers with one more element, its own next one, violate only the third
    (((∀ n : ℕ, stray (some n) = some (n + 1)) ∧ stray none = none) ∧
      (∀ n, stray n ≠ some 0) ∧ Injective stray ∧ ¬ SubsetInduction (some 0) stray) ∧
    -- the first two postulates imply that the set is infinite
    (∀ (N : Type*) (zero : N) (s : N → N), (∀ n, s n ≠ zero) → Injective s → Infinite N) ∧
    -- all three imply that no house is its own next house
    (∀ (N : Type*) (zero : N) (s : N → N), Postulates zero s → ∀ n, s n ≠ n) := by
  refine ⟨fun N zero s => ⟨fun h => ⟨h.1, fun m n => h.2 m n, h.3⟩,
      fun h => ⟨h.1, fun m n e => h.2.1 e, h.2.2⟩⟩,
    ⟨⟨rfl, rfl, rfl⟩, fun h => h 2 rfl, by decide, circle_induction⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, by decide, by decide, lasso_induction⟩,
    ⟨⟨fun _ => rfl, rfl⟩, ?_, Option.map_injective Nat.succ_injective, fun h => ?_⟩, ?_, ?_⟩
  · rintro (_ | n) h
    · exact Option.some_ne_none _ h.symm
    · exact Nat.succ_ne_zero n (Option.some.inj h)
  · -- the set of the houses that are reached
    have h1 := h {x | x ≠ none} (Option.some_ne_none 0) (by
      rintro (_ | n) hn
      · exact absurd rfl hn
      · exact Option.some_ne_none (n + 1))
    exact (h1 ▸ Set.mem_univ none : (none : Option ℕ) ∈ {x : Option ℕ | x ≠ none}) rfl
  · intro N zero s h0 hs
    by_contra hN
    have := not_infinite_iff_finite.1 hN
    obtain ⟨n, hn⟩ := Finite.surjective_of_injective hs zero
    exact h0 n hn
  · intro N zero s h
    exact h.subset_induction.prop (P := fun n => s n ≠ n) (h.succ_ne_zero zero)
      fun n hn e => hn (h.succ_cancel _ _ e)

end Arche.Developments.Postman.Claim1
