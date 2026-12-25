import Arche.Developments.EveryNumberIsZero.Claim3

set_option autoImplicit false

/-!
Certificate for the claim `m2` of `dev.logic.sentences.rules.every-number-is-zero`, stated in the section
"Which word is wrong?".

`xIsZero` is the formula `x = 0`, and `x` is the variable number `0`. `Careless` has all the rules, and in
the rule to prove "every" the condition on the assumptions is left out.
-/

namespace Arche.Developments.EveryNumberIsZero.Claim2

open Arche.Lessons.First.W1Sentences.Syntax Arche.Lessons.First.W1Sentences.Rules Claim3
open scoped Classical

/-- The claim `m2`. -/
theorem certificate :
    -- the condition of the rule is violated: `x` is free in the assumption `x = 0`
    0 ∈ xIsZero.free ∧
    -- line 1 is derivable, and correct in the integers; line 2 is not correct there
    Derivable {xIsZero} xIsZero ∧
    CorrectIn (withZero ℤ) ({xIsZero}, xIsZero) ∧
    ¬ CorrectIn (withZero ℤ) ({xIsZero}, .all 0 xIsZero) ∧
    -- the careless rules contain the good ones and the step to "every" under any assumptions
    ((∀ (Γ : Finset (Formula zeroLanguage)) (φ : Formula zeroLanguage), Derivable Γ φ → Careless Γ φ) ∧
      ∀ (Γ : Finset (Formula zeroLanguage)) (φ : Formula zeroLanguage) (x : ℕ),
        Careless Γ φ → Careless Γ (.all x φ)) ∧
    -- with them one gets line 2, then `x = 0 → ∀ x, x = 0`, then the same with `0` for `x`, and at last
    -- `∀ x, x = 0`, the last three without assumptions
    (Careless {xIsZero} (.all 0 xIsZero) ∧ Careless ∅ (xIsZero.imp (.all 0 xIsZero)) ∧
      Careless ∅ ((Formula.eq zero zero).imp (.all 0 xIsZero)) ∧ Careless ∅ (.all 0 xIsZero)) ∧
    -- with the good rules neither line 2 nor `∀ x, x = 0` is derivable
    ¬ Derivable {xIsZero} (.all 0 xIsZero) ∧ ¬ Derivable ∅ (.all 0 xIsZero) := by
  have line : Derivable {xIsZero} xIsZero := .assumption (by simp)
  have ints := false_generalise.2.2.2.2.1
  have bad : ¬ CorrectIn (withZero ℤ) ({xIsZero}, .all 0 xIsZero) := by
    refine fun h => ints (fun _ => 0) (h (fun _ => 0) fun γ hγ => ?_)
    rw [Finset.mem_singleton.1 hγ]
    rfl
  have l2 := careless_derivation.1
  have l3 : Careless ∅ (xIsZero.imp (.all 0 xIsZero)) := .imp_intro (by simpa using l2)
  have hz : Term.subst 0 zero zero = zero := by
    simp only [zero, Term.subst]
    congr 1
    exact funext fun i => i.elim0
  have l4 : Careless ∅ ((Formula.eq zero zero).imp (.all 0 xIsZero)) := by
    have h := Careless.all_elim (x := 0) (t := zero) (by simp [xIsZero, Formula.FreeFor])
      (Careless.all_intro (x := 0) l3)
    simpa [xIsZero, Formula.subst, Term.subst, hz] using h
  exact ⟨Or.inl rfl, line, derivable_correct _ line, bad,
    ⟨fun _ _ => careless_of_derivable, fun _ _ _ => .all_intro⟩,
    ⟨l2, l3, l4, .imp_elim l4 .eq_refl⟩, fun h => bad (derivable_correct _ h),
    fun h => ints (fun _ => 0) (derivable_correct _ h _ (by simp))⟩

end Arche.Developments.EveryNumberIsZero.Claim2
