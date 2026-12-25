import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace Arche.Developments.EightShuffles.Claim3

/-!
Certificate for the claim `m3` of `dev.grp.permutations.cycle-decomposition.eight-shuffles`, stated
in the section "A name for each circle".
-/

/-- The number of cycles of a permutation `s`, fixed points counted: the number of classes of the
relation "`y = s ^ i x` for some integer `i`". A fixed point is a class with one point. -/
noncomputable def cycles {X : Type*} (s : Equiv.Perm X) : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid s))

/-- `σ` is the perfect shuffle of 8 cards: place `i < 4` goes to `2 i`, place `i ≥ 4` to
`2 i - 7`. -/
def IsShuffle (σ : Equiv.Perm (Fin 8)) : Prop :=
  ∀ i : Fin 8, (σ i : ℕ) = if (i : ℕ) < 4 then 2 * (i : ℕ) else 2 * i - 7

/-- A map that `s` does not change is constant on each cycle. -/
theorem eq_of_sameCycle {X C : Type*} {s : Equiv.Perm X} {f : X → C} (h : ∀ x, f (s x) = f x)
    {x y : X} (hxy : s.SameCycle x y) : f x = f y := by
  have hz : ∀ (i : ℤ) (x : X), f ((s ^ i) x) = f x := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => intro x; rw [zpow_add_one, Equiv.Perm.mul_apply, ih, h]
    | pred i ih =>
      intro x
      rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, ← h (s⁻¹ x), ← Equiv.Perm.mul_apply,
        mul_inv_cancel, Equiv.Perm.one_apply]
  obtain ⟨i, rfl⟩ := hxy
  exact (hz i x).symm

/-- To give a map that `s` does not change is to give one colour for each cycle. -/
def invariantEquiv {X : Type*} (C : Type*) (s : Equiv.Perm X) :
    {f : X → C // ∀ x, f (s x) = f x} ≃ (Quotient (Equiv.Perm.SameCycle.setoid s) → C) where
  toFun f := Quotient.lift f.1 fun _ _ h => eq_of_sameCycle f.2 h
  invFun g := ⟨fun x => g (Quotient.mk _ x), fun x =>
    congrArg g (Quotient.sound (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl s x)))⟩
  left_inv _ := rfl
  right_inv g := by
    funext q
    induction q using Quotient.inductionOn
    rfl

/-- The number of maps that `s` does not change. -/
theorem card_invariant {X C : Type*} [Finite X] (s : Equiv.Perm X) :
    Nat.card {f : X → C // ∀ x, f (s x) = f x} = Nat.card C ^ cycles s := by
  have : Finite (Quotient (Equiv.Perm.SameCycle.setoid s)) := Quotient.finite _
  rw [Nat.card_congr (invariantEquiv C s), Nat.card_fun, cycles]

/-- The number of the circle on which a place lies: `0` alone, `1, 2, 4`, `3, 6, 5`, `7` alone. -/
def circle : Fin 8 → Fin 4 := ![0, 1, 1, 2, 1, 2, 2, 3]

/-- The perfect shuffle of 8 cards has four cycles. -/
theorem cycles_shuffle {σ : Equiv.Perm (Fin 8)} (hσ : IsShuffle σ) : cycles σ = 4 := by
  have h : ∀ i, σ i = ![0, 2, 4, 6, 1, 3, 5, 7] i := by
    intro i
    apply Fin.ext
    rw [hσ i]
    revert i
    decide
  have hc : ∀ i, circle (σ i) = circle i := by
    intro i
    rw [h i]
    revert i
    decide
  have step : ∀ i, σ.SameCycle i (![0, 2, 4, 6, 1, 3, 5, 7] i) := fun i => ⟨1, by simp [h i]⟩
  have s12 : σ.SameCycle 1 2 := step 1
  have s24 : σ.SameCycle 2 4 := step 2
  have s36 : σ.SameCycle 3 6 := step 3
  have s65 : σ.SameCycle 6 5 := step 6
  have rep : ∀ i, σ.SameCycle (![0, 1, 3, 7] (circle i)) i := by
    intro i
    fin_cases i
    · exact .refl _ _
    · exact .refl _ _
    · exact s12
    · exact .refl _ _
    · exact s12.trans s24
    · exact s36.trans s65
    · exact s36
    · exact .refl _ _
  let g : Quotient (Equiv.Perm.SameCycle.setoid σ) → Fin 4 :=
    Quotient.lift circle fun _ _ h => eq_of_sameCycle hc h
  have hg : Function.Bijective g := by
    constructor
    · intro q r
      induction q using Quotient.inductionOn with | _ i
      induction r using Quotient.inductionOn with | _ j
      intro hij
      have hij' : circle i = circle j := hij
      have hi := rep i
      rw [hij'] at hi
      exact Quotient.sound (hi.symm.trans (rep j))
    · intro c
      refine ⟨Quotient.mk _ (![0, 1, 3, 7] c), ?_⟩
      change circle (![0, 1, 3, 7] c) = c
      revert c
      decide
  rw [cycles, Nat.card_eq_of_bijective g hg, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The claim `m3`. -/
theorem certificate :
    -- the number of maps `f` with `f (s x) = f x` for all `x`, into a finite set of colours
    (∀ (X : Type*) [Finite X] (C : Type*) [Finite C] (s : Equiv.Perm X),
      Nat.card {f : X → C // ∀ x, f (s x) = f x} = Nat.card C ^ cycles s) ∧
    -- the shuffle of 8 cards is a permutation, with four cycles, and with two colours there are 16
    (∃ σ : Equiv.Perm (Fin 8), IsShuffle σ) ∧
    (∀ σ : Equiv.Perm (Fin 8), IsShuffle σ → cycles σ = 4 ∧
      ∀ (C : Type*), Nat.card C = 2 →
        Nat.card {f : Fin 8 → C // ∀ i, f (σ i) = f i} = 16) := by
  refine ⟨fun X _ C _ s => card_invariant s, ?_, fun σ hσ => ⟨cycles_shuffle hσ, fun C hC => ?_⟩⟩
  · exact ⟨⟨![0, 2, 4, 6, 1, 3, 5, 7], ![0, 4, 1, 5, 2, 6, 3, 7], by decide, by decide⟩, by
      unfold IsShuffle; decide⟩
  · rw [card_invariant, cycles_shuffle hσ, hC]
    rfl

end Arche.Developments.EightShuffles.Claim3
