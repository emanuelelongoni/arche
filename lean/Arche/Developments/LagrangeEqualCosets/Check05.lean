import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin

set_option autoImplicit false

namespace Arche.Developments.LagrangeEqualCosets.Check05

/-!
Certificate for the check `dev.grp.cosets.lagrange.equal-cosets.check-05`.

If every non-empty fibre of a map `f : X → Y` of finite sets has exactly `m` elements, then
`|X| = m · |f(X)|`, so `m ∣ |X|`. The wrong options are refuted by two explicit maps from
`Fin 2` to `Fin 3`: an injection with `m = 1` and the constant map `0` with `m = 2`.
-/

/-- Splitting `X` into the fibres over the range of `f`. -/
def fibreEquiv {X Y : Type} (f : X → Y) :
    X ≃ Σ y : Set.range f, {x // f x = y.1} where
  toFun x := ⟨⟨f x, x, rfl⟩, ⟨x, rfl⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨y, hy⟩, ⟨x, hx⟩⟩
    dsimp only at hx
    subst hx
    rfl

/-- Blanks 1 and 2, correct options: `|X| = m · |f(X)|` and `m ∣ |X|`. -/
theorem key {X Y : Type} [Finite X] [Finite Y] (f : X → Y) (m : ℕ)
    (h : ∀ y ∈ Set.range f, Nat.card {x // f x = y} = m) :
    Nat.card X = m * Nat.card (Set.range f) ∧ m ∣ Nat.card X := by
  have hX : Nat.card X = m * Nat.card (Set.range f) := by
    classical
    let _ : Fintype (Set.range f) := Fintype.ofFinite _
    rw [Nat.card_congr (fibreEquiv f), Nat.card_sigma]
    have : ∀ y : Set.range f, Nat.card {x // f x = y.1} = m := fun y => h y.1 y.2
    simp only [this, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]
    rw [mul_comm]
    rfl
  exact ⟨hX, ⟨_, hX⟩⟩

/-- The injection `Fin 2 → Fin 3`, `i ↦ i`. -/
theorem inj_hyp :
    ∀ y ∈ Set.range (fun i : Fin 2 => (⟨i.1, by omega⟩ : Fin 3)),
      Nat.card {x : Fin 2 // (fun i : Fin 2 => (⟨i.1, by omega⟩ : Fin 3)) x = y} = 1 := by
  rintro y ⟨a, rfl⟩
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩, ⟨⟨a, rfl⟩⟩⟩
  have : u = v := by
    apply Fin.ext
    have := congrArg Fin.val (hu.trans hv.symm)
    simpa using this
  subst this; rfl

/-- The constant map `0`, with `m = 2`. -/
theorem const_hyp :
    ∀ y ∈ Set.range (fun _ : Fin 2 => (0 : Fin 3)),
      Nat.card {x : Fin 2 // (fun _ : Fin 2 => (0 : Fin 3)) x = y} = 2 := by
  rintro y ⟨a, rfl⟩
  simp [Nat.card_eq_fintype_card]

/-- The range of the constant map has one element. -/
theorem const_range :
    Nat.card (Set.range (fun _ : Fin 2 => (0 : Fin 3))) = 1 := by
  have : Set.range (fun _ : Fin 2 => (0 : Fin 3)) = {0} := by
    ext z; simp
  rw [this]
  simp

/-- All checks. -/
theorem certificate :
    (∀ (X Y : Type) [Finite X] [Finite Y] (f : X → Y) (m : ℕ),
      (∀ y ∈ Set.range f, Nat.card {x // f x = y} = m) →
        Nat.card X = m * Nat.card (Set.range f) ∧ m ∣ Nat.card X) ∧
    ((∀ y ∈ Set.range (fun i : Fin 2 => (⟨i.1, by omega⟩ : Fin 3)),
        Nat.card {x : Fin 2 // (fun i : Fin 2 => (⟨i.1, by omega⟩ : Fin 3)) x = y} = 1) ∧
      Nat.card (Fin 2) ≠ 1 * Nat.card (Fin 3)) ∧
    ((∀ y ∈ Set.range (fun _ : Fin 2 => (0 : Fin 3)),
        Nat.card {x : Fin 2 // (fun _ : Fin 2 => (0 : Fin 3)) x = y} = 2) ∧
      Nat.card (Fin 2) ≠ 2 * Nat.card (Fin 2)) ∧
    ((∀ y ∈ Set.range (fun _ : Fin 2 => (0 : Fin 3)),
        Nat.card {x : Fin 2 // (fun _ : Fin 2 => (0 : Fin 3)) x = y} = 2) ∧
      ¬ (2 ∣ Nat.card (Fin 3)) ∧
      Nat.card (Set.range (fun _ : Fin 2 => (0 : Fin 3))) = 1 ∧
      ¬ (2 ∣ Nat.card (Set.range (fun _ : Fin 2 => (0 : Fin 3))))) := by
  refine ⟨fun X Y _ _ f m h => key f m h, ⟨inj_hyp, ?_⟩, ⟨const_hyp, ?_⟩,
    ⟨const_hyp, ?_, const_range, ?_⟩⟩
  · simp
  · simp
  · simp
  · rw [const_range]; omega


end Arche.Developments.LagrangeEqualCosets.Check05
