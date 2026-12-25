import Arche.Developments.AskTheIdentity.Claim1
import Arche.Lessons.First.W3Maps.KnownByMaps
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.AskTheIdentity

/-!
Certificates for the drills of
`library/drills/dev.cat.maps.known-by-maps.ask-the-identity.yaml`.

`C n` is the cyclic group with `n` elements, written as a product. The integers with addition are
`Multiplicative ℤ`, and the pairs of integers are `Multiplicative (ℤ × ℤ)`. In a category `f ≫ g` is
first `f`, then `g`, so the `g ∘ f` of the text. `Nat.card S` is the number of elements of a finite `S`.
-/

open CategoryTheory
open Arche.Developments.AskTheIdentity.Claim1 (C from_integers from_cyclic two_elements)

universe u v

/-! ### What can one learn by counting maps? -/

/-- The number `N A`, told for a hidden finite set `A`, always tells the number of elements of `A`. -/
def TellsSize (N : Type u → ℕ) : Prop :=
  ∀ (A B : Type u) [Finite A] [Finite B], N A = N B → Nat.card A = Nat.card B

/-- If the number is the same for all finite sets, one does not learn the size. -/
theorem not_tellsSize {N : Type u → ℕ} {k : ℕ} (h : ∀ (A : Type u) [Finite A], N A = k) :
    ¬ TellsSize N := fun t => by
  have := t PUnit (ULift Bool) ((h _).trans (h _).symm)
  simp at this

/-- Drill `dev.cat.maps.known-by-maps.ask-the-identity/hidden-set`, where `X` is any set with the number of
elements that the option names. The maps from the empty set (option 0) and the maps to a set with one
element (option 3) do not tell the size: there is always exactly one. The maps from a set with one or two
elements and the maps to a set with two elements (options 1, 2 and 4) tell it: there are `|A|`, `|A|²` and
`2^|A|`. -/
theorem hidden_set :
    (∀ X : Type v, Nat.card X = 0 → Finite X →
      ¬ TellsSize.{u} (fun A => Nat.card (X → A)) ∧
        ∀ (A : Type u) [Finite A], Nat.card (X → A) = 1) ∧
    (∀ X : Type v, Nat.card X = 1 →
      TellsSize.{u} (fun A => Nat.card (X → A)) ∧
        ∀ (A : Type u) [Finite A], Nat.card (X → A) = Nat.card A) ∧
    (∀ X : Type v, Nat.card X = 2 →
      TellsSize.{u} (fun A => Nat.card (X → A)) ∧
        ∀ (A : Type u) [Finite A], Nat.card (X → A) = Nat.card A ^ 2) ∧
    (∀ X : Type v, Nat.card X = 1 →
      ¬ TellsSize.{u} (fun A => Nat.card (A → X)) ∧
        ∀ (A : Type u) [Finite A], Nat.card (A → X) = 1) ∧
    (∀ X : Type v, Nat.card X = 2 →
      TellsSize.{u} (fun A => Nat.card (A → X)) ∧
        ∀ (A : Type u) [Finite A], Nat.card (A → X) = 2 ^ Nat.card A) := by
  have into : ∀ (X : Type v) [Finite X] (A : Type u) [Finite A],
      Nat.card (X → A) = Nat.card A ^ Nat.card X := fun X _ A _ => Nat.card_fun
  have outof : ∀ (X : Type v) (A : Type u) [Finite A],
      Nat.card (A → X) = Nat.card X ^ Nat.card A := fun X A _ => Nat.card_fun
  refine ⟨fun X h _ => ?_, fun X h => ?_, fun X h => ?_, fun X h => ?_, fun X h => ?_⟩
  · have e : ∀ (A : Type u) [Finite A], Nat.card (X → A) = 1 := fun A _ => by
      rw [into, h, pow_zero]
    exact ⟨not_tellsSize e, e⟩
  · have := Nat.finite_of_card_ne_zero (h.trans_ne one_ne_zero)
    have e : ∀ (A : Type u) [Finite A], Nat.card (X → A) = Nat.card A := fun A _ => by
      rw [into, h, pow_one]
    exact ⟨fun A B _ _ hAB => (e A).symm.trans (hAB.trans (e B)), e⟩
  · have := Nat.finite_of_card_ne_zero (h.trans_ne two_ne_zero)
    have e : ∀ (A : Type u) [Finite A], Nat.card (X → A) = Nat.card A ^ 2 := fun A _ => by
      rw [into, h]
    exact ⟨fun A B _ _ hAB =>
      Nat.pow_left_injective two_ne_zero ((e A).symm.trans (hAB.trans (e B))), e⟩
  · have e : ∀ (A : Type u) [Finite A], Nat.card (A → X) = 1 := fun A _ => by
      rw [outof, h, one_pow]
    exact ⟨not_tellsSize e, e⟩
  · have e : ∀ (A : Type u) [Finite A], Nat.card (A → X) = 2 ^ Nat.card A := fun A _ => by
      rw [outof, h]
    exact ⟨fun A B _ _ hAB =>
      Nat.pow_right_injective le_rfl ((e A).symm.trans (hAB.trans (e B))), e⟩

/-- The numbers of homomorphisms from `X` to `C 8`, to `C 4 × C 2` and to `C 2 × C 2 × C 2`. -/
noncomputable def counts (X : Type*) [Group X] : Fin 3 → ℕ :=
  ![Nat.card (X →* C 8), Nat.card (X →* C 4 × C 2), Nat.card (X →* C 2 × C 2 × C 2)]

/-- The number of homomorphisms from `X` tells the hidden group in every case: the three numbers are
different from each other. -/
def TellsGroup (X : Type*) [Group X] : Prop := Function.Injective (counts X)

/-- From the cyclic group with `n` elements there are as many homomorphisms as `x` with `x ^ n = 1`. -/
theorem card_from_cyclic (n : ℕ) (G : Type*) [Group G] :
    Nat.card (C n →* G) = Nat.card {x : G // x ^ n = 1} := by
  rw [← Nat.card_univ]
  exact Nat.card_congr ((from_cyclic n G).equiv _)

/-- Drill `dev.cat.maps.known-by-maps.ask-the-identity/which-to-ask`. The integers (option 0), `C 4`
(option 2) and `C 8` (option 3) do not tell the hidden group in every case, `C 2` (option 1) and `C 2 × C 2`
(option 4) do. The numbers are `8, 8, 8`, then `2, 4, 8`, then `4, 8, 8`, then `8, 8, 8`, then
`4, 16, 64`. -/
theorem which_to_ask :
    (¬ TellsGroup (Multiplicative ℤ) ∧ TellsGroup (C 2) ∧ ¬ TellsGroup (C 4) ∧ ¬ TellsGroup (C 8) ∧
      TellsGroup (C 2 × C 2)) ∧
    counts (Multiplicative ℤ) = ![8, 8, 8] ∧ counts (C 2) = ![2, 4, 8] ∧
    counts (C 4) = ![4, 8, 8] ∧ counts (C 8) = ![8, 8, 8] ∧ counts (C 2 × C 2) = ![4, 16, 64] := by
  have h0 : counts (Multiplicative ℤ) = ![8, 8, 8] := by
    simp only [counts, Nat.card_congr (Equiv.ofBijective _ (from_integers _)),
      Nat.card_eq_fintype_card]
    decide
  have two : Nat.card (C 2 →* C 8) = 2 ∧ Nat.card (C 2 →* C 4 × C 2) = 4 ∧
      Nat.card (C 2 →* C 2 × C 2 × C 2) = 8 := by
    simp only [card_from_cyclic, Nat.card_eq_fintype_card]
    decide
  have h1 : counts (C 2) = ![2, 4, 8] := by simp only [counts, two]
  have h2 : counts (C 4) = ![4, 8, 8] := by
    simp only [counts, card_from_cyclic, Nat.card_eq_fintype_card]
    decide
  have h3 : counts (C 8) = ![8, 8, 8] := by
    simp only [counts, card_from_cyclic, Nat.card_eq_fintype_card]
    decide
  have square : ∀ (G : Type) [CommGroup G],
      Nat.card (C 2 × C 2 →* G) = Nat.card (C 2 →* G) * Nat.card (C 2 →* G) := fun G _ => by
    rw [← Nat.card_prod]
    exact Nat.card_congr
      { toFun := fun f => (f.comp (MonoidHom.inl _ _), f.comp (MonoidHom.inr _ _))
        invFun := fun p => p.1.coprod p.2
        left_inv := fun f => MonoidHom.coprod_unique f
        right_inv := fun p => Prod.ext (MonoidHom.coprod_comp_inl _ _)
          (MonoidHom.coprod_comp_inr _ _) }
  have h4 : counts (C 2 × C 2) = ![4, 16, 64] := by simp only [counts, square, two]
  refine ⟨?_, h0, h1, h2, h3, h4⟩
  simp only [TellsGroup, h0, h1, h2, h3, h4]
  decide

/-! ### Can one see the difference from here? -/

/-- Whatever the groups `A` and `B` and the different homomorphisms `f` and `g` from `A` to `B` are, there
is a homomorphism `x : X → A` with `f ∘ x ≠ g ∘ x`. -/
def SeesAll (X : Type v) [Group X] : Prop :=
  ∀ (A B : Type u) [Group A] [Group B] (f g : A →* B), f ≠ g → ∃ x : X →* A, f.comp x ≠ g.comp x

/-- If `X` has only the trivial homomorphism to the integers, then it does not always see the difference. -/
theorem not_seesAll {X : Type v} [Group X]
    (h : ∀ (x : X →* Multiplicative (ULift.{u} ℤ)) (t : X), x t = 1) : ¬ SeesAll.{u} X := fun s => by
  have ne : MonoidHom.id (Multiplicative (ULift.{u} ℤ)) ≠ 1 := fun e => by
    have := DFunLike.congr_fun e (Multiplicative.ofAdd ⟨1⟩)
    have := congrArg (fun a => a.toAdd.down) this
    exact absurd this (by decide : (1 : ℤ) ≠ 0)
  obtain ⟨x, hx⟩ := s _ _ _ _ ne
  exact hx (MonoidHom.ext fun t => h x t)

/-- Drill `dev.cat.maps.known-by-maps.ask-the-identity/tell-apart`. A group with one element (option 0) and
a group with two elements (option 2) do not see the difference in every case: they have only the trivial
homomorphism to the integers. The integers (option 1) and the pairs of integers (option 3) always see it,
and for `A` itself (option 4) the identity does it. -/
theorem tell_apart :
    (∀ (X : Type v) [Group X], Nat.card X = 1 → ¬ SeesAll.{u} X) ∧
    SeesAll.{u} (Multiplicative ℤ) ∧
    (∀ (X : Type v) [Group X], Nat.card X = 2 → ¬ SeesAll.{u} X) ∧
    SeesAll.{u} (Multiplicative (ℤ × ℤ)) ∧
    (∀ (A B : Type u) [Group A] [Group B] (f g : A →* B), f ≠ g →
      f.comp (MonoidHom.id A) ≠ g.comp (MonoidHom.id A)) := by
  have differ : ∀ {A B : Type u} [Group A] [Group B] {f g : A →* B}, f ≠ g → ∃ a, f a ≠ g a :=
    fun h => by
      by_contra! k
      exact h (MonoidHom.ext k)
  refine ⟨fun X _ hX => not_seesAll fun x t => ?_, fun A B _ _ f g h => ?_,
    fun X _ hX => not_seesAll fun x t => ?_, fun A B _ _ f g h => ?_, fun A B _ _ f g h => h⟩
  · have := (Nat.card_eq_one_iff_unique.mp hX).1
    rw [Subsingleton.elim t 1, map_one]
  · obtain ⟨a, ha⟩ := differ h
    refine ⟨zpowersHom A a, fun e => ha ?_⟩
    simpa using DFunLike.congr_fun e (Multiplicative.ofAdd 1)
  · have ht : t * t = 1 := by rw [← sq, ← hX, pow_card_eq_one']
    have h2 : x t * x t = 1 := by rw [← map_mul, ht, map_one]
    have h3 : (x t).toAdd.down + (x t).toAdd.down = 0 := congrArg (fun a => a.toAdd.down) h2
    apply Multiplicative.toAdd.injective
    apply ULift.down_injective
    change (x t).toAdd.down = 0
    omega
  · obtain ⟨a, ha⟩ := differ h
    refine ⟨(zpowersHom A a).comp (AddMonoidHom.toMultiplicative (AddMonoidHom.fst ℤ ℤ)),
      fun e => ha ?_⟩
    simpa using DFunLike.congr_fun e (Multiplicative.ofAdd (1, 0))

/-! ### Does the rule respect composition? -/

/-- A rule that turns every function `x : X → ℝ` into a function `τ X x : X → ℝ` respects composition on the
non-empty finite sets: `τ(x ∘ h) = τ(x) ∘ h` for all maps `h : Y → X` between them. -/
def Respects (τ : ∀ X : Type u, (X → ℝ) → X → ℝ) : Prop :=
  ∀ (X Y : Type u) [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] (h : Y → X) (x : X → ℝ),
    τ Y (x ∘ h) = τ X x ∘ h

/-- On a finite set that is not empty, `⨅ i, x i` is the smallest value of `x`. -/
theorem least (X : Type u) [Finite X] [Nonempty X] (x : X → ℝ) :
    IsLeast (Set.range x) (⨅ i, x i) :=
  ⟨exists_eq_ciInf_of_finite, by rintro _ ⟨i, rfl⟩; exact ciInf_le (Set.finite_range x).bddBelow i⟩

/-- Drill `dev.cat.maps.known-by-maps.ask-the-identity/which-rules`. To add `1`, to square and to replace by
`0` (options 0, 2 and 4) respect composition. To subtract the smallest value (option 1) and to multiply by
the number of elements (option 3) do not. The first conjunct says that `⨅ i, x i` is the smallest value of
`x` when `X` is finite and not empty. The last one is the example of the explanation: `x = 0, 1` on two
points, and `h` sends a single point to the one with value `1`. One way gives `0`, the other `1`; and for
the other rule `1` and `2`. -/
theorem which_rules :
    (∀ (X : Type u) [Finite X] [Nonempty X] (x : X → ℝ), IsLeast (Set.range x) (⨅ i, x i)) ∧
    Respects.{u} (fun _ x p => x p + 1) ∧
    ¬ Respects.{u} (fun _ x p => x p - ⨅ i, x i) ∧
    Respects.{u} (fun _ x p => x p ^ 2) ∧
    ¬ Respects.{u} (fun X x p => x p * Nat.card X) ∧
    Respects.{u} (fun _ _ _ => 0) ∧
    (let x : Fin 2 → ℝ := ![0, 1]
     let h : Fin 1 → Fin 2 := fun _ => 1
     ((x ∘ h) 0 - ⨅ i, (x ∘ h) i = 0 ∧ x (h 0) - ⨅ i, x i = 1) ∧
      (x ∘ h) 0 * Nat.card (Fin 1) = 1 ∧ x (h 0) * Nat.card (Fin 2) = 2) := by
  let x : ULift.{u} (Fin 2) → ℝ := fun i => (i.down : ℕ)
  let h : PUnit.{u + 1} → ULift.{u} (Fin 2) := fun _ => ⟨1⟩
  refine ⟨least, fun _ _ _ _ _ _ _ _ => rfl, fun r => ?_, fun _ _ _ _ _ _ _ _ => rfl, fun r => ?_,
    fun _ _ _ _ _ _ _ _ => rfl, ?_⟩
  · have e := congrFun (r _ _ h x) PUnit.unit
    have min : ⨅ i, x i = 0 := by
      refine (least _ x).unique ⟨⟨⟨0⟩, by simp [x]⟩, ?_⟩
      rintro _ ⟨i, rfl⟩
      exact Nat.cast_nonneg _
    simp only [Function.comp, min] at e
    norm_num [x, h] at e
  · have e := congrFun (r _ _ h x) PUnit.unit
    norm_num [x, h] at e
  · have min : ⨅ i, (![0, 1] : Fin 2 → ℝ) i = 0 := by
      refine (least _ _).unique ⟨⟨0, rfl⟩, ?_⟩
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> simp
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · simp
    · rw [min]
      simp
    · simp
    · simp

/-- Drill `dev.cat.maps.known-by-maps.ask-the-identity/same-divisors`. For a positive integer `n`, each of
the three descriptions holds exactly for one `n`: `12`, `20` and `6`. -/
theorem same_divisors (n : ℕ) (hn : 0 < n) :
    ((∀ x : ℕ, 0 < x → (x ∣ n ↔ x ∣ 24 ∧ x ∣ 36)) ↔ n = 12) ∧
    ((∀ x : ℕ, 0 < x → (n ∣ x ↔ 4 ∣ x ∧ 10 ∣ x)) ↔ n = 20) ∧
    ((∀ x : ℕ, 0 < x → (x ∣ n ↔ x ^ 2 ∣ 72)) ↔ n = 6) := by
  have a : ∀ x : ℕ, x ∣ 12 ↔ x ∣ 24 ∧ x ∣ 36 := fun x => (Nat.dvd_gcd_iff (m := 24) (n := 36))
  have b : ∀ x : ℕ, 20 ∣ x ↔ 4 ∣ x ∧ 10 ∣ x := fun x => by omega
  have c : ∀ x : ℕ, 0 < x → (x ∣ 6 ↔ x ^ 2 ∣ 72) := fun x hx => by
    by_cases h : x ≤ 8
    · interval_cases x <;> decide
    · refine ⟨fun k => ?_, fun k => ?_⟩
      · have := Nat.le_of_dvd (by decide) k
        omega
      · have := Nat.le_of_dvd (by decide) k
        nlinarith
  refine ⟨⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩⟩
  · exact Nat.dvd_antisymm ((a n).2 ((h n hn).1 dvd_rfl)) ((h 12 (by decide)).2 ((a 12).1 dvd_rfl))
  · rintro rfl x -
    exact a x
  · exact Nat.dvd_antisymm ((h 20 (by decide)).2 ((b 20).1 dvd_rfl)) ((b n).2 ((h n hn).1 dvd_rfl))
  · rintro rfl x -
    exact b x
  · exact Nat.dvd_antisymm ((c n hn).2 ((h n hn).1 dvd_rfl))
      ((h 6 (by decide)).2 ((c 6 (by decide)).1 dvd_rfl))
  · rintro rfl
    exact c

/-! ### Where does the tempting proof fail? -/

/-- From each object there are as many arrows to `A` as to `B`, a finite number. -/
def SameCounts {Ob : Type*} [Category Ob] (A B : Ob) : Prop :=
  ∀ X : Ob, Finite (X ⟶ A) ∧ Finite (X ⟶ B) ∧ Nat.card (X ⟶ A) = Nat.card (X ⟶ B)

/-- Drill `dev.cat.maps.known-by-maps.ask-the-identity/chosen-matchings`.
Line 0 is right in every category: such matchings `τ` exist. Line 1 only names `j = τ_A(1_A)`.
Line 2 does not follow: in some category there are `A` and `B` with these numbers for which it fails
whichever matchings were chosen, and there `A` and `B` are not isomorphic.
Lines 3 and 4 follow from the lines before them: if `τ_X(x) = j ∘ x` for all `x`, then some `i` has
`j ∘ i = 1_B`, every such `i` has `j ∘ (i ∘ j) = j ∘ 1_A` and `i ∘ j = 1_A`, and `j` is an isomorphism.
Moreover line 2 is true if the matchings respect composition. -/
theorem chosen_matchings :
    (∀ (Ob : Type u) [Category.{v} Ob] (A B : Ob), SameCounts A B →
      ∃ τ : ∀ X : Ob, (X ⟶ A) → (X ⟶ B), ∀ X, Function.Bijective (τ X)) ∧
    (∃ (Ob : Type) (_ : Category.{0} Ob) (A B : Ob), SameCounts A B ∧ ¬ Nonempty (A ≅ B) ∧
      ∀ τ : ∀ X : Ob, (X ⟶ A) → (X ⟶ B), (∀ X, Function.Bijective (τ X)) →
        ¬ ∀ (X : Ob) (x : X ⟶ A), τ X x = x ≫ τ A (𝟙 A)) ∧
    (∀ (Ob : Type u) [Category.{v} Ob] (A B : Ob) (τ : ∀ X : Ob, (X ⟶ A) → (X ⟶ B)),
      (∀ X, Function.Bijective (τ X)) → ∀ j : A ⟶ B, (∀ (X : Ob) (x : X ⟶ A), τ X x = x ≫ j) →
        (∃ i : B ⟶ A, i ≫ j = 𝟙 B) ∧
        (∀ i : B ⟶ A, i ≫ j = 𝟙 B → (j ≫ i) ≫ j = 𝟙 A ≫ j ∧ j ≫ i = 𝟙 A) ∧ IsIso j) ∧
    (∀ (Ob : Type u) [Category.{v} Ob] (A B : Ob) (τ : ∀ X : Ob, (X ⟶ A) → (X ⟶ B)),
      (∀ (X Y : Ob) (h : Y ⟶ X) (x : X ⟶ A), τ Y (h ≫ x) = h ≫ τ X x) →
        ∀ (X : Ob) (x : X ⟶ A), τ X x = x ≫ τ A (𝟙 A)) := by
  have rest : ∀ (Ob : Type u) [Category.{v} Ob] (A B : Ob) (τ : ∀ X : Ob, (X ⟶ A) → (X ⟶ B)),
      (∀ X, Function.Bijective (τ X)) → ∀ j : A ⟶ B, (∀ (X : Ob) (x : X ⟶ A), τ X x = x ≫ j) →
        (∃ i : B ⟶ A, i ≫ j = 𝟙 B) ∧
        (∀ i : B ⟶ A, i ≫ j = 𝟙 B → (j ≫ i) ≫ j = 𝟙 A ≫ j ∧ j ≫ i = 𝟙 A) ∧ IsIso j := by
    intro Ob _ A B τ bij j line
    obtain ⟨i, hi⟩ := (bij B).2 (𝟙 B)
    rw [line] at hi
    have undo : ∀ i : B ⟶ A, i ≫ j = 𝟙 B → (j ≫ i) ≫ j = 𝟙 A ≫ j ∧ j ≫ i = 𝟙 A := by
      intro i hi
      have e : (j ≫ i) ≫ j = 𝟙 A ≫ j := by
        rw [Category.assoc, hi, Category.comp_id, Category.id_comp]
      refine ⟨e, (bij A).1 ?_⟩
      rw [line, line, e]
    exact ⟨⟨i, hi⟩, undo, ⟨i, (undo i hi).2, hi⟩⟩
  refine ⟨fun Ob _ A B same => ?_, ?_, rest, fun Ob _ A B τ hτ =>
    Arche.Lessons.First.W3Maps.KnownByMaps.identityDecides hτ⟩
  · have e : ∀ X, Nonempty ((X ⟶ A) ≃ (X ⟶ B)) := fun X => by
      obtain ⟨_, _, h⟩ := same X
      exact Finite.card_eq.mp h
    exact ⟨fun X => (e X).some, fun X => (e X).some.bijective⟩
  · obtain ⟨⟨K, -, -, count, -, noIso, noRespect⟩, -⟩ :=
      Arche.Lessons.First.W3Maps.KnownByMaps.falseCounting
    refine ⟨Arche.Lessons.First.W3Maps.KnownByMaps.Two, K.toCategory, .A, .B,
      fun X => ⟨(count X .A).1, (count X .B).1, (count X .A).2.trans (count X .B).2.symm⟩, noIso,
      fun τ bij line => noRespect ⟨τ, bij, fun X Y h x => ?_⟩⟩
    let := K.toCategory
    rw [line Y, line X, Category.assoc]

end Arche.Drills.Items.AskTheIdentity
