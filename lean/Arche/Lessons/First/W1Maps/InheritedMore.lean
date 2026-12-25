import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
import Arche.Lessons.First.W1Maps.Composite
import Arche.Lessons.First.W1Maps.InheritedInverses

/-! Certificates for `cat.exponentials.set.proof`,
`grp.order.false-injective-self-map-is-onto.witness` and
`grp.order.false-injective-has-left-inverse.witness`. -/

set_option autoImplicit false

namespace Arche.Lessons.First.W1Maps.InheritedMore

open Function

universe u v w

/-! ### A map of two variables is a map to a set of maps -/

section TwoVariables
variable {A : Type u} {B : Type v} {C : Type w}

/-- Evaluation, `ev (h, b) = h b`. -/
def ev (p : (B → C) × B) : C := p.1 p.2

/-- Hold the first variable fixed: `a ↦ (b ↦ f (a, b))`. -/
def hold (f : A × B → C) : A → B → C := fun a b => f (a, b)

/-- cat.exponentials.set.proof, step 1. -/
theorem ev_hold (f : A × B → C) (a : A) (b : B) : ev (hold f a, b) = f (a, b) := rfl

/-- cat.exponentials.set.proof, step 2. -/
theorem eq_hold {f : A × B → C} {g' : A → B → C} (h : ∀ a b, ev (g' a, b) = f (a, b)) :
    g' = hold f := by
  funext a
  -- the maps `g' a` and `hold f a` have the same values
  have values : ∀ b, g' a b = hold f a b := fun b => (h a b).trans (ev_hold f a b).symm
  exact funext values

/-- cat.exponentials.set.proof, step 3. -/
theorem hold_bijective : Bijective (hold : (A × B → C) → A → B → C) := by
  constructor
  · -- the equation gives all values of `f` in terms of `g`
    intro f f' e
    funext ⟨a, b⟩
    calc f (a, b) = hold f a b := rfl
      _ = hold f' a b := by rw [e]
      _ = f' (a, b) := rfl
  · intro g
    exact ⟨fun p => g p.1 p.2, rfl⟩

/-- **cat.exponentials.set.proof.** For every `f` there is exactly one `g` with
`g a b = f (a, b)`, it is `a ↦ (b ↦ f (a, b))`, and `f ↦ g` is a bijection. The value `g a b` is
`ev (g a, b)` by definition. -/
theorem map_of_two_variables (A : Type u) (B : Type v) (C : Type w) :
    (∀ f : A × B → C,
      (∃! g : A → (B → C), ∀ a b, g a b = f (a, b)) ∧
      ∀ g : A → (B → C), (∀ a b, g a b = f (a, b)) ↔ g = fun a b => f (a, b)) ∧
    Bijective (fun (f : A × B → C) (a : A) (b : B) => f (a, b)) :=
  ⟨fun f => ⟨⟨hold f, ev_hold f, fun _ h => eq_hold h⟩,
    fun _ => ⟨fun h => eq_hold h, fun e a b => by rw [e]⟩⟩, hold_bijective⟩

/-- The example of `cat.exponentials.set`: addition of integers, and the value at `3`. -/
theorem addition_example :
    (∀ a : ℤ, hold (fun p : ℤ × ℤ => p.1 + p.2) a = fun b => a + b) ∧
      hold (fun p : ℤ × ℤ => p.1 + p.2) 3 = fun b => 3 + b :=
  ⟨fun _ => rfl, rfl⟩

end TwoVariables

/-! ### Doubling and halving -/

/-- `2m = 2n` gives `m = n`. -/
theorem double_injective : Injective (fun n : ℕ => 2 * n) := by
  intro m n (e : 2 * m = 2 * n)
  omega

/-- `1` is not of the form `2n`. -/
theorem double_not_surjective : ¬ Surjective (fun n : ℕ => 2 * n) := by
  intro s
  obtain ⟨n, hn⟩ := s 1
  have : 2 * n = 1 := hn
  omega

/-- `h (2n) = n`. -/
theorem half_surjective : Surjective Composite.h := fun n => ⟨2 * n, Composite.h_even n⟩

/-- `h 0 = 0 = h 1`. -/
theorem half_not_injective : ¬ Injective Composite.h := by
  intro i
  have h0 : Composite.h 0 = 0 := Composite.h_even 0
  have h1 : Composite.h 1 = 0 := Composite.h_odd 0
  exact absurd (i (h0.trans h1.symm)) (by decide)

/-- Where the argument fails: on a finite set the sizes of the fibres add up to `|X|`, and with at
most `1` in each and `0` in one of them the sum is smaller. -/
theorem finite_sum_of_fibres (X : Type u) [Fintype X] (f : X → X) :
    ∑ y, Nat.card {x // f x = y} = Nat.card X ∧
      ((∀ y, Nat.card {x // f x = y} ≤ 1) → (∃ y, Nat.card {x // f x = y} = 0) →
        ∑ y, Nat.card {x // f x = y} < Nat.card X) := by
  refine ⟨(InheritedInverses.card_eq_sum_fibres f).symm, fun le ⟨y₀, h₀⟩ => ?_⟩
  calc ∑ y, Nat.card {x // f x = y} < ∑ _y : X, 1 :=
        Finset.sum_lt_sum (fun y _ => le y) ⟨y₀, Finset.mem_univ _, by omega⟩
    _ = Nat.card X := by simp

/-- For doubling every fibre has at most one element, and the fibre over `1` is empty. -/
theorem double_fibres :
    (∀ y, Subsingleton {n : ℕ // 2 * n = y}) ∧ IsEmpty {n : ℕ // 2 * n = 1} :=
  ⟨fun _ => ⟨fun a b => Subtype.ext (double_injective (a.2.trans b.2.symm))⟩,
    ⟨fun a => by have := a.2; omega⟩⟩

/-- **grp.order.false-injective-self-map-is-onto.witness.** Doubling, halving (`m / 2` for even
`m` and `(m - 1) / 2` for odd `m`), and the failure of both halves of the claim. -/
theorem injective_self_map_not_onto :
    (Injective (fun n : ℕ => 2 * n) ∧ ¬ Surjective (fun n : ℕ => 2 * n)) ∧
    (∃ h : ℕ → ℕ, (∀ m, Even m → h m = m / 2 ∧ 2 * h m = m) ∧
      (∀ m, Odd m → h m = (m - 1) / 2 ∧ 2 * h m = m - 1) ∧
      Surjective h ∧ ¬ Injective h) ∧
    ¬ (∀ (X : Type) (f : X → X), Injective f → Surjective f) ∧
    ¬ (∀ (X : Type) (f : X → X), Surjective f → Injective f) := by
  refine ⟨⟨double_injective, double_not_surjective⟩,
    ⟨Composite.h, ?_, ?_, half_surjective, half_not_injective⟩,
    fun claim => double_not_surjective (claim ℕ _ double_injective),
    fun claim => half_not_injective (claim ℕ _ half_surjective)⟩
  · intro m hm
    obtain ⟨n, rfl⟩ := even_iff_exists_two_mul.1 hm
    rw [Composite.h_even]
    omega
  · rintro m ⟨n, rfl⟩
    rw [Composite.h_odd]
    omega

/-! ### The empty map -/

/-- There is no map from a set with an element to the empty set: the element would need a value. -/
theorem no_map_back : ¬ ∃ _g : InheritedInverses.One → Empty, True :=
  fun ⟨g, _⟩ => (g ⟨1, rfl⟩).elim

/-- **grp.order.false-injective-has-left-inverse.witness.** There is exactly one map from the empty
set to `{1}`; it is injective, `1` is not a value of it, there is no map back, so it has no left
inverse, and the general claim is false. -/
theorem injective_without_left_inverse :
    (∃! _f : Empty → {n : ℕ // n = 1}, True) ∧
    (∀ f : Empty → {n : ℕ // n = 1}, Injective f ∧ (¬ ∃ x, f x = ⟨1, rfl⟩) ∧
      ¬ ∃ g : {n : ℕ // n = 1} → Empty, g ∘ f = id) ∧
    (¬ ∃ _g : {n : ℕ // n = 1} → Empty, True) ∧
    ¬ (∀ (X Y : Type) (f : X → Y), Injective f → ∃ g : Y → X, g ∘ f = id) := by
  have inj : ∀ f : Empty → {n : ℕ // n = 1}, Injective f := fun _ x => x.elim
  have none : ∀ f : Empty → {n : ℕ // n = 1}, ¬ ∃ g : {n : ℕ // n = 1} → Empty, g ∘ f = id :=
    fun _ ⟨g, _⟩ => no_map_back ⟨g, trivial⟩
  exact ⟨⟨fun x => x.elim, trivial, fun _ _ => funext fun x => x.elim⟩,
    fun f => ⟨inj f, fun ⟨x, _⟩ => x.elim, none f⟩, no_map_back,
    fun claim => none _ (claim Empty _ (fun x => x.elim) (inj _))⟩

end Arche.Lessons.First.W1Maps.InheritedMore
