import Mathlib.Logic.Equiv.Basic

set_option autoImplicit false

namespace Arche.Developments.EachItsOwn.Claim1

/-!
Certificate for the claim `m1` of `dev.logic.objects.dependent.each-its-own`, stated in the section
"Each answer in its own type". The product of a family `B` is Lean's `(x : A) → B x` and the sum is
`Σ x : A, B x`.
-/

universe u v w

/-- `L(n)`: the lists of exactly `n` names. -/
abbrev L (Name : Type u) (n : ℕ) : Type u := {l : List Name // l.length = n}

/-- The rule for natural numbers: from `c` in `C(0)` and the ways from `C(n)` to `C(n + 1)` a function
in `∏ n, C(n)`. The family may consist of types or of statements. -/
def rec' {C : ℕ → Sort v} (c : C 0) (step : ∀ n, C n → C (n + 1)) : (n : ℕ) → C n
  | 0 => c
  | n + 1 => step n (rec' c step n)

/-- The first `n` names of an endless supply `w 0, w 1, ...`, made by recursion. -/
def firstNames {Name : Type u} (w : ℕ → Name) : (n : ℕ) → L Name n :=
  rec' ⟨[], rfl⟩ fun n l => ⟨l.1 ++ [w n], by rw [List.length_append, l.2]; rfl⟩

/-- The claim `m1`. -/
theorem certificate :
    -- if `B(x)` is the same type `B` for all `x`, the product is the function type,
    (∀ (A : Type u) (B : Type v), ((x : A) → (fun _ : A => B) x) = (A → B)) ∧
    -- and the sum is the pair type, with the same pairs and the same projections
    (∀ (A : Type u) (B : Type v), ∃ e : (Σ x : A, (fun _ : A => B) x) ≃ A × B,
      (∀ a b, e ⟨a, b⟩ = (a, b)) ∧ ∀ p, (e p).1 = p.1 ∧ (e p).2 = p.2) ∧
    -- the sum is the total space: over `a` stands the column `B(a)`,
    (∀ (A : Type u) (B : A → Type v) (a : A),
      ∃ e : B a ≃ {p : Σ x : A, B x // p.1 = a}, ∀ b, (e b).1 = ⟨a, b⟩) ∧
    -- and each picture `π : E → A` over `A` is the sum of its columns, with the first projection
    (∀ (A : Type u) (E : Type v) (π : E → A),
      ∃ e : (Σ a : A, {p : E // π p = a}) ≃ E, ∀ q, π (e q) = q.1) ∧
    -- the elements of the product are the sections of the projection of the sum
    (∀ (A : Type u) (B : A → Type v),
      ∃ e : ((x : A) → B x) ≃ {s : A → Σ x : A, B x // ∀ x, (s x).1 = x},
        ∀ f x, (e f).1 x = ⟨x, f x⟩) ∧
    -- the rule of recursion, for types and for statements
    (∀ (C : ℕ → Sort w) (c : C 0) (step : ∀ n, C n → C (n + 1)),
      ∃ r : (n : ℕ) → C n, r 0 = c ∧ ∀ n, r (n + 1) = step n (r n)) ∧
    -- a function that gives a list of length `n` for every `n`, made by recursion from a supply of
    -- names: the empty list for `0`, and one more name at each step
    (∀ (Name : Type u) (w : ℕ → Name), ∃ f : (n : ℕ) → L Name n,
      (f 0).1 = [] ∧ ∀ n, (f (n + 1)).1 = (f n).1 ++ [w n]) ∧
    -- all the lists together, each with its length, form the sum of the `L(n)`
    (∀ Name : Type u, ∃ e : (Σ n, L Name n) ≃ List Name, ∀ p, e p = p.2.1 ∧ (e p).length = p.1) := by
  refine ⟨fun _ _ => rfl, fun A B => ⟨Equiv.sigmaEquivProd A B, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩⟩,
    fun A B a => ⟨⟨fun b => ⟨⟨a, b⟩, rfl⟩, fun p => p.2 ▸ p.1.2, fun _ => rfl, ?_⟩, fun _ => rfl⟩,
    fun A E π => ⟨Equiv.sigmaFiberEquiv π, fun q => q.2.2⟩,
    fun A B => ⟨⟨fun f => ⟨fun x => ⟨x, f x⟩, fun _ => rfl⟩, fun s x => s.2 x ▸ (s.1 x).2,
      fun _ => rfl, ?_⟩, fun _ _ => rfl⟩,
    fun C c step => ⟨rec' c step, rfl, fun _ => rfl⟩,
    fun Name w => ⟨firstNames w, rfl, fun _ => rfl⟩,
    fun Name => ⟨Equiv.sigmaFiberEquiv List.length, fun p => ⟨rfl, p.2.2⟩⟩⟩
  · rintro ⟨⟨a, b⟩, rfl⟩; rfl
  · rintro ⟨s, hs⟩
    refine Subtype.ext (funext fun x => ?_)
    have key : ∀ (p : Σ x : A, B x) (h : p.1 = x), (⟨x, h ▸ p.2⟩ : Σ x : A, B x) = p := by
      rintro ⟨a, b⟩ rfl; rfl
    exact key (s x) (hs x)

end Arche.Developments.EachItsOwn.Claim1
