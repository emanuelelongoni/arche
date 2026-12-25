import Arche.Lessons.First.W2Laws.NormalForms
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

namespace Arche.Developments.NothingEqual.Claim4

/-!
Certificate for the claim `m4` of `dev.alg.laws.free-unique.nothing-equal-without-reason`, stated in
the problem "One key with one place".

An algebra is a set `A`, possibly empty, with a map `s : A → A`. A homomorphism from `(F, f)` to
`(A, s)` is a map `h` with `h (f p) = s (h p)` for all `p`.
-/

universe u v

/-- `h` is a homomorphism between two sets with a map to themselves. -/
def IsHom {F : Type u} {A : Type v} (f : F → F) (s : A → A) (h : F → A) : Prop :=
  ∀ p, h (f p) = s (h p)

/-- With the law `s (s (s y)) = y` the number of steps matters only modulo 3. -/
theorem iterate_mod {A : Type v} (s : A → A) (law : ∀ y, s (s (s y)) = y) (n : ℕ) (y : A) :
    s^[n % 3] y = s^[n] y := by
  have three : s^[3] = id := funext law
  conv_rhs => rw [← Nat.mod_add_div n 3, Function.iterate_add_apply, Function.iterate_mul, three,
    Function.iterate_id, id]

/-- One circle with three elements for each letter is free among the algebras with the law. -/
theorem circles {X : Type u} {A : Type v} (s : A → A) (law : ∀ y, s (s (s y)) = y) (a : X → A) :
    ∃! h : X × ZMod 3 → A, IsHom (fun p => (p.1, p.2 + 1)) s h ∧ ∀ x, h (x, 0) = a x := by
  refine ⟨fun p => s^[p.2.val] (a p.1), ⟨fun p => ?_, fun _ => rfl⟩, ?_⟩
  · have e : (p.2 + 1).val = (p.2.val + 1) % 3 := ZMod.val_add p.2 1
    change s^[(p.2 + 1).val] (a p.1) = s (s^[p.2.val] (a p.1))
    rw [e, iterate_mod s law, Function.iterate_succ_apply']
  · rintro g ⟨hg, h0⟩
    have key : ∀ (x : X) (n : ℕ), g (x, (n : ZMod 3)) = s^[n] (a x) := by
      intro x n
      induction n with
      | zero => simpa using h0 x
      | succ n ih => rw [Nat.cast_succ, Function.iterate_succ_apply', ← ih]; exact hg (x, _)
    funext ⟨x, k⟩
    have := key x k.val
    rwa [ZMod.natCast_zmod_val] at this

/-- The claim `m4`. -/
theorem certificate :
    -- the pairs `(x, k)` with `f(x, k) = (x, k + 1)` are free on the `(x, 0)`
    (∀ (X : Type u) (A : Type v) (s : A → A) (a : X → A),
      ∃! h : X × ℕ → A, IsHom (fun p => (p.1, p.2 + 1)) s h ∧ ∀ x, h (x, 0) = a x) ∧
    -- on one letter: `0, 1, 2, …` with `f(k) = k + 1` and the generator `0`
    (∀ (A : Type v) (s : A → A) (a : A), ∃! h : ℕ → A, IsHom (fun k => k + 1) s h ∧ h 0 = a) ∧
    -- the pairs with `k` modulo 3 satisfy the law, and they are free on the `(x, 0)` in the class of
    -- the algebras with the law
    ((∀ (X : Type u) (p : X × ZMod 3), ((p.1, p.2 + 1 + 1 + 1) : X × ZMod 3) = p) ∧
      ∀ (X : Type u) (A : Type v) (s : A → A), (∀ y, s (s (s y)) = y) → ∀ a : X → A,
        ∃! h : X × ZMod 3 → A, IsHom (fun p => (p.1, p.2 + 1)) s h ∧ ∀ x, h (x, 0) = a x) ∧
    -- for `n` letters there are `3n` elements
    (∀ (X : Type u) [Finite X], Nat.card (X × ZMod 3) = 3 * Nat.card X) ∧
    -- to the integers with `f(a) = 2a + 1` there is exactly one homomorphism with `0 ↦ 5`
    (∃! h : ℕ → ℤ, IsHom (fun k => k + 1) (fun a => 2 * a + 1) h ∧ h 0 = 5) ∧
    -- and the solutions of the recursion are exactly these homomorphisms
    (∀ a : ℕ → ℤ, (a 0 = 5 ∧ ∀ k, a (k + 1) = 2 * a k + 1) ↔
      (IsHom (fun k => k + 1) (fun a => 2 * a + 1) a ∧ a 0 = 5)) := by
  have one : ∀ (A : Type v) (s : A → A) (a : A),
      ∃! h : ℕ → A, IsHom (fun k => k + 1) s h ∧ h 0 = a :=
    fun A s a => Arche.Lessons.First.W2Laws.NormalForms.unary_one s a
  refine ⟨fun X A s a => ?_, one, ⟨?_, fun X A s law a => circles s law a⟩, ?_,
    Arche.Lessons.First.W2Laws.NormalForms.unary_one (fun a : ℤ => 2 * a + 1) 5,
    fun a => and_comm⟩
  · simpa only [IsHom, Prod.forall] using Arche.Lessons.First.W2Laws.NormalForms.unary s a
  · rintro X ⟨x, k⟩
    have : ∀ k : ZMod 3, k + 1 + 1 + 1 = k := by decide
    exact Prod.ext rfl (this k)
  · intro X _
    rw [Nat.card_prod, Nat.card_zmod, mul_comm]

end Arche.Developments.NothingEqual.Claim4
