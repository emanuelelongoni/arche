import Arche.Lessons.First.W2Sequences.Short

set_option autoImplicit false

namespace Arche.Developments.LockAndCounter.Claim2

open Arche.Lessons.First.W2Sequences.Ends Arche.Lessons.First.W2Sequences.Short

/-!
Certificate for the claim `m2` of `dev.mod.sequences.short.lock-and-counter`, stated in the box "A
submodule with its quotient, in other names" and in the two pauses after it.

The modules are left modules over any ring. For `ℤ` they are the commutative groups.
-/

section
variable {R A B C : Type*} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]

/-- If `b` goes to `c`, the elements over `c` are the `b + f(a)`, each for exactly one `a`. -/
theorem fibre (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : ShortExact f g) {b : B} {c : C} (hb : g b = c)
    (b' : B) : g b' = c ↔ ∃! a, b' = b + f a := by
  have inj := (exact_left f).mp h.1
  have e : g b' = c ↔ g (b' - b) = 0 := by rw [map_sub, hb, sub_eq_zero]
  rw [e, h.2.1.mem_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, by simp [ha], fun a' (ha' : b' = b + f a') => inj ?_⟩
    rw [ha, ha', add_sub_cancel_left]
  · rintro ⟨a, ha, -⟩
    exact ⟨a, by rw [ha, add_sub_cancel_left]⟩

/-- Over each element of `C` lie as many elements of `B` as `A` has. -/
theorem card_over (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : ShortExact f g) (c : C) :
    Nat.card {b : B // g b = c} = Nat.card A := by
  obtain ⟨b, hb⟩ := (exact_right g).mp h.2.2 c
  have gf : ∀ a, g (f a) = 0 := fun a => (h.2.1.mem_iff _).mpr ⟨a, rfl⟩
  refine (Nat.card_congr (Equiv.ofBijective
    (fun a : A => (⟨b + f a, by rw [map_add, gf, hb, add_zero]⟩ : {b : B // g b = c})) ⟨?_, ?_⟩)).symm
  · intro a a' e
    exact (exact_left f).mp h.1 (add_left_cancel (congrArg Subtype.val e))
  · rintro ⟨b', hb'⟩
    obtain ⟨a, ha, -⟩ := (fibre f g h hb b').mp hb'
    exact ⟨a, Subtype.ext ha.symm⟩

end

/-- The claim `m2`. -/
theorem certificate (R A B C : Type*) [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] [AddCommGroup C] [Module R C] :
    -- each submodule `N` gives a short exact sequence `0 → N → B → B/N → 0`
    (∀ N : Submodule R B, ShortExact N.subtype N.mkQ) ∧
    ∀ (f : A →ₗ[R] B) (g : B →ₗ[R] C), ShortExact f g →
      -- `f` is an isomorphism from `A` to `f(A)`
      (∃ α : A ≃ₗ[R] LinearMap.range f, ∀ a, (α a : B) = f a) ∧
      -- the class of `b` going to `g(b)` is an isomorphism from `B/f(A)` to `C`
      (∃ γ : (B ⧸ LinearMap.range f) ≃ₗ[R] C, ∀ b, γ ((LinearMap.range f).mkQ b) = g b) ∧
      -- if `b` goes to `c`, exactly the `b + f(a)` go to `c`, and different `a` give different ones;
      -- so over each `c` lie as many elements as `A` has
      (∀ b b' : B, g b' = g b ↔ ∃! a, b' = b + f a) ∧
      (∀ c : C, Nat.card {b : B // g b = c} = Nat.card A) ∧
      -- if `A` and `C` are finite, so is `B`, and `|B| = |A| |C|`
      (Finite A → Finite C → Finite B ∧ Nat.card B = Nat.card A * Nat.card C) ∧
      -- generators of `A`, and elements over generators of `C`, together generate `B`
      (∀ (m n : ℕ) (a : Fin m → A) (c : Fin n → C) (b : Fin n → B),
        Submodule.span R (Set.range a) = ⊤ → Submodule.span R (Set.range c) = ⊤ →
        (∀ j, g (b j) = c j) →
        Submodule.span R (Set.range (fun i => f (a i)) ∪ Set.range b) = ⊤) := by
  refine ⟨fun N => ⟨(exact_left _).mpr Subtype.val_injective,
    (Submodule.range_subtype _).trans (Submodule.ker_mkQ _).symm,
    (exact_right _).mpr (Submodule.mkQ_surjective _)⟩, fun f g h => ?_⟩
  obtain ⟨α, γ, hα, hγ⟩ := names f g h
  exact ⟨⟨α, hα⟩, ⟨γ.symm, fun b => by rw [← hγ, LinearEquiv.symm_apply_apply]⟩,
    fun b b' => fibre f g h rfl b', card_over f g h, (counting f g h).2,
    fun m n a c b => generators f g h a c b⟩

end Arche.Developments.LockAndCounter.Claim2
