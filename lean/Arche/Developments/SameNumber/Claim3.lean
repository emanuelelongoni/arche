import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.SameNumber.Claim3

open Function

/-!
Certificate for the claim `m3` of `dev.comb.tally.rules.same-number`, stated in the section "A part as
large as the whole" and its margin note. `Infinite X` is Mathlib's word for "not finite".
-/

/-- The claim `m3`. -/
theorem certificate :
    -- `n ↦ n + 1` from `0, 1, 2, …` to `1, 2, 3, …` is bijective
    (Bijective fun n : ℕ => (⟨n + 1, by omega⟩ : {k : ℕ // 1 ≤ k})) ∧
    -- `n ↦ 2n` from the whole numbers to the even ones is bijective
    (Bijective fun n : ℕ => (⟨2 * n, by omega⟩ : {k : ℕ // k % 2 = 0})) ∧
    -- `n ↦ n + 1` from the whole numbers to themselves is injective and not surjective
    ((Injective fun n : ℕ => n + 1) ∧ ¬ Surjective fun n : ℕ => n + 1) ∧
    -- a set is infinite exactly when it is matched with a part of itself that is not everything
    (∀ X : Type*, Infinite X ↔ ∃ (S : Set X) (f : X → S), S ≠ Set.univ ∧ Bijective f) ∧
    -- the set of all `x` that do not lie in `f x` is not a value of `f`
    (∀ (X : Type*) (f : X → Set X), ¬ ∃ y, f y = {x | x ∉ f x}) := by
  refine ⟨⟨fun a b h => ?_, fun k => ?_⟩, ⟨fun a b h => ?_, fun k => ?_⟩,
    ⟨fun a b h => ?_, fun h => ?_⟩, fun X => ⟨fun hX => ?_, ?_⟩, ?_⟩
  · have := congrArg Subtype.val h; simp only at this; omega
  · have := k.2; exact ⟨k.1 - 1, Subtype.ext (by simp only; omega)⟩
  · have := congrArg Subtype.val h; simp only at this; omega
  · have := k.2; exact ⟨k.1 / 2, Subtype.ext (by simp only; omega)⟩
  · simp only at h; omega
  · obtain ⟨n, hn⟩ := h 0
    simp only at hn; omega
  · -- `x₀, x₁, x₂, …` are different elements; send each to the next, and leave the others
    classical
    let x : ℕ ↪ X := Infinite.natEmbedding X
    let f : X → X := fun y => if h : ∃ n, x n = y then x (h.choose + 1) else y
    have f1 : ∀ n, f (x n) = x (n + 1) := fun n => by
      have h : ∃ k, x k = x n := ⟨n, rfl⟩
      have h' : f (x n) = x (h.choose + 1) := by simp only [f, dite_eq_left h]
      rw [h', x.injective h.choose_spec]
    have f2 : ∀ y, (¬ ∃ n, x n = y) → f y = y := fun y h => by simp only [f, dite_eq_right h]
    have hf : Injective f := by
      intro a b hab
      by_cases ha : ∃ n, x n = a <;> by_cases hb : ∃ n, x n = b
      · obtain ⟨m, rfl⟩ := ha
        obtain ⟨n, rfl⟩ := hb
        rw [f1, f1] at hab
        have := x.injective hab
        rw [show m = n by omega]
      · obtain ⟨m, rfl⟩ := ha
        rw [f1, f2 b hb] at hab
        exact (hb ⟨_, hab⟩).elim
      · obtain ⟨n, rfl⟩ := hb
        rw [f1, f2 a ha] at hab
        exact (ha ⟨_, hab.symm⟩).elim
      · rwa [f2 a ha, f2 b hb] at hab
    refine ⟨Set.range f, fun y => ⟨f y, y, rfl⟩, fun h => ?_,
      fun a b hab => hf (congrArg Subtype.val hab), fun ⟨_, y, hy⟩ => ⟨y, Subtype.ext hy⟩⟩
    -- `x₀` is not a value
    have h0 : x 0 ∈ Set.range f := h ▸ Set.mem_univ _
    obtain ⟨y, hy⟩ := h0
    by_cases hy' : ∃ n, x n = y
    · obtain ⟨n, rfl⟩ := hy'
      rw [f1] at hy
      have := x.injective hy
      omega
    · rw [f2 y hy'] at hy
      exact hy' ⟨0, hy.symm⟩
  · rintro ⟨S, f, hS, hf⟩
    refine not_finite_iff_infinite.1 fun hX => hS ?_
    have h : Injective fun y => (f y).1 := Subtype.val_injective.comp hf.1
    refine Set.eq_univ_of_forall fun y => ?_
    obtain ⟨z, hz⟩ := Finite.surjective_of_injective h y
    exact hz ▸ (f z).2
  · rintro X f ⟨y, hy⟩
    have h : y ∈ f y ↔ y ∉ f y := by
      constructor
      · intro h; rw [hy] at h; exact h
      · intro h; rw [hy]; exact h
    tauto

end Arche.Developments.SameNumber.Claim3
