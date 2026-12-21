import Mathlib

namespace Arche.Lessons.Order.UniformFibres

variable {X Y F : Type*}

/-- Source: grp.order.uniform-fibres.proof-pair-each-point-with-its-place, step 1. -/
def encode (f : X → Y) (β : (y : Set.range f) → {x // f x = y} ≃ F) (x : X) :
    Set.range f × F :=
  ⟨⟨f x, ⟨x, rfl⟩⟩, β ⟨f x, ⟨x, rfl⟩⟩ ⟨x, rfl⟩⟩

/-- Source: grp.order.uniform-fibres.proof-pair-each-point-with-its-place.
Express the label using any given name for the image point. -/
theorem encode_at (f : X → Y) (β : (y : Set.range f) → {x // f x = y} ≃ F)
    (y : Set.range f) (x : {x // f x = y}) : encode f β x = (y, β y x) := by
  obtain ⟨x, hx⟩ := x
  have hy : y = ⟨f x, ⟨x, rfl⟩⟩ := Subtype.ext hx.symm
  subst y
  rfl

/-- Source: grp.order.uniform-fibres.proof-pair-each-point-with-its-place, step 2. -/
theorem encode_injective (f : X → Y) (β : (y : Set.range f) → {x // f x = y} ≃ F) :
    Function.Injective (encode f β) := by
  intro x x' h
  let y : Set.range f := ⟨f x, ⟨x, rfl⟩⟩
  have hx' : f x' = (y : Y) := congrArg (fun p : Set.range f × F => (p.1 : Y)) h.symm
  rw [show encode f β x = (y, β y ⟨x, rfl⟩) from encode_at f β y ⟨x, rfl⟩,
      show encode f β x' = (y, β y ⟨x', hx'⟩) from encode_at f β y ⟨x', hx'⟩] at h
  exact congrArg Subtype.val ((β y).injective (congrArg Prod.snd h))

/-- Source: grp.order.uniform-fibres.proof-pair-each-point-with-its-place, step 3. -/
theorem encode_surjective (f : X → Y) (β : (y : Set.range f) → {x // f x = y} ≃ F) :
    Function.Surjective (encode f β) := by
  rintro ⟨y, c⟩
  obtain ⟨x, hx⟩ := (β y).surjective c
  exact ⟨x, (encode_at f β y x).trans (congrArg (Prod.mk y) hx)⟩

/-- Source: grp.order.uniform-fibres, part 1, and
grp.order.uniform-fibres.proof-pair-each-point-with-its-place, steps 1–3.
Takes the family of choices as data. Equiv.ofBijective packages the proved bijection. -/
noncomputable def pairEachPoint (f : X → Y)
    (β : (y : Set.range f) → {x // f x = y} ≃ F) : X ≃ Set.range f × F :=
  Equiv.ofBijective (encode f β) ⟨encode_injective f β, encode_surjective f β⟩

/-- Source: grp.order.uniform-fibres, part 2, and
grp.order.uniform-fibres.proof-pair-each-point-with-its-place, step 4.
Fin m uses labels starting at zero. The quotient conclusion needs a positive denominator.
If X is nonempty, then the common fibre size m is positive. -/
theorem finiteCount [Finite X] (f : X → Y) (m : ℕ)
    (uniform : ∀ y : Set.range f, Nat.card {x // f x = y} = m) :
    Nat.card X = m * Nat.card (Set.range f) ∧ m ∣ Nat.card X ∧
      (0 < m → Nat.card (Set.range f) = Nat.card X / m) ∧ (Nonempty X → 0 < m) := by
  classical
  let β (y : Set.range f) : {x // f x = y} ≃ Fin m :=
    Classical.choice (Finite.card_eq.mp (by simpa using uniform y))
  have count : Nat.card X = Nat.card (Set.range f) * m := by
    simpa [Nat.card_prod] using Nat.card_congr (pairEachPoint f β)
  refine ⟨by simpa [Nat.mul_comm] using count, ⟨Nat.card (Set.range f), ?_⟩, ?_, ?_⟩
  · simpa [Nat.mul_comm] using count
  · intro hm
    rw [count, Nat.mul_div_cancel _ hm]
  · rintro ⟨x⟩
    let y : Set.range f := ⟨f x, ⟨x, rfl⟩⟩
    have : Nonempty {z // f z = y} := ⟨⟨x, rfl⟩⟩
    rw [← uniform y]
    exact Nat.card_pos

end Arche.Lessons.Order.UniformFibres
