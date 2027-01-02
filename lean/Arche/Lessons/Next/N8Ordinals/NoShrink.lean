import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Order.Shrink
import Mathlib.Tactic

/-! An order-preserving map between ordinals moves nobody back. The ordinal `α` as a set is
`Set.Iio α`. -/

namespace Arche.Lessons.Next.N8Ordinals.NoShrink
open Set Ordinal

universe u
variable {α β : Ordinal.{u}}

/-- Step 1, part (a). -/
theorem not_back (f : Iio α → Iio β) (hf : ∀ x y, x < y → f x < f y) (x : Iio α) :
    x.1 ≤ (f x).1 := by
  by_contra no
  -- the least element that moves back
  obtain ⟨x, hx, least⟩ := (wellFounded_lt (α := Iio α)).has_min
    {x | (f x).1 < x.1} ⟨x, not_le.mp no⟩
  have hx : (f x).1 < x.1 := hx
  -- its image `y` is in `α` and moves back too
  let y : Iio α := ⟨(f x).1, hx.trans x.2⟩
  have yx : y < x := hx
  have : (f y).1 < y.1 := hf y x yx
  exact least y this yx

/-- Step 2, part (b). -/
theorem le_of_map (f : Iio α → Iio β) (hf : ∀ x y, x < y → f x < f y) : α ≤ β := by
  -- every ordinal smaller than `α` is smaller than `β`
  have sub (x : Ordinal.{u}) (hx : x < α) : x < β :=
    (not_back f hf ⟨x, hx⟩).trans_lt (f ⟨x, hx⟩).2
  by_contra no
  exact lt_irrefl β (sub β (not_le.mp no))

/-- Step 2, part (c): `α` is the ordinal of `A`, that is, there is a bijection `α → A` that
preserves the order. -/
theorem le_of_subset (A : Set Ordinal.{u}) (hA : ∀ a ∈ A, a < β) (e : Iio α ≃o A) : α ≤ β :=
  le_of_map (fun x => ⟨(e x).1, hA _ (e x).2⟩) fun _ _ h => e.strictMono h

/-- A set of ordinals smaller than `β` has an ordinal, and only one. (Taken as known in the prose:
each well-ordered set has exactly one ordinal as its length.) -/
theorem exists_length (A : Set Ordinal.{u}) (hA : ∀ a ∈ A, a < β) :
    ∃! α : Ordinal.{u}, Nonempty (Iio α ≃o A) := by
  have : Small.{u} A := small_subset (s := Iio β) (t := A) fun a ha => hA a ha
  let i : A ≃o Shrink.{u} A := orderIsoShrink A
  have : WellFoundedLT (Shrink.{u} A) := i.symm.toOrderEmbedding.wellFoundedLT
  let γ : Ordinal.{u} := typeLT (Shrink.{u} A)
  obtain ⟨r⟩ := type_eq.mp (type_toType γ)
  refine ⟨γ, ⟨(ToType.mk.trans (OrderIso.ofRelIsoLT r)).trans i.symm⟩, fun δ ⟨e⟩ => ?_⟩
  rw [← type_toType δ]
  exact type_eq.mpr ⟨((ToType.mk.symm.trans e).trans i).toRelIsoLT⟩

/-- `logic.ordinals.no-shrink.proof`, parts (a), (b) and (c). -/
theorem no_shrink (α β : Ordinal.{u}) :
    (∀ f : Iio α → Iio β, (∀ x y, x < y → f x < f y) → (∀ x, x.1 ≤ (f x).1) ∧ α ≤ β) ∧
    ∀ A : Set Ordinal.{u}, (∀ a ∈ A, a < β) →
      ∃ γ : Ordinal.{u}, Nonempty (Iio γ ≃o A) ∧ (∀ δ, Nonempty (Iio δ ≃o A) → δ = γ) ∧ γ ≤ β := by
  refine ⟨fun f hf => ⟨not_back f hf, le_of_map f hf⟩, fun A hA => ?_⟩
  obtain ⟨γ, ⟨e⟩, uniq⟩ := exists_length A hA
  exact ⟨γ, ⟨e⟩, uniq, le_of_subset A hA e⟩

end Arche.Lessons.Next.N8Ordinals.NoShrink
