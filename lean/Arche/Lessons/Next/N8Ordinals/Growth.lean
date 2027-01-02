import Arche.Lessons.Next.N8Ordinals.Lines
import Arche.Lessons.OrdinalSets.OmegaOne

/-! Functions that grow faster and faster (`x.logic.ordinals.growth`). -/

namespace Arche.Lessons.Next.N8Ordinals.Growth

open Set
open scoped Ordinal

/-- `g ≺ h`: `g n < h n` for all but finitely many `n`. -/
def Below (g h : ℕ → ℕ) : Prop := {n | ¬ g n < h n}.Finite

/-- The function `n ↦ 1 + max(g₀(n), …, gₙ(n))`. -/
def climb (g : ℕ → ℕ → ℕ) (n : ℕ) : ℕ := 1 + (Finset.range (n + 1)).sup fun i => g i n

/-- Step 1. -/
lemma below_climb (g : ℕ → ℕ → ℕ) (i : ℕ) : Below (g i) (climb g) := by
  refine (finite_Iio i).subset fun n hn => ?_
  by_contra q
  have le : g i n ≤ (Finset.range (n + 1)).sup fun i => g i n :=
    Finset.le_sup (f := fun i => g i n) (Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp q)))
  exact hn (by unfold climb; omega)

/-- Step 2: each non-empty finite or countable set of functions has a function above all members. -/
lemma exists_above (C : Set (ℕ → ℕ)) (hC : C.Countable) (ne : C.Nonempty) :
    ∃ h, ∀ g ∈ C, Below g h := by
  obtain ⟨g, rfl⟩ := hC.exists_eq_range ne
  exact ⟨climb g, by rintro _ ⟨i, rfl⟩; exact below_climb g i⟩

open Classical in
/-- One chosen function for each such set, and the function `0` for the empty set. -/
noncomputable def chosen (C : Set (ℕ → ℕ)) : ℕ → ℕ :=
  if h : C.Countable ∧ C.Nonempty then (exists_above C h.1 h.2).choose else 0

lemma below_chosen {C : Set (ℕ → ℕ)} (hC : C.Countable) {g : ℕ → ℕ} (hg : g ∈ C) :
    Below g (chosen C) := by
  have h : C.Countable ∧ C.Nonempty := ⟨hC, g, hg⟩
  rw [chosen, dite_eq_left h]
  exact (exists_above C h.1 h.2).choose_spec g hg

/-- The recursion: `f_β` is the function chosen for the set of all `f_α` with `α < β`. -/
noncomputable def f : Iio (ω₁ : Ordinal.{0}) → ℕ → ℕ :=
  wellFounded_lt.fix fun β before => chosen (range fun α : Iio β => before α.1 α.2)

lemma f_eq (β : Iio (ω₁ : Ordinal.{0})) : f β = chosen (f '' Iio β) := by
  rw [f, WellFounded.fix_eq, image_eq_range]

lemma f_below {α β : Iio (ω₁ : Ordinal.{0})} (h : α < β) : Below (f α) (f β) := by
  rw [f_eq β]
  exact below_chosen ((OrdinalSets.OmegaOne.initial β).image f) (mem_image_of_mem f h)

/-- **x.logic.ordinals.growth.solution**. (a) The function `n ↦ 1 + max(g₀(n), …, gₙ(n))` lies above
all `gᵢ`. (b) There are functions `f_α` for all `α < ω₁` such that `α < β` implies `f_α ≺ f_β`.
(c) No assignment of real numbers to the functions turns `≺` into `<`. -/
theorem growth :
    (∀ g : ℕ → ℕ → ℕ, ∀ i,
      Below (g i) fun n => 1 + (Finset.range (n + 1)).sup fun i => g i n) ∧
    (∃ f : Iio (ω₁ : Ordinal.{0}) → ℕ → ℕ, ∀ α β, α < β → Below (f α) (f β)) ∧
    ¬ ∃ r : (ℕ → ℕ) → ℝ, ∀ g h, Below g h → r g < r h := by
  refine ⟨below_climb, ⟨f, fun _ _ => f_below⟩, ?_⟩
  rintro ⟨r, hr⟩
  -- Step 3: `ω₁` would be countable
  have c : (Iio (ω₁ : Ordinal.{0})).Countable :=
    (Lines.lines ω₁).1.mp ⟨fun α => r (f α), fun _ _ h => hr _ _ (f_below h)⟩
  exact OrdinalSets.OmegaOne.large c.to_subtype

end Arche.Lessons.Next.N8Ordinals.Growth
