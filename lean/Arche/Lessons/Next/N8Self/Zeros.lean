import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! A change that keeps an entry, and a table in which the changed diagonal is not a row. -/

namespace Arche.Lessons.Next.N8Self.Zeros

/-- The table with two rows and two columns in which all entries are `0`. -/
def table : Fin 2 → Fin 2 → Fin 3 := fun _ _ => 0

/-- The change: exchange `0` and `1`, keep `2`. -/
def change : Fin 3 → Fin 3 := Equiv.swap 0 1

/-- The changed diagonal is `1, 1`. -/
theorem changed_diagonal (t : Fin 2) : change (table t t) = 1 := by
  simp [change, table]

/-- The refuted claim, for sets in the lowest universe. -/
def Claim : Prop := ∀ (T K : Type) (r : T → T → K) (j : K → K), Nonempty T → (∃ k, j k = k) →
  ∃ t₀, ∀ t, r t₀ t = j (r t t)

/-- What is true: the entry at the crossing is kept. -/
theorem crossing_kept {T K : Type*} (r : T → T → K) (j : K → K) (t₀ : T)
    (h : ∀ t, r t₀ t = j (r t t)) : j (r t₀ t₀) = r t₀ t₀ := (h t₀).symm

/-- logic.self.false-fixed-point-suffices.witness. The table of zeros and the change that
exchanges `0` and `1` and keeps `2`; the changed diagonal is `1, 1`, all rows are `0, 0`; so the
claim is false. The last part is the paragraph "What is true". -/
theorem table_of_zeros :
    (change 0 = 1 ∧ change 1 = 0 ∧ change 2 = 2) ∧
    (∀ t, change (table t t) = 1) ∧ (∀ t₀ t, table t₀ t = 0) ∧
    (¬ ∃ t₀, ∀ t, table t₀ t = change (table t t)) ∧ ¬ Claim ∧
    (∀ (T K : Type) (r : T → T → K) (j : K → K) (t₀ : T),
      (∀ t, r t₀ t = j (r t t)) → j (r t₀ t₀) = r t₀ t₀) := by
  have values : change 0 = 1 ∧ change 1 = 0 ∧ change 2 = 2 := by decide
  have noRow : ¬ ∃ t₀, ∀ t, table t₀ t = change (table t t) := by
    rintro ⟨t₀, h⟩
    have h0 := h 0
    rw [changed_diagonal] at h0
    exact absurd h0 (by simp [table])
  exact ⟨values, changed_diagonal, fun _ _ => rfl, noRow,
    fun claim => noRow (claim _ _ table change ⟨0⟩ ⟨2, values.2.2⟩),
    fun _ _ r j t₀ h => crossing_kept r j t₀ h⟩

end Arche.Lessons.Next.N8Self.Zeros
