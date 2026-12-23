import Mathlib

namespace Arche.Lessons.TableauxAndPaths.JacobiTrudi

-- At height y the horizontal intervals are [A y,A (y+1)] and [B y,B (y+1)].
lemma crossing (A B : ℕ → ℤ) (m : ℕ) (b : Monotone B)
    (start : A 0 < B 0) (finish : B m < A m) :
    ∃ y < m, A y < B y ∧ B y ≤ A (y+1) := by
  by_contra! h
  have left : ∀ y ≤ m, A y < B y := by
    intro y
    induction y with
    | zero => exact fun _ => start
    | succ y ih =>
      intro hy
      exact lt_of_lt_of_le (h y hy (ih (by omega))) (b (by omega))
  exact (left m le_rfl).asymm finish

-- Rows are indexed from zero, entries from one. Entry zero is the bottom sentinel.
variable (L : ℕ → ℕ) (T : ℕ → ℕ → ℕ) (m : ℕ)

def StrictCols := ∀ i c, 1 ≤ c → c ≤ L (i+1) → T i c < T (i+1) c

def Separate := ∀ i s c, 1 ≤ s → 1 ≤ c → c+s-1 ≤ L (i+s) →
  ∀ y, T i (c-1) ≤ y → y ≤ T i c →
    T (i+s) (c+s-1) ≤ y →
    y ≤ (if c+s-1 = L (i+s) then m else T (i+s) (c+s)) → False

/-- comb.tableaux.jacobi-trudi.proof. At every shared abscissa the vertical intervals are disjoint
exactly when columns increase strictly. -/
theorem certificate (shape : Antitone L) (rows : ∀ i, Monotone (T i))
    (base : ∀ i, T i 0 = 1) (bound : ∀ i c, c ≤ L i → T i c ≤ m) :
    StrictCols L T ↔ Separate L T m := by
  constructor
  · intro cols i s c hs hc last y _ top low _
    have far : ∀ d, 1 ≤ d → c ≤ L (i+d) → T i c < T (i+d) c := by
      intro d
      induction d with
      | zero => omega
      | succ d ih =>
        intro _ hd
        rw [← Nat.add_assoc] at hd ⊢
        have step := cols (i+d) c hc hd
        by_cases e : d = 0
        · subst d; exact step
        exact (ih (by omega) (hd.trans (shape (by omega)))).trans step
    have sep := far s hs (by omega)
    exact (sep.trans_le ((rows _ (show c ≤ c+s-1 by omega)).trans low)).not_ge top
  · intro apart i c
    induction c with
    | zero => omega
    | succ c ih =>
      intro _ last
      by_contra! bad
      have lower : T i c ≤ T (i+1) (c+1) := by
        by_cases e : c = 0
        · subst c
          rw [base]
          exact (base (i+1)).symm.le.trans (rows _ (by omega))
        exact (ih (by omega) (by omega)).le.trans (rows _ (by omega))
      apply apart i 1 (c+1) le_rfl (by omega) (by omega) (T (i+1) (c+1))
      · simpa using lower
      · exact bad
      · simp
      · split
        · exact bound _ _ last
        · exact rows _ (by omega)

end Arche.Lessons.TableauxAndPaths.JacobiTrudi
