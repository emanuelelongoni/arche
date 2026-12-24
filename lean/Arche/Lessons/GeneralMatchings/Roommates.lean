import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

namespace Arche.Lessons.GeneralMatchings.Roommates

/-- A division into pairs: `m x` is the partner of `x`. -/
def IsDivision {P : Type*} (m : P → P) : Prop := ∀ x, m (m x) = x ∧ m x ≠ x

/-- Each person has a strict order of preference for the other ones; larger numbers are better. -/
def IsPreference {P : Type*} (r : P → P → ℕ) : Prop :=
  ∀ x y z, y ≠ x → z ≠ x → r x y = r x z → y = z

/-- Two persons of different pairs prefer each other to their partners. -/
def Blocks {P : Type*} (r : P → P → ℕ) (m : P → P) (x y : P) : Prop :=
  x ≠ y ∧ y ≠ m x ∧ r x (m x) < r x y ∧ r y (m y) < r y x

/-- The claim that is refuted. -/
def Claim : Prop := ∀ (n : ℕ) (r : Fin (2 * n) → Fin (2 * n) → ℕ), IsPreference r →
  ∃ m, IsDivision m ∧ ∀ x y, ¬ Blocks r m x y

/-- The orders of preference of the persons 1, 2, 3, here `0, 1, 2`, with the person 4 as `3`.
Nothing is said about the order of the person 4. -/
def Chase (r : Fin 4 → Fin 4 → ℕ) : Prop :=
  (r 0 2 < r 0 1 ∧ r 0 3 < r 0 2) ∧ (r 1 0 < r 1 2 ∧ r 1 3 < r 1 0) ∧
    (r 2 1 < r 2 0 ∧ r 2 3 < r 2 1)

/-- Step 1 of the witness. Whatever the order of the person 4 is, each division is blocked. -/
theorem blocked (r : Fin 4 → Fin 4 → ℕ) (h : Chase r) (m : Fin 4 → Fin 4) (hm : IsDivision m) :
    ∃ k i, Blocks r m k i := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := h
  -- `i` is the partner of the person 4, and `k` is the one whose first choice is `i`.
  obtain ⟨i, hi⟩ : ∃ i, m 3 = i := ⟨_, rfl⟩
  have back : m i = 3 := by rw [← hi]; exact (hm 3).1
  have ne : i ≠ 3 := fun e => (hm 3).2 (hi.trans e)
  -- The partner of a person `k ≠ 3` is not `i`.
  have other (k) (hk : k ≠ 3) : m k ≠ i := fun e => by
    apply hk
    rw [← (hm k).1, e, back]
  -- So a person `k` with the first choice `i` prefers `i`, and `i` prefers `k` to the person 4.
  have block (k) (hk : k ≠ 3) (ki : k ≠ i) (first : ∀ y, y ≠ k → y ≠ i → r k y < r k i)
      (last : r i 3 < r i k) : Blocks r m k i :=
    ⟨ki, (other k hk).symm, first _ (hm k).2 (other k hk), by rwa [back]⟩
  fin_cases i
  · refine ⟨2, 0, block 2 (by decide) (by decide) ?_ (by simpa using h2)⟩
    intro y a b
    fin_cases y <;> simp at a b ⊢ <;> omega
  · refine ⟨0, 1, block 0 (by decide) (by decide) ?_ (by simpa using h4)⟩
    intro y a b
    fin_cases y <;> simp at a b ⊢ <;> omega
  · refine ⟨1, 2, block 1 (by decide) (by decide) ?_ (by simpa using h6)⟩
    intro y a b
    fin_cases y <;> simp at a b ⊢ <;> omega
  · exact (ne rfl).elim

/-- comb.matchings.false-roommates.witness. There are preferences of four persons as in the
example, for every order `s` of the person 4 no division is stable, and so the claim is false. -/
theorem roommates :
    (∀ s : Fin 4 → ℕ, (∀ y z, y ≠ 3 → z ≠ 3 → s y = s z → y = z) →
      ∃ r, IsPreference r ∧ Chase r ∧ r 3 = s ∧
        ∀ m, IsDivision m → ∃ x y, Blocks r m x y) ∧ ¬ Claim := by
  have ex : ∀ s : Fin 4 → ℕ, (∀ y z, y ≠ 3 → z ≠ 3 → s y = s z → y = z) →
      ∃ r, IsPreference r ∧ Chase r ∧ r 3 = s ∧
        ∀ m, IsDivision m → ∃ x y, Blocks r m x y := by
    intro s hs
    let r : Fin 4 → Fin 4 → ℕ := ![![0, 3, 2, 1], ![2, 0, 3, 1], ![3, 2, 0, 1], s]
    have c : Chase r := by simp [Chase, r]
    refine ⟨r, ?_, c, rfl, blocked r c⟩
    intro x
    fin_cases x
    · change ∀ y z : Fin 4, y ≠ 0 → z ≠ 0 → (![0, 3, 2, 1] : Fin 4 → ℕ) y =
        (![0, 3, 2, 1] : Fin 4 → ℕ) z → y = z
      decide
    · change ∀ y z : Fin 4, y ≠ 1 → z ≠ 1 → (![2, 0, 3, 1] : Fin 4 → ℕ) y =
        (![2, 0, 3, 1] : Fin 4 → ℕ) z → y = z
      decide
    · change ∀ y z : Fin 4, y ≠ 2 → z ≠ 2 → (![3, 2, 0, 1] : Fin 4 → ℕ) y =
        (![3, 2, 0, 1] : Fin 4 → ℕ) z → y = z
      decide
    · exact hs
  refine ⟨ex, fun claim => ?_⟩
  obtain ⟨r, pref, -, -, bad⟩ := ex (fun y => y) (fun y z _ _ h => Fin.ext h)
  obtain ⟨m, div, stable⟩ := claim 2 r pref
  obtain ⟨x, y, b⟩ := bad m div
  exact stable x y b

end Arche.Lessons.GeneralMatchings.Roommates
