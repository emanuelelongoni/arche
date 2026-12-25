import Arche.Lessons.First.W1Numbers.Least

set_option autoImplicit false

namespace Arche.Developments.NobodyInTheMiddle.Claim2

/-!
Certificate for the claim `m2` of `dev.set.numbers.least.nobody-in-the-middle`, stated in the section
"The stamps, and the birthdays". `Payable n` says that `n = 3a + 5b` with natural numbers `a`, `b`.
-/

open Arche.Lessons.First.W1Numbers.Least (Payable stamps_solution groups_meet_iff)

universe u

/-- Any `n` elements of `X`, in a row, are equal to each other. -/
def AllEqual (X : Type u) (n : ℕ) : Prop := ∀ a : Fin n → X, ∀ i j, a i = a j

/-- For `n ≥ 2` somebody stands in the middle, and everybody is compared with them. -/
theorem step_right {X : Type u} {n : ℕ} (hn : 2 ≤ n) (h : AllEqual X n) : AllEqual X (n + 1) := by
  intro a
  obtain ⟨c, ⟨p, hp⟩, ⟨q, hq⟩⟩ := (groups_meet_iff n).2 hn
  have key : ∀ i, a i = a c := by
    intro i
    induction i using Fin.lastCases with
    | cast i => rw [← hp]; exact h (fun k => a k.castSucc) i p
    | last =>
      have e : (⟨n - 1, by omega⟩ : Fin n).succ = Fin.last n := by
        ext
        simp only [Fin.val_succ, Fin.val_last]
        omega
      rw [← hq, ← e]
      exact h (fun k => a k.succ) _ q
  exact fun i j => (key i).trans (key j).symm

/-- One element is equal to itself. -/
theorem one (X : Type u) : AllEqual X 1 := fun a i j => congrArg a (Subsingleton.elim i j)

/-- Two different elements refute the claim for pairs. -/
theorem not_two {X : Type u} {x y : X} (h : x ≠ y) : ¬ AllEqual X 2 :=
  fun H => h (H ![x, y] 0 1)

/-- The claim `m2`. -/
theorem certificate :
    -- the stamps: every `n ≥ 8` can be paid, and exactly 1, 2, 4, 7 cannot
    (∀ n, 8 ≤ n → Payable n) ∧
    (∀ n, ¬ Payable n ↔ n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 7) ∧
    -- `n - 3` is one of the smaller numbers from 8 on exactly for `n ≥ 11`
    (∀ n, (∃ m, m + 3 = n ∧ 8 ≤ m ∧ m < n) ↔ 11 ≤ n) ∧
    -- then the step is right, and the other three cases are done by hand
    (∀ n, 11 ≤ n → (∀ m, 8 ≤ m → m < n → Payable m) → Payable n) ∧
    (8 = 3 + 5 ∧ 9 = 3 + 3 + 3 ∧ 10 = 5 + 5) ∧
    -- with 7 in place of 8 the step is right wherever `n - 3 ≥ 7`, and the claim is false
    (∀ n, 7 ≤ n - 3 → (∀ m, 7 ≤ m → m < n → Payable m) → Payable n) ∧
    (¬ ∀ n, 7 ≤ n → Payable n) ∧
    -- the birthdays, in any set: the first case, and the step for every `n ≥ 2`
    (∀ X : Type u, AllEqual X 1 ∧ ∀ n, 2 ≤ n → AllEqual X n → AllEqual X (n + 1)) ∧
    -- the first `n` and the last `n` of `n + 1` places have a common one exactly for `n ≥ 2`
    (∀ n, (Set.range (Fin.castSucc : Fin n → Fin (n + 1)) ∩ Set.range Fin.succ).Nonempty ↔ 2 ≤ n) ∧
    -- for `n = 1` the step fails in every set with two different elements, and there is such a set
    (∀ (X : Type u) (x y : X), x ≠ y → ¬ (AllEqual X 1 → AllEqual X 2)) ∧
    (¬ (AllEqual (Fin 2) 1 → AllEqual (Fin 2) 2)) ∧
    -- if any two elements are equal, then any `n` elements are
    (∀ X : Type u, (∀ x y : X, x = y) → ∀ n, AllEqual X n) := by
  obtain ⟨h1, h2, -, h4, h5, h6⟩ := stamps_solution
  refine ⟨h1, h2, fun n => ⟨?_, fun h => ⟨n - 3, by omega, by omega, by omega⟩⟩, h4,
    ⟨rfl, rfl, rfl⟩, h5, h6, fun X => ⟨one X, fun _ => step_right⟩, groups_meet_iff,
    fun X x y h H => not_two h (H (one X)),
    fun H => not_two (x := (0 : Fin 2)) (y := 1) (by decide) (H (one _)),
    fun X h n a i j => h _ _⟩
  rintro ⟨m, h, h', -⟩
  omega

end Arche.Developments.NobodyInTheMiddle.Claim2
