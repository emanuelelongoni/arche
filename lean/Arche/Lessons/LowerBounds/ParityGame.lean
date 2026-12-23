import Arche.Lessons.LowerBounds.Khrapchenko
import Arche.Lessons.LowerBounds.KarchmerWigderson

/-!
# The game for the parity
-/

namespace Arche.Lessons.LowerBounds.ParityGame

open Protocol Formula Khrapchenko

/-- A protocol with the cost `c` that finds a place where `x` and `y` differ, for all words of
length `N` whose parities are different. -/
def Has (N c : ℕ) : Prop :=
  ∃ P : Prot (Fin N → Bool) (Fin N → Bool) (Fin N), P.cost = c ∧
    ∀ x y, parity N x ≠ parity N y → x (P.run x y) ≠ y (P.run x y)

/-- Step 1, the end. A block with one place. -/
theorem one_place : Has 1 0 := by
  refine ⟨Prot.leaf 0, rfl, fun x y h e => h ?_⟩
  exact congrArg _ (funext fun i => by rw [Subsingleton.elim i 0]; exact e)

/-- Step 1, one round. Alice and Bob send the parities on the first halves. If the bits are
different, they go on with the first half, and otherwise with the second half. -/
theorem round {N c : ℕ} (h : Has N c) : Has (N + N) (c + 2) := by
  obtain ⟨P, hc, hP⟩ := h
  let first : Prot (Fin (N + N) → Bool) (Fin (N + N) → Bool) (Fin (N + N)) :=
    (P.comap (· ∘ Fin.castAdd N) (· ∘ Fin.castAdd N)).bind fun i => Prot.leaf (Fin.castAdd N i)
  let second : Prot (Fin (N + N) → Bool) (Fin (N + N) → Bool) (Fin (N + N)) :=
    (P.comap (· ∘ Fin.natAdd N) (· ∘ Fin.natAdd N)).bind fun i => Prot.leaf (Fin.natAdd N i)
  let bit : (Fin (N + N) → Bool) → Bool := fun x => parity N (x ∘ Fin.castAdd N)
  have c1 : first.cost = c := by
    simp only [first]; rw [Prot.cost_bind _ _ (c := 0) fun _ => rfl, Prot.cost_comap, hc]; rfl
  have c2 : second.cost = c := by
    simp only [second]; rw [Prot.cost_bind _ _ (c := 0) fun _ => rfl, Prot.cost_comap, hc]; rfl
  refine ⟨Prot.alice bit (Prot.bob bit second first) (Prot.bob bit first second), ?_,
    fun x y h => ?_⟩
  · simp [c1, c2]
  · have r1 : bit x ≠ bit y → x (first.run x y) ≠ y (first.run x y) := by
      intro hb
      simpa [first] using hP _ _ hb
    have r2 : bit x = bit y → x (second.run x y) ≠ y (second.run x y) := by
      intro hb
      have hb' : parity N (x ∘ Fin.natAdd N) ≠ parity N (y ∘ Fin.natAdd N) := by
        intro e
        apply h
        rw [parity_halves, parity_halves, e]
        exact congrArg (fun t => xor t _) hb
      simpa [second] using hP _ _ hb'
    cases hx : bit x <;> cases hy : bit y <;> simp only [Prot.run_alice, Prot.run_bob, hx, hy] <;>
      simp only [ite_true, Bool.false_eq_true, ite_false]
    · exact r2 (hx.trans hy.symm)
    · exact r1 (by simp [hx, hy])
    · exact r1 (by simp [hx, hy])
    · exact r2 (hx.trans hy.symm)

/-- Step 1. After `m` rounds. -/
theorem rounds (m : ℕ) : Has (2 ^ m) (2 * m) := by
  induction m with
  | zero => exact one_place
  | succ m ih =>
    have := round ih
    rw [pow_succ, mul_two]
    exact this

/-- `x.logic.lower-bounds.parity-game.solution`. Let `n = 2 ^ m`. Alice has a word with an odd
number of ones, and Bob has a word with an even number of ones. The least cost of a protocol that
finds a place where the words differ is `2 m`, and the least depth of a formula for the parity of
`n` bits is `2 m`. -/
theorem parity_game (m : ℕ) :
    IsLeast {c | ∃ P : Prot {x // parity (2 ^ m) x = true} {y // parity (2 ^ m) y = false}
        (Fin (2 ^ m)), P.Solves (fun x y i => x.1 i ≠ y.1 i) ∧ P.cost = c} (2 * m) ∧
    IsLeast {d | ∃ φ : Form (2 ^ m), φ.Computes (parity (2 ^ m)) ∧ φ.depth = d} (2 * m) := by
  have hn : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h0 : parity (2 ^ m) (fun _ => false) = false := by simp [parity]
  have h1 : parity (2 ^ m) (flip ⟨0, hn⟩ fun _ => false) = true := by
    rw [parity_flip, h0]; rfl
  obtain ⟨c, hφ, hP⟩ :=
    (KarchmerWigderson.karchmer_wigderson hn (parity (2 ^ m)) ⟨_, h1⟩ ⟨_, h0⟩).1
  -- the first step gives `c ≤ 2 m`
  have hle : c ≤ 2 * m := by
    obtain ⟨P, hc, h⟩ := rounds m
    refine hP.2 ⟨P.comap Subtype.val Subtype.val, fun x y => ?_, (Prot.cost_comap _ _ _).trans hc⟩
    rw [Prot.run_comap]
    exact h _ _ (by rw [x.2, y.2]; exact Bool.false_ne_true.symm)
  -- the bound of Khrapchenko gives `2 m ≤ c`
  have hge : 2 * m ≤ c := by
    obtain ⟨φ, h, hd⟩ := hφ.1
    have h2 := (khrapchenko.2.1 _ hn φ h).trans φ.size_le
    rw [hd, ← pow_mul, mul_comm] at h2
    exact (Nat.pow_le_pow_iff_right one_lt_two).1 h2
  have e : c = 2 * m := le_antisymm hle hge
  exact ⟨e ▸ hP, e ▸ hφ⟩

end Arche.Lessons.LowerBounds.ParityGame
