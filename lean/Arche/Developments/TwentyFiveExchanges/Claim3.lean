import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.TwentyFiveExchanges.Claim3

/-!
Certificate for the claim `m3` of `dev.grp.permutations.sign.twenty-five-exchanges`, stated in the
section "A puzzle that cannot be solved".

`T` is the set of the 16 things and `e` is the one that we call the empty cell. An arrangement is a
bijection `p` from the things to the cells: `p t` is the cell in which the thing `t` lies.
-/

open Equiv

/-- The cells of the board: row and column, each from 0 to 3. -/
abbrev Cell : Type := Fin 4 × Fin 4

/-- Two cells share a side: they lie in one row and in neighbouring columns, or in one column and
in neighbouring rows. -/
def Adjacent (c d : Cell) : Prop :=
  (c.1 = d.1 ∧ ((c.2 : ℕ) + 1 = d.2 ∨ (d.2 : ℕ) + 1 = c.2)) ∨
    (c.2 = d.2 ∧ ((c.1 : ℕ) + 1 = d.1 ∨ (d.1 : ℕ) + 1 = c.1))

/-- A move from the arrangement `p` to `q`: the empty cell `e` and a thing `t` that lies in a cell
sharing a side with it exchange their places, and every other thing stays. -/
def Move {T : Type*} (e : T) (p q : T ≃ Cell) : Prop :=
  ∃ t : T, Adjacent (p e) (p t) ∧ q e = p t ∧ q t = p e ∧ ∀ u, u ≠ e → u ≠ t → q u = p u

/-- `Moves e m p q`: some sequence of `m` moves leads from the arrangement `p` to `q`. -/
inductive Moves {T : Type*} (e : T) : ℕ → (T ≃ Cell) → (T ≃ Cell) → Prop
  | nil (p : T ≃ Cell) : Moves e 0 p p
  | snoc {m : ℕ} {p q r : T ≃ Cell} : Moves e m p q → Move e q r → Moves e (m + 1) p r

/-- The permutation of the places from `p` to `q`: the thing that lay in the cell `c` now lies in
the cell `places p q c`. -/
def places {T : Type*} (p q : T ≃ Cell) : Perm Cell := p.symm.trans q

/-- The colour of a cell on a chessboard, as a sign. -/
def colour (c : Cell) : ℤˣ := (-1) ^ ((c.1 : ℕ) + c.2)

/-- Cells that share a side have different colours. -/
theorem colour_adjacent {c d : Cell} (h : Adjacent c d) : colour d = -colour c := by
  have key : ((d.1 : ℕ) + d.2 = c.1 + c.2 + 1) ∨ ((c.1 : ℕ) + c.2 = d.1 + d.2 + 1) := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> omega
  unfold colour
  rcases key with h | h <;> rw [h, pow_succ] <;> simp

/-- Cells that share a side are different. -/
theorem Adjacent.ne {c d : Cell} (h : Adjacent c d) : c ≠ d := by
  rintro rfl
  rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> omega

/-- After `m` moves the colour of the empty cell and the sign of the permutation of the places have
both changed `m` times. -/
theorem invariant {T : Type*} {e : T} {m : ℕ} {p q : T ≃ Cell} (h : Moves e m p q) :
    colour (q e) = (-1) ^ m * colour (p e) ∧ Perm.sign (places p q) = (-1) ^ m := by
  induction h with
  | nil p => simp [places]
  | @snoc m p q r _ hr ih =>
    obtain ⟨t, ht, he, ht', hu⟩ := hr
    have hs : places p r = swap (q e) (q t) * places p q := by
      ext1 c
      obtain ⟨u, rfl⟩ := p.surjective c
      simp only [places, Perm.mul_apply, trans_apply, symm_apply_apply]
      by_cases h1 : u = e
      · rw [h1, he, swap_apply_left]
      by_cases h2 : u = t
      · rw [h2, ht', swap_apply_right]
      rw [hu u h1 h2, swap_apply_of_ne_of_ne (q.injective.ne h1) (q.injective.ne h2)]
    constructor
    · rw [he, colour_adjacent ht, ih.1, pow_succ]
      simp
    · rw [hs, Perm.sign_mul, Perm.sign_swap ht.ne, ih.2, pow_succ']

/-- If the empty cell is back, the number of moves is even and so is the permutation. -/
theorem even_of_back {T : Type*} {e : T} {m : ℕ} {p q : T ≃ Cell} (h : Moves e m p q)
    (hb : q e = p e) : Even m ∧ Perm.sign (places p q) = 1 := by
  obtain ⟨h1, h2⟩ := invariant h
  rw [hb] at h1
  have h3 : (-1 : ℤˣ) ^ m = 1 := by simpa using h1.symm
  exact ⟨(neg_one_pow_eq_one_iff_even (by decide)).1 h3, h2.trans h3⟩

/-- The claim `m3`. -/
theorem certificate (T : Type*) (e : T) (p q : T ≃ Cell) :
    -- the empty cell is where it was: evenly many moves, and an even permutation of the places
    (∀ m : ℕ, Moves e m p q → q e = p e → Even m ∧ Perm.sign (places p q) = 1) ∧
    -- two tiles have changed places and all else is where it was: no sequence of moves does this
    (∀ t u : T, t ≠ u → t ≠ e → u ≠ e → q t = p u → q u = p t →
      (∀ x, x ≠ t → x ≠ u → q x = p x) → ¬ ∃ m : ℕ, Moves e m p q) := by
  refine ⟨fun m => even_of_back, fun t u htu hte hue ht hu hx => ?_⟩
  rintro ⟨m, h⟩
  have h1 := (even_of_back h (hx e hte.symm hue.symm)).2
  have hs : places p q = swap (p t) (p u) := by
    ext1 c
    obtain ⟨x, rfl⟩ := p.surjective c
    simp only [places, trans_apply, symm_apply_apply]
    by_cases h1 : x = t
    · rw [h1, ht, swap_apply_left]
    by_cases h2 : x = u
    · rw [h2, hu, swap_apply_right]
    rw [hx x h1 h2, swap_apply_of_ne_of_ne (p.injective.ne h1) (p.injective.ne h2)]
  rw [hs, Perm.sign_swap (p.injective.ne htu)] at h1
  exact absurd h1 (by decide)

end Arche.Developments.TwentyFiveExchanges.Claim3
