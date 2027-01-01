import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Set.Insert
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.NoDents.Claim1

/-!
Certificate for the claim `m1` of `dev.ana.near.unit-ball.no-dents`, stated in the opening: the
corners within `n` steps in the three cities on squared paper.
-/

/-- One can walk from `(0,0)` to `p` with at most `n` steps, each of them in the set `S`. -/
def Within (S : Set (ℤ × ℤ)) (n : ℕ) (p : ℤ × ℤ) : Prop :=
  ∃ l : List (ℤ × ℤ), l.length ≤ n ∧ (∀ s ∈ l, s ∈ S) ∧ l.sum = p

/-- The steps along the streets. -/
def four : Set (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1)}

/-- The steps along the streets and along one diagonal. -/
def six : Set (ℤ × ℤ) := four ∪ {(1, 1), (-1, -1)}

/-- The steps of the king: along the streets and along both diagonals. -/
def eight : Set (ℤ × ℤ) := six ∪ {(1, -1), (-1, 1)}

/-- Let `H` be `0` at `(0,0)` and positive elsewhere. If one step raises `H` by at most `1`, and from each
place but `(0,0)` some step back lowers `H` by `1`, then `H` counts the steps that are needed. -/
theorem within_iff {S : Set (ℤ × ℤ)} {H : ℤ × ℤ → ℤ} (h0 : H 0 = 0) (hp : ∀ p, p ≠ 0 → 0 < H p)
    (up : ∀ s ∈ S, ∀ p, H (s + p) ≤ H p + 1)
    (down : ∀ p, p ≠ 0 → ∃ s ∈ S, H (p - s) = H p - 1) (n : ℕ) (p : ℤ × ℤ) :
    Within S n p ↔ H p ≤ n := by
  constructor
  · rintro ⟨l, hl, hS, rfl⟩
    have key : H l.sum ≤ l.length := by
      clear hl
      induction l with
      | nil => simp [h0]
      | cons s l ih =>
        have h1 := up s (hS s (by simp)) l.sum
        have h2 := ih fun t ht => hS t (by simp [ht])
        rw [List.sum_cons, List.length_cons]
        push_cast
        linarith
    exact key.trans (by exact_mod_cast hl)
  · induction n generalizing p with
    | zero =>
      intro h
      by_cases e : p = 0
      · exact ⟨[], by simp, by simp, by simp [e]⟩
      · have := hp p e
        push_cast at h
        omega
    | succ n ih =>
      intro h
      by_cases e : p = 0
      · exact ⟨[], by simp, by simp, by simp [e]⟩
      · obtain ⟨s, hs, hd⟩ := down p e
        obtain ⟨l, hl, hS, hsum⟩ := ih (p - s) (by push_cast at h; omega)
        refine ⟨s :: l, by simpa using hl, ?_, by rw [List.sum_cons, hsum, add_sub_cancel]⟩
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        exacts [hs, hS t ht]

/-- Four kinds of steps. -/
theorem diamond (n : ℕ) (p : ℤ × ℤ) : Within four n p ↔ |p.1| + |p.2| ≤ n := by
  refine within_iff (H := fun p => |p.1| + |p.2|) (by simp) ?_ ?_ ?_ n p
  all_goals
    simp only [four, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.forall, Prod.exists, Prod.mk.injEq, Prod.mk_add_mk, Prod.mk_sub_mk, ne_eq,
      Prod.mk_eq_zero, abs_eq_max_neg]
  · intro x y h; omega
  · intro a b h x y
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · intro x y h
    by_cases h1 : 0 < x
    · exact ⟨1, 0, by simp, by omega⟩
    by_cases h2 : x < 0
    · exact ⟨-1, 0, by simp, by omega⟩
    by_cases h3 : 0 < y
    · exact ⟨0, 1, by simp, by omega⟩
    · exact ⟨0, -1, by simp, by omega⟩

/-- Six kinds of steps. -/
theorem hexagon (n : ℕ) (p : ℤ × ℤ) : Within six n p ↔ max (max |p.1| |p.2|) |p.1 - p.2| ≤ n := by
  refine within_iff (H := fun p => max (max |p.1| |p.2|) |p.1 - p.2|) (by simp) ?_ ?_ ?_ n p
  all_goals
    simp only [four, six, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.forall, Prod.exists, Prod.mk.injEq, Prod.mk_add_mk, Prod.mk_sub_mk, ne_eq,
      Prod.mk_eq_zero, abs_eq_max_neg]
  · intro x y h; omega
  · intro a b h x y
    rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · intro x y h
    by_cases h1 : 0 < x ∧ 0 < y
    · exact ⟨1, 1, by simp, by omega⟩
    by_cases h2 : x < 0 ∧ y < 0
    · exact ⟨-1, -1, by simp, by omega⟩
    by_cases h3 : 0 < x
    · exact ⟨1, 0, by simp, by omega⟩
    by_cases h4 : 0 < y
    · exact ⟨0, 1, by simp, by omega⟩
    by_cases h5 : x < 0
    · exact ⟨-1, 0, by simp, by omega⟩
    · exact ⟨0, -1, by simp, by omega⟩

/-- Eight kinds of steps. -/
theorem square (n : ℕ) (p : ℤ × ℤ) : Within eight n p ↔ max |p.1| |p.2| ≤ n := by
  refine within_iff (H := fun p => max |p.1| |p.2|) (by simp) ?_ ?_ ?_ n p
  all_goals
    simp only [four, six, eight, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.forall, Prod.exists, Prod.mk.injEq, Prod.mk_add_mk, Prod.mk_sub_mk, ne_eq,
      Prod.mk_eq_zero, abs_eq_max_neg]
  · intro x y h; omega
  · intro a b h x y
    rcases h with ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · intro x y h
    rcases lt_trichotomy x 0 with h1 | h1 | h1 <;> rcases lt_trichotomy y 0 with h2 | h2 | h2
    · exact ⟨-1, -1, by simp, by omega⟩
    · exact ⟨-1, 0, by simp, by omega⟩
    · exact ⟨-1, 1, by simp, by omega⟩
    · exact ⟨0, -1, by simp, by omega⟩
    · exact absurd ⟨h1, h2⟩ h
    · exact ⟨0, 1, by simp, by omega⟩
    · exact ⟨1, -1, by simp, by omega⟩
    · exact ⟨1, 0, by simp, by omega⟩
    · exact ⟨1, 1, by simp, by omega⟩

/-- The claim `m1`: the diamond, the hexagon and the square. -/
theorem certificate (n : ℕ) :
    {p | Within four n p} = {p | |p.1| + |p.2| ≤ (n : ℤ)} ∧
    {p | Within six n p} = {p | max (max |p.1| |p.2|) |p.1 - p.2| ≤ (n : ℤ)} ∧
    {p | Within eight n p} = {p | max |p.1| |p.2| ≤ (n : ℤ)} :=
  ⟨Set.ext (diamond n), Set.ext (hexagon n), Set.ext (square n)⟩

end Arche.Developments.NoDents.Claim1
