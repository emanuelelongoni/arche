import Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged1.Columns
import Mathlib

/-! The hexagon's coordinates, the uniform law and simultaneous step tables. -/

/- Adapted from #3175, commit 48db35bdc2, to keep the drill proofs independent
of the as-yet unattached counting and variance lemmas on that branch. -/
namespace Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Shared

open Arche.Lessons.Tilings.Lozenges Finset
open Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged1
open scoped Classical

noncomputable section

/-- All tilings in the coordinates of `comb.lozenges.hexagon`.
The order of the last two side lengths is reversed in `InHexagon`. -/
abbrev Tiling (a b c : ℕ) := {T : Finset (Finset Tri) // IsTiling a c b T}

/-- Count the occupied places on a specified line, using the same strips as m2. -/
def hits {n : ℕ} (t : ℕ) (A : Set ℤ) (T : Tiling n n n) : ℕ :=
  ((Columns.walker_positions n t T.1).filter (· ∈ A)).card

def mean {Ω : Type} (f : Ω → ℕ) : ℝ :=
  (∑ᶠ x, (f x : ℝ)) / Nat.card Ω

def variance {Ω : Type} (f : Ω → ℕ) : ℝ :=
  (∑ᶠ x, ((f x : ℝ) - mean f) ^ 2) / Nat.card Ω

/-- The binomial kernel, zero for negative or unreachable displacements. -/
def ways (t : ℕ) (u v : ℤ) : ℝ :=
  if u ≤ v then (t.choose (v-u).toNat : ℝ) else 0

/-- The state of all walkers, indexed from the bottom. -/
abbrev Line (c : ℕ) := Fin c → ℤ
abbrev Moves (c : ℕ) := Fin c → Bool
abbrev Table (c N : ℕ) := Fin N → Moves c

variable {N c : ℕ}

def rise (b : Bool) : ℤ := if b then 1 else 0
def advance (X : Line c) (d : Moves c) : Line c := fun i => X i + rise (d i)

def walk (X : Line c) (r : Table c N) (t : ℕ) : Line c :=
  fun i => X i + ∑ k : Fin N, if k.val < t then rise (r k i) else 0

def Good (X Y : Line c) (r : Table c N) : Prop :=
  (∀ t ≤ N, StrictMono (walk X r t)) ∧ walk X r N = Y

def packed (a c : ℕ) : Line c := fun i => a + (i.val : ℤ)

abbrev Family (a b c : ℕ) :=
  {r : Table c (a+b) // Good (packed 0 c) (packed a c) r}

theorem packed_mono (a c : ℕ) : StrictMono (packed a c) := by
  intro i j h
  simp only [packed]
  omega

@[simp] theorem walk_zero (X : Line c) (r : Table c N) : walk X r 0 = X := by
  funext i
  simp [walk]

theorem walk_step (X : Line c) (r : Table c N) (t : ℕ) (ht : t < N) (i : Fin c) :
    walk X r (t+1) i = walk X r t i + rise (r ⟨t, ht⟩ i) := by
  have split (k : Fin N) : (if k.val < t+1 then rise (r k i) else 0) =
      (if k.val < t then rise (r k i) else 0) +
      (if k = ⟨t,ht⟩ then rise (r k i) else 0) := by
    have he : k = ⟨t,ht⟩ ↔ k.val = t := Fin.ext_iff
    simp only [he]
    split_ifs <;> omega
  simp only [walk, split, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true, add_assoc]

theorem walk_cons (X : Line c) (d : Moves c) (r : Table c N) (t : ℕ) :
    walk X (Fin.cons d r : Table c (N+1)) (t+1) = walk (advance X d) r t := by
  funext i
  simp [walk, advance, Fin.sum_univ_succ, add_assoc]

theorem walk_bounds (X : Line c) (r : Table c N) (i : Fin c)
    {s t : ℕ} (h : s ≤ t) (ht : t ≤ N) :
    walk X r s i ≤ walk X r t i ∧ walk X r t i ≤ walk X r s i + t - s := by
  induction t, h using Nat.le_induction with
  | base => omega
  | succ t _ ih =>
    have := ih (by omega)
    rw [walk_step X r t (by omega), rise]
    split <;> omega

theorem mono_id {f : Fin c → Fin c} (h : StrictMono f) : f = id := by
  let e := h.orderIsoOfSurjective f (Finite.surjective_of_injective h.injective)
  exact funext fun i => DFunLike.congr_fun (Subsingleton.elim e (OrderIso.refl _)) i

end

end Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Shared
