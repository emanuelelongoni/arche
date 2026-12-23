import Arche.Lessons.Voting.Shapley
import Arche.Lessons.Convex.Elimination

open Finset Matrix
namespace Arche.Lessons.Cooperation.Core
open Voting.Shapley (Game)

variable {N : Type} [Fintype N] [DecidableEq N]

/-- The core of a game: the divisions of `v(N)` that give each group at least its value. -/
def core (g : Game N) : Set (N → ℝ) :=
  {x | ∑ i, x i = g.v univ ∧ ∀ S : Finset N, g.v S ≤ ∑ i ∈ S, x i}

/-- The nonempty sets of players. -/
abbrev Team (N : Type) := {S : Finset N // S.Nonempty}

/-- A balanced family: weights at least 0 on the nonempty sets, with the sum 1 at each player. -/
def Balanced (w : Team N → ℝ) : Prop :=
  (∀ S, 0 ≤ w S) ∧ ∀ i, ∑ S with i ∈ S.val, w S = 1

-- Exchange the sum over the groups and the sum over the players.
lemma exchange (w : Team N → ℝ) (x : N → ℝ) :
    ∑ S, w S * ∑ i ∈ S.val, x i = ∑ i, x i * ∑ S with i ∈ S.val, w S := by
  have left (S : Team N) : w S * ∑ i ∈ S.val, x i =
      ∑ i, if i ∈ S.val then x i * w S else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, mul_sum]
    exact sum_congr rfl fun i _ => mul_comm _ _
  simp_rw [left, mul_sum, sum_filter]
  exact sum_comm

-- Step 1
lemma necessary {g : Game N} {x : N → ℝ} (hx : x ∈ core g) {w : Team N → ℝ}
    (hw : Balanced w) : ∑ S, w S * g.v S ≤ g.v univ := by
  calc
    _ ≤ ∑ S, w S * ∑ i ∈ S.val, x i :=
      sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hx.2 S) (hw.1 S)
    _ = ∑ i, x i * ∑ S with i ∈ S.val, w S := exchange w x
    _ = ∑ i, x i := by simp_rw [hw.2, mul_one]
    _ = _ := hx.1

-- The inequalities `x(N) ≤ v(N)` and `-x(S) ≤ -v(S)`.
def rows (N : Type) [DecidableEq N] : Matrix (Option (Team N)) N ℝ := Matrix.of fun
  | none => fun _ => 1
  | some S => fun i => if i ∈ S.val then -1 else 0

def bounds (g : Game N) : Option (Team N) → ℝ
  | none => g.v univ
  | some S => -g.v S

lemma system [Nonempty N] (g : Game N) (x : N → ℝ) :
    rows N *ᵥ x ≤ bounds g ↔ x ∈ core g := by
  have top : (rows N *ᵥ x) none = ∑ i, x i := by simp [rows, mulVec, dotProduct]
  have row (S : Team N) : (rows N *ᵥ x) (some S) = -∑ i ∈ S.val, x i := by
    simp [rows, mulVec, dotProduct, ite_mul]
  constructor
  · intro h
    have each (S : Team N) : g.v S ≤ ∑ i ∈ S.val, x i := by
      have k := h (some S)
      rw [row] at k
      exact neg_le_neg_iff.mp k
    refine ⟨le_antisymm (top ▸ h none) (each ⟨univ, univ_nonempty⟩), fun S => ?_⟩
    rcases S.eq_empty_or_nonempty with rfl | ne
    · simp [g.empty]
    · exact each ⟨S, ne⟩
  · rintro h (_ | S)
    · rw [top]; exact h.1.le
    · rw [row]; exact neg_le_neg (h.2 S)

-- Step 2
lemma sufficient [Nonempty N] {g : Game N} (h : ¬ (core g).Nonempty) :
    ∃ w : Team N → ℝ, Balanced w ∧ g.v univ < ∑ S, w S * g.v S := by
  obtain ⟨y, nn, e, k⟩ := (Convex.Elimination.infeasible (rows N) (bounds g)).mp
    fun ⟨x, hx⟩ => h ⟨x, (system g x).mp hx⟩
  have nn' : ∀ a, 0 ≤ y a := nn
  have first (i : N) : y none = ∑ S with i ∈ S.val, y (some S) := by
    have t := congrFun e i
    simp [rows, mulVec, dotProduct, Fintype.sum_option, ← sum_filter] at t
    linarith
  have second : y none * g.v univ - ∑ S : Team N, y (some S) * g.v S < 0 := by
    simpa [bounds, dotProduct, Fintype.sum_option, ← sub_eq_add_neg] using k
  have pos : 0 < y none := by
    refine lt_of_le_of_ne (nn' none) fun z => ?_
    have zero (S : Team N) : y (some S) = 0 := by
      obtain ⟨i, hi⟩ := S.property
      exact (sum_eq_zero_iff_of_nonneg fun T _ => nn' (some T)).mp
        ((first i).symm.trans z.symm) S (by simp [hi])
    simp [← z, zero] at second
  refine ⟨fun S => y (some S) / y none, ⟨fun S => div_nonneg (nn' _) pos.le, fun i => ?_⟩, ?_⟩
  · rw [← sum_div, ← first, div_self pos.ne']
  · simp_rw [div_mul_eq_mul_div]
    rw [← sum_div, lt_div_iff₀ pos]
    linarith

/-- comb.cooperation.core.proof (Bondareva and Shapley): the core is nonempty exactly if no
balanced family of groups gains more than all players together. -/
theorem bondareva_shapley [Nonempty N] (g : Game N) :
    (core g).Nonempty ↔ ∀ w : Team N → ℝ, Balanced w → ∑ S, w S * g.v S ≤ g.v univ := by
  refine ⟨fun ⟨x, hx⟩ w hw => necessary hx hw, fun h => ?_⟩
  by_contra no
  obtain ⟨w, hw, lt⟩ := sufficient no
  exact (h w hw).not_gt lt

end Arche.Lessons.Cooperation.Core
