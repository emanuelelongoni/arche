import Mathlib
namespace Arche.Lessons.Astra.ClaimsPrimesFirst1.Beads
open MeasureTheory Set Real Filter Topology
noncomputable section

open Function Finset
open scoped Classical

/-- Reading a ring from a marked bead gives a periodic binary stream. -/
abbrev Row := ℕ → Bool
def turn (x : Row) : Row := fun i => x (i+1)

lemma rotated (x : Row) (n i : ℕ) : turn^[n] x i = x (i+n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', turn, ih]
    congr 1
    omega

def repeatRow (n : ℕ) (hn : 0 < n) (x : Fin n → Bool) : Row :=
  fun i => x ⟨i%n, Nat.mod_lt i hn⟩

def rows (n : ℕ) (hn : 0 < n) := univ.image (repeatRow n hn)

lemma initial (n : ℕ) (hn : 0 < n) (x : Fin n → Bool) (i : Fin n) :
    repeatRow n hn x i = x i := by
  unfold repeatRow
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt i.isLt)

lemma count (n : ℕ) (hn : 0 < n) : (rows n hn).card = 2^n := by
  have inj : Injective (repeatRow n hn) := by
    intro x y h
    funext i
    rw [← initial n hn x i, ← initial n hn y i,h]
  rw [rows,card_image_of_injective _ inj,card_univ]
  simp

lemma mem (n : ℕ) (hn : 0 < n) (x : Row) :
    x ∈ rows n hn ↔ minimalPeriod turn x ∣ n := by
  rw [← isPeriodicPt_iff_minimalPeriod_dvd, rows, mem_image]
  constructor
  · rintro ⟨y,_,rfl⟩
    change turn^[n] _ = _
    funext i
    rw [rotated]
    simp [repeatRow]
  · intro hx
    refine ⟨fun i => x i,mem_univ _,?_⟩
    funext i
    have e := congrFun (hx.iterate_mod_apply i) 0
    simpa only [rotated,zero_add] using e

def primRows (d : ℕ) (hd : 0 < d) : Finset Row :=
  (rows d hd).filter fun x => minimalPeriod turn x = d

lemma prim (d : ℕ) (hd : 0 < d) (x : Row) :
    x ∈ primRows d hd ↔ minimalPeriod turn x = d := by
  rw [primRows,mem_filter,mem]
  exact and_iff_right_of_imp (fun h => dvd_of_eq h)

/-- The orbit forgets the mark but retains orientation. -/
def M (d : ℕ) := if hd : 0 < d then
  ((primRows d hd).image (periodicOrbit turn)).card else 0

end
end Arche.Lessons.Astra.ClaimsPrimesFirst1.Beads
