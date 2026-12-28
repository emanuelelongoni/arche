import Mathlib
namespace Arche.Lessons.Astra.ClaimsPrimesFirst1.Beads
open MeasureTheory Set Real Filter Topology
noncomputable section

open Function Finset
open Finset (univ mem_image mem_univ)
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

def rows (n : ℕ) (hn : 0 < n) := Finset.univ.image (repeatRow n hn)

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
  rw [← isPeriodicPt_iff_minimalPeriod_dvd, rows, Finset.mem_image]
  constructor
  · rintro ⟨y,_,rfl⟩
    change turn^[n] _ = _
    funext i
    rw [rotated]
    simp [repeatRow]
  · intro hx
    refine ⟨fun i => x i,Finset.mem_univ _,?_⟩
    funext i
    have e := congrFun (hx.iterate_mod_apply i) 0
    simpa only [repeatRow,rotated,zero_add] using e

def primRows (d : ℕ) (hd : 0 < d) : Finset Row :=
  (rows d hd).filter fun x => minimalPeriod turn x = d

lemma prim (d : ℕ) (hd : 0 < d) (x : Row) :
    x ∈ primRows d hd ↔ minimalPeriod turn x = d := by
  rw [primRows,mem_filter,mem]
  exact and_iff_right_of_imp (fun h => dvd_of_eq h)

/-- The orbit forgets the mark but retains orientation. -/
def M (d : ℕ) := if hd : 0 < d then
  ((primRows d hd).image (periodicOrbit turn)).card else 0

lemma marked (d : ℕ) (hd : 0 < d) : (primRows d hd).card = d * M d := by
  let P := primRows d hd
  let f := periodicOrbit turn
  have h : P.card = ∑ c ∈ P.image f, (P.filter fun x => f x = c).card :=
    card_eq_sum_card_fiberwise (fun _ => Finset.mem_image_of_mem f)
  rw [show primRows d hd = P from rfl, h, M, dite_eq_left hd, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl ?_
  intro c hc
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hc
  have px := (prim d hd x).mp hx
  have per := minimalPeriod_pos_iff_mem_periodicPts.mp (px.symm ▸ hd : 0 < minimalPeriod turn x)
  have eq : (P.filter fun y => f y = f x) = (Finset.range d).image (fun i => turn^[i] x) := by
    ext y
    rw [mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hy,e⟩
      have py := (prim d hd y).mp hy
      have hy' := self_mem_periodicOrbit (minimalPeriod_pos_iff_mem_periodicPts.mp
        (show 0 < minimalPeriod turn y by omega))
      change y ∈ f y at hy'
      rw [e] at hy'
      obtain ⟨j,rfl⟩ := (mem_periodicOrbit_iff per).mp hy'
      exact ⟨j%d, Finset.mem_range.mpr (Nat.mod_lt _ hd), by rw [← px,iterate_mod_minimalPeriod_eq]⟩
    · rintro ⟨j,_,rfl⟩
      exact ⟨(prim d hd _).mpr ((minimalPeriod_apply_iterate per j).trans px),
        periodicOrbit_apply_iterate_eq per j⟩
  rw [eq, card_image_iff.mpr, card_range]
  intro i hi j hj e
  rw [Finset.mem_coe,Finset.mem_range,← px] at hi hj
  exact (iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).mp e

theorem certificate (n : ℕ) (hn : 1 ≤ n) :
    (∑ d ∈ n.divisors, d * M d) = 2^n := by
  have h : (rows n hn).card = ∑ d ∈ n.divisors,
      ((rows n hn).filter fun x => minimalPeriod turn x = d).card :=
    card_eq_sum_card_fiberwise (s := rows n hn) (f := minimalPeriod turn) fun x hx => Nat.mem_divisors.mpr ⟨(mem n hn x).mp hx,by omega⟩
  rw [← count n hn, h]
  refine sum_congr rfl fun d hd => ?_
  have dv := (Nat.mem_divisors.mp hd).1
  have pos := Nat.pos_of_dvd_of_pos dv hn
  rw [← marked d pos]
  congr 1
  ext x
  rw [mem_filter,mem,prim,and_iff_right_of_imp (fun e => e.symm ▸ dv)]

end
end Arche.Lessons.Astra.ClaimsPrimesFirst1.Beads
