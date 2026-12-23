import Mathlib
import Arche.Lessons.Mixing.MixingTime
import Arche.Lessons.MarkovChains.Metropolis

open Matrix Finset Filter Topology
open Arche.Lessons.Positive.Stationary Arche.Lessons.Positive.Convergence
open Arche.Lessons.Mixing.Shared Arche.Lessons.Mixing.Distance
open Arche.Lessons.MarkovChains.Metropolis (Irred)
noncomputable section
namespace Arche.Lessons.Mixing.FalsePeriodic
variable {n : ℕ} [NeZero n]

/-- From `x` the chain goes to `x + 1` with probability one. -/
def cycle (n : ℕ) : Matrix (ZMod n) (ZMod n) ℝ := fun x y => if y = x + 1 then 1 else 0

/-- The uniform distribution. -/
def unif (n : ℕ) : ZMod n → ℝ := fun _ => 1 / n

lemma cycle_chain : Chain (cycle n) :=
  ⟨fun i j => by unfold cycle; split_ifs <;> norm_num, fun i => by simp [cycle]⟩

lemma unif_mem : unif n ∈ simplex (ZMod n) := by
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  refine ⟨fun _ => by unfold unif; positivity, ?_⟩
  simp [unif, ZMod.card, this]

/-- After `t` steps the chain that began at `x` is at `x + t`. -/
lemma cycle_pow (t : ℕ) (x y : ZMod n) :
    (cycle n ^ t) x y = if y = x + t then 1 else 0 := by
  induction t generalizing y with
  | zero => simp [Matrix.one_apply, eq_comm]
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, ite_mul, one_mul, zero_mul]
    rw [sum_ite_eq' univ (x + (t : ZMod n)) fun z => cycle n z y]
    simp [cycle, add_assoc]

/-- Step 1: `y` is reached from `x` after as many steps as the residue `y - x` says. -/
lemma cycle_irred : Irred (cycle n) := fun x y => by
  refine ⟨(y - x).val, ?_⟩
  rw [cycle_pow, ZMod.natCast_zmod_val, add_sub_cancel, ite_eq_left rfl]
  exact one_pos

/-- The equation `π P = π` says `π (x - 1) = π x`. -/
lemma vecMul_cycle (π : ZMod n → ℝ) (x : ZMod n) : (π ᵥ* cycle n) x = π (x - 1) := by
  have e (z : ZMod n) : x = z + 1 ↔ z = x - 1 := by rw [eq_sub_iff_add_eq, eq_comm]
  simp [vecMul, dotProduct, cycle, e]

lemma unif_stationary : unif n ᵥ* cycle n = unif n := by
  funext x; rw [vecMul_cycle]; rfl

lemma stationary_unique {π : ZMod n → ℝ} (hπ : π ∈ simplex (ZMod n))
    (st : π ᵥ* cycle n = π) : π = unif n := by
  have shift (x : ZMod n) : π (x + 1) = π x := by
    rw [← congrFun st (x + 1), vecMul_cycle, add_sub_cancel_right]
  have const (k : ℕ) : π k = π 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, shift, ih]
  have all (x : ZMod n) : π x = π 0 := by
    rw [← ZMod.natCast_zmod_val x, const]
  have s := hπ.2
  simp_rw [all] at s
  rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul] at s
  funext x
  rw [all, unif, eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne n)), mul_comm, s]

/-- Step 2: the sum of the smaller values is `1/n`. -/
lemma row_distance (t : ℕ) (x : ZMod n) :
    tv ((cycle n ^ t) x) (unif n) = 1 - 1 / n := by
  rw [tv_eq_min (pow_row_mem cycle_chain t x) unif_mem]
  congr 1
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have u1 : (1 : ℝ) / n ≤ 1 := by rw [div_le_one (by linarith)]; exact n1
  have u0 : (0 : ℝ) ≤ 1 / n := by positivity
  have e (y : ZMod n) : min ((cycle n ^ t) x y) (unif n y) =
      if y = x + t then (1 : ℝ) / n else 0 := by
    rw [cycle_pow, unif]
    split_ifs
    · exact min_eq_right u1
    · exact min_eq_left u0
  simp_rw [e]
  simp

lemma cycle_distance (t : ℕ) : d (cycle n) (unif n) t = 1 - 1 / n := by
  obtain ⟨x, h⟩ := d_attained (cycle n) (unif n) t
  rw [h, row_distance]

/-- prob.mixing.false-periodic.witness: for every `n ≥ 2` the walk round the cycle is
irreducible, its only stationary distribution is uniform, and `d(t) = 1 - 1/n` for all `t`,
which does not tend to zero. -/
theorem falsePeriodic (hn : 2 ≤ n) :
    Chain (cycle n) ∧ Irred (cycle n) ∧
    (∀ π : ZMod n → ℝ, (π ∈ simplex (ZMod n) ∧ π ᵥ* cycle n = π) ↔ π = unif n) ∧
    (∀ t, d (cycle n) (unif n) t = 1 - 1 / n) ∧
    ¬Tendsto (d (cycle n) (unif n)) atTop (𝓝 0) := by
  refine ⟨cycle_chain, cycle_irred, fun π => ⟨fun h => stationary_unique h.1 h.2, ?_⟩,
    cycle_distance, fun h => ?_⟩
  · rintro rfl
    exact ⟨unif_mem, unif_stationary⟩
  · have e : d (cycle n) (unif n) = fun _ => 1 - 1 / (n : ℝ) := funext cycle_distance
    rw [e] at h
    have z := tendsto_nhds_unique h tendsto_const_nhds
    have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have : 1 / (n : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith

/-- The false claim itself is refuted. -/
theorem claim_false : ¬∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S]
    (P : Matrix S S ℝ) (π : S → ℝ), Chain P → Irred P → π ∈ simplex S → π ᵥ* P = π →
    Tendsto (d P π) atTop (𝓝 0) := fun h =>
  (falsePeriodic (n := 2) le_rfl).2.2.2.2
    (h (ZMod 2) (cycle 2) (unif 2) cycle_chain cycle_irred unif_mem unif_stationary)

end Arche.Lessons.Mixing.FalsePeriodic
