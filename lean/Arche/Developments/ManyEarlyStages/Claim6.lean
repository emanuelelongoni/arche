import Arche.Developments.ManyEarlyStages.Claim1
import Mathlib.Tactic

set_option autoImplicit false

/-!
Certificate for the claim `m6` of `dev.top.filters.nets-suffice.many-early-stages`, stated in the
problem "Two limits at once".

The stages are the elements of `ℕ+ × ℕ+`; a pair is later if both entries are at least as large. The
family `a m n` is read as the net `p ↦ a p.1 p.2`.
-/

namespace Arche.Developments.ManyEarlyStages.Claim6

open Set Arche.FilterNet
open Arche.Lessons.First.W4Topology.Nets (Converges)
open Arche.Lessons.First.W4Topology.NetsOfNumbers (converges_iff_eps)
open Claim1 (stages_pnat)

/-- The family as a net on the pairs. -/
def net (a : ℕ+ → ℕ+ → ℝ) : ℕ+ × ℕ+ → ℝ := fun p => a p.1 p.2

theorem net_iff (a : ℕ+ → ℕ+ → ℝ) (L : ℝ) : Converges (net a) L ↔
    ∀ ε > 0, ∃ M N : ℕ+, ∀ m n, M ≤ m → N ≤ n → |a m n - L| < ε := by
  rw [converges_iff_eps]
  exact forall₂_congr fun ε _ => ⟨fun ⟨p, hp⟩ => ⟨p.1, p.2, fun m n hm hn => hp (m, n) ⟨hm, hn⟩⟩,
    fun ⟨M, N, h⟩ => ⟨(M, N), fun q hq => h q.1 q.2 hq.1 hq.2⟩⟩

/-- The first part, for the rows. -/
theorem rows {a : ℕ+ → ℕ+ → ℝ} {L : ℝ} {r : ℕ+ → ℝ} (h : Converges (net a) L)
    (hr : ∀ m, Converges (a m) (r m)) : Converges r L := by
  refine (converges_iff_eps _ _).2 fun ε hε => ?_
  obtain ⟨M, N, hMN⟩ := (net_iff a L).1 h _ (half_pos hε)
  refine ⟨M, fun m hm => ?_⟩
  obtain ⟨K, hK⟩ := (converges_iff_eps _ _).1 (hr m) _ (half_pos hε)
  have h1 := abs_lt.1 (hMN m (max N K) hm (le_max_left _ _))
  have h2 := abs_lt.1 (hK (max N K) (le_max_right _ _))
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- The roles of `m` and `n` exchanged. -/
theorem swap {a : ℕ+ → ℕ+ → ℝ} {L : ℝ} (h : Converges (net a) L) :
    Converges (net fun n m => a m n) L := by
  refine (net_iff _ L).2 fun ε hε => ?_
  obtain ⟨M, N, hMN⟩ := (net_iff a L).1 h ε hε
  exact ⟨N, M, fun n m hn hm => hMN m n hm hn⟩

/-- `m / (m + n) → 0` for fixed `m`. -/
theorem row_zero (m : ℕ+) : Converges (fun n : ℕ+ => (m : ℝ) / (m + n)) 0 := by
  refine (converges_iff_eps _ _).2 fun ε hε => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt ((m : ℝ) / ε)
  refine ⟨k.succPNat, fun n hn => ?_⟩
  have hm : (0 : ℝ) < m := by exact_mod_cast m.pos
  have hn' : (k : ℝ) + 1 ≤ n := by exact_mod_cast (PNat.coe_le_coe _ _).2 hn
  have hk0 := (div_lt_iff₀ hε).1 hk
  have hpos : (0 : ℝ) < m + n := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [sub_zero, abs_of_pos (div_pos hm hpos), div_lt_iff₀ hpos]
  nlinarith [mul_pos hε hm]

/-- `m / (m + n) → 1` for fixed `n`. -/
theorem column_one (n : ℕ+) : Converges (fun m : ℕ+ => (m : ℝ) / (m + n)) 1 := by
  refine (converges_iff_eps _ _).2 fun ε hε => ?_
  obtain ⟨M, hM⟩ := (converges_iff_eps _ _).1 (row_zero n) ε hε
  refine ⟨M, fun m hm => ?_⟩
  have h := hM m hm
  have h1 : (0 : ℝ) < m := by exact_mod_cast m.pos
  have h2 : (0 : ℝ) < n := by exact_mod_cast n.pos
  have : (m : ℝ) / (m + n) - 1 = -((n : ℝ) / (n + m) - 0) := by
    field_simp
    ring
  rwa [this, abs_neg]

theorem limit_unique {x : ℕ+ → ℝ} {s t : ℝ} (hs : Converges x s) (ht : Converges x t) : s = t :=
  (Claim1.certificate.{0, 0}).2.2.2.2.2.2.1 ℕ+ ℝ x s t stages_pnat hs ht

/-- A sequence is unbounded. -/
def Unbounded (x : ℕ+ → ℝ) : Prop := ¬ ∃ B : ℝ, ∀ n, |x n| ≤ B

theorem unbounded_id : Unbounded fun n : ℕ+ => (n : ℝ) := by
  rintro ⟨B, hB⟩
  obtain ⟨k, hk⟩ := exists_nat_gt B
  have : (k.succPNat : ℝ) ≤ B := (le_abs_self _).trans (hB k.succPNat)
  rw [Nat.succPNat_coe] at this
  push_cast at this
  linarith

open Classical in
/-- The rows in `S` are `1, 2, 3, …`, and the others are `0`. -/
noncomputable def growing (S : Finset ℕ+) (m n : ℕ+) : ℝ := if m ∈ S then n else 0

theorem growing_converges (S : Finset ℕ+) :
    ∃ M : ℕ+, (∀ m n, M ≤ m → growing S m n = 0) ∧ Converges (net (growing S)) 0 := by
  obtain ⟨M, hM⟩ := S.exists_le
  have h0 (m n : ℕ+) (hm : M + 1 ≤ m) : growing S m n = 0 := by
    have : m ∉ S := fun h => ((PNat.lt_add_right M 1).trans_le hm).not_ge (hM m h)
    simp [growing, this]
  refine ⟨M + 1, h0, (net_iff _ _).2 fun ε hε => ⟨M + 1, 1, fun m n hm _ => ?_⟩⟩
  rw [h0 m n hm]
  simpa using hε

/-- The claim `m6`. -/
theorem certificate :
    (Stages (ℕ+ × ℕ+) ∧ ∀ p q : ℕ+ × ℕ+, p ≤ q ↔ p.1 ≤ q.1 ∧ p.2 ≤ q.2) ∧
    -- the limits of the rows converge to the limit of the net, and so do those of the columns
    (∀ (a : ℕ+ → ℕ+ → ℝ) (L : ℝ), Converges (net a) L →
      (∀ r : ℕ+ → ℝ, (∀ m, Converges (fun n => a m n) (r m)) → Converges r L) ∧
      ∀ c : ℕ+ → ℝ, (∀ n, Converges (fun m => a m n) (c n)) → Converges c L) ∧
    -- `m / (m + n)`
    ((∀ m : ℕ+, Converges (fun n : ℕ+ => (m : ℝ) / (m + n)) 0) ∧
      (∀ n : ℕ+, Converges (fun m : ℕ+ => (m : ℝ) / (m + n)) 1) ∧
      ¬ ∃ L, Converges (net fun m n => (m : ℝ) / (m + n)) L) ∧
    -- the first row is `1, 2, 3, …` and all others are `0`; infinitely many stages are not later
    -- than `(2, 1)`
    (Converges (net fun m n => if m = 1 then (n : ℝ) else 0) 0 ∧
      (∀ p : ℕ+ × ℕ+, (2, 1) ≤ p → net (fun m n => if m = 1 then (n : ℝ) else 0) p = 0) ∧
      {p : ℕ+ × ℕ+ | ¬ (2, 1) ≤ p}.Infinite ∧
      ¬ ∃ B : ℝ, ∀ p, |net (fun m n => if m = 1 then (n : ℝ) else 0) p| ≤ B) ∧
    -- in a convergent net only finitely many rows are unbounded
    (∀ (a : ℕ+ → ℕ+ → ℝ) (L : ℝ), Converges (net a) L →
      (∃ M, ∀ m ≥ M, ¬ Unbounded (a m)) ∧ {m | Unbounded (a m)}.Finite) ∧
    -- any finite set of rows can be the set of the unbounded ones, for example the first `k` rows
    (∀ S : Finset ℕ+, ∃ a : ℕ+ → ℕ+ → ℝ, Converges (net a) 0 ∧ ∀ m, Unbounded (a m) ↔ m ∈ S) ∧
    ∀ k : ℕ, ∃ a : ℕ+ → ℕ+ → ℝ, Converges (net a) 0 ∧ ∀ m : ℕ+, Unbounded (a m) ↔ (m : ℕ) ≤ k := by
  have two (m : ℕ+) (hm : 2 ≤ m) : m ≠ 1 := by
    rintro rfl
    exact absurd hm (by decide)
  have rowsOf (S : Finset ℕ+) : ∃ a : ℕ+ → ℕ+ → ℝ, Converges (net a) 0 ∧
      ∀ m, Unbounded (a m) ↔ m ∈ S := by
    refine ⟨growing S, (growing_converges S).choose_spec.2, fun m => ?_⟩
    by_cases h : m ∈ S
    · have : growing S m = fun n : ℕ+ => (n : ℝ) := funext fun n => by simp [growing, h]
      simp only [this, h, iff_true]
      exact unbounded_id
    · have : growing S m = fun _ => 0 := funext fun n => by simp [growing, h]
      simp only [this, h, iff_false]
      exact fun hu => hu ⟨0, by simp⟩
  refine ⟨⟨⟨⟨(1, 1)⟩, fun p q => ⟨(max p.1 q.1, max p.2 q.2), ⟨le_max_left _ _, le_max_left _ _⟩,
      ⟨le_max_right _ _, le_max_right _ _⟩⟩⟩, fun _ _ => Iff.rfl⟩,
    fun a L h => ⟨fun r hr => rows h hr, fun c hc => rows (swap h) hc⟩,
    ⟨row_zero, column_one, fun ⟨L, h⟩ => ?_⟩, ⟨?_, fun p hp => ?_, ?_, fun ⟨B, hB⟩ => ?_⟩,
    fun a L h => ?_, rowsOf, fun k => ?_⟩
  · -- the rows give `L = 0`, the columns `L = 1`
    have h0 := limit_unique (rows h row_zero) fun _ _ hx => ⟨1, fun _ _ => hx⟩
    have h1 := limit_unique (rows (swap h) column_one) fun _ _ hx => ⟨1, fun _ _ => hx⟩
    exact zero_ne_one (h0.symm.trans h1)
  · refine (net_iff _ _).2 fun ε hε => ⟨2, 1, fun m n hm _ => ?_⟩
    simpa [two m hm] using hε
  · simp [net, two p.1 hp.1]
  · refine infinite_of_injective_forall_mem (f := fun n : ℕ+ => ((1, n) : ℕ+ × ℕ+))
      (fun m n h => congrArg Prod.snd h) fun n h => ?_
    exact two 1 h.1 rfl
  · exact unbounded_id ⟨B, fun n => by simpa [net] using hB (1, n)⟩
  · obtain ⟨M, N, hMN⟩ := (net_iff a L).1 h 1 one_pos
    have bounded (m : ℕ+) (hm : M ≤ m) : ¬ Unbounded (a m) := by
      refine not_not.2 ?_
      obtain ⟨B, hB⟩ := ((finite_Iio N).image fun n => |a m n|).bddAbove
      refine ⟨max B (|L| + 1), fun n => ?_⟩
      rcases lt_or_ge n N with hn | hn
      · exact (hB (mem_image_of_mem _ hn)).trans (le_max_left _ _)
      · refine le_trans ?_ (le_max_right _ _)
        linarith [hMN m n hm hn, abs_sub_abs_le_abs_sub (a m n) L]
    exact ⟨⟨M, bounded⟩, (finite_Iio M).subset fun m hm =>
      lt_of_not_ge fun h => bounded m h hm⟩
  · obtain ⟨a, ha, h⟩ := rowsOf (Finset.Iio k.succPNat)
    refine ⟨a, ha, fun m => (h m).trans ?_⟩
    rw [Finset.mem_Iio, ← PNat.coe_lt_coe, Nat.succPNat_coe, Nat.lt_succ_iff]

end Arche.Developments.ManyEarlyStages.Claim6
