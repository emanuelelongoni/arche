import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Data.Int.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Instances.ZMod

set_option autoImplicit false

namespace Arche.Developments.DoublingForEver.Claim9

open Finset Topology

/-!
Certificate for the claim `m9` of `dev.ana.tauberian.methods.doubling-for-ever`, stated in the problem
"Endless to the left".
-/

/-- The 10-adic integers, the numbers with endlessly many digits to the left. Such a number is given by
its last `n` digits for every `n`, that is by a number modulo `10^n`, and these must fit together. Two
of them are near if many of their last digits agree. -/
def TenAdic : Subring (∀ n : ℕ, ZMod (10 ^ n)) where
  carrier := {x | ∀ (m n : ℕ) (h : m ≤ n),
    ZMod.castHom (pow_dvd_pow 10 h) (ZMod (10 ^ m)) (x n) = x m}
  zero_mem' _ _ _ := map_zero _
  one_mem' _ _ _ := map_one _
  add_mem' hx hy m n h := by rw [Pi.add_apply, map_add, hx m n h, hy m n h, Pi.add_apply]
  mul_mem' hx hy m n h := by rw [Pi.mul_apply, map_mul, hx m n h, hy m n h, Pi.mul_apply]
  neg_mem' hx m n h := by rw [Pi.neg_apply, map_neg, hx m n h, Pi.neg_apply]

/-- Modulo `10^n` the higher powers of `10` vanish. -/
lemma high {n i : ℕ} (h : n ≤ i) : (10 : ZMod (10 ^ n)) ^ i = 0 := by
  have := (ZMod.natCast_eq_zero_iff (10 ^ i) (10 ^ n)).2 (pow_dvd_pow 10 h)
  exact_mod_cast this

/-- In every ring, `9 (1 + 10 + ... + 10^(n-1)) = 10^n - 1`. -/
lemma ones {R : Type*} [CommRing R] (n : ℕ) : 9 * ∑ i ∈ range n, (10 : R) ^ i = 10 ^ n - 1 := by
  rw [← mul_geom_sum (10 : R) n]
  norm_num

/-- The number `…1111`. -/
def u : TenAdic := ⟨fun n => ∑ i ∈ range n, 10 ^ i, fun m n h => by
  rw [map_sum, ← sum_subset (range_subset_range.2 h) fun i _ hi => ?_]
  · exact sum_congr rfl fun i _ => by rw [map_pow, map_ofNat]
  · rw [map_pow, map_ofNat, high (by simpa using hi)]⟩

/-- `1 + 10 + 100 + ...` converges to `…1111`. -/
lemma sum_u : HasSum (fun i : ℕ => (10 : TenAdic) ^ i) u := by
  refine (IsInducing.hasSum_iff (g := TenAdic.subtype) .subtypeVal _ _).1 (Pi.hasSum.2 fun n => ?_)
  exact hasSum_sum_of_ne_finset_zero (s := range n) fun i hi => high (by simpa using hi)

lemma nine_u : 9 * u + 1 = 0 := by
  refine Subtype.ext (funext fun n => ?_)
  change 9 * ∑ i ∈ range n, (10 : ZMod (10 ^ n)) ^ i + 1 = 0
  rw [ones, high le_rfl]
  ring

/-- The claim `m9`. -/
theorem certificate :
    -- the usual numbers, for every `n`
    (∀ n : ℕ, ∑ i ∈ range n, 9 * (10 : ℤ) ^ i = 10 ^ n - 1) ∧
    (∀ n : ℕ, -1 / 9 - ∑ i ∈ range n, (10 : ℚ) ^ i = -10 ^ n / 9) ∧
    -- the congruences modulo `10^n`
    (∀ n : ℕ, ∑ i ∈ range n, 9 * (10 : ℤ) ^ i ≡ -1 [ZMOD 10 ^ n]) ∧
    (∀ n : ℕ, 9 * ∑ i ∈ range n, (10 : ℤ) ^ i + 1 ≡ 0 [ZMOD 10 ^ n]) ∧
    -- in the 10-adic integers `9 + 90 + 900 + ...` converges, and its only sum is `-1`
    (∀ v : TenAdic, HasSum (fun i : ℕ => 9 * (10 : TenAdic) ^ i) v ↔ v = -1) ∧
    -- `1 + 10 + 100 + ...` converges there, and its only sum is the only `v` with `9 v + 1 = 0`
    (∃ v : TenAdic, HasSum (fun i : ℕ => (10 : TenAdic) ^ i) v) ∧
    (∀ v : TenAdic, HasSum (fun i : ℕ => (10 : TenAdic) ^ i) v ↔ 9 * v + 1 = 0) := by
  have first (n : ℕ) : ∑ i ∈ range n, 9 * (10 : ℤ) ^ i = 10 ^ n - 1 := by rw [← mul_sum, ones]
  have nine : HasSum (fun i : ℕ => 9 * (10 : TenAdic) ^ i) (-1) := by
    rw [← eq_neg_of_add_eq_zero_left nine_u]
    exact sum_u.mul_left 9
  refine ⟨first, fun n => ?_, fun n => ?_, fun n => ?_, fun v => ⟨fun h => h.unique nine, ?_⟩,
    ⟨u, sum_u⟩, fun v => ⟨fun h => h.unique sum_u ▸ nine_u, fun h => ?_⟩⟩
  · have := ones (R := ℚ) n
    linarith
  · rw [first]
    exact (Int.modEq_iff_dvd.2 ⟨-1, by ring⟩)
  · rw [ones]
    exact (Int.modEq_iff_dvd.2 ⟨-1, by ring⟩)
  · rintro rfl
    exact nine
  · -- `v (9 · …1111 + 1) - …1111 (9 v + 1) = 0`, and the left side is `v - …1111`
    have : v = u := by linear_combination v * nine_u - u * h
    exact this ▸ sum_u

end Arche.Developments.DoublingForEver.Claim9
