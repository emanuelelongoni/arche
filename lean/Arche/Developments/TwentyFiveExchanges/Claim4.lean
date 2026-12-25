import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.TwentyFiveExchanges.Claim4

/-!
Certificate for the claim `m4` of `dev.grp.permutations.sign.twenty-five-exchanges`, stated in the
problem "The sign of a perfect shuffle".

The places of a deck of `2 k` cards are the numbers `0, ..., 2 k - 1`, the elements of
`Fin (2 * k)`.
-/

open Equiv Finset

/-- The place to which the shuffle moves the card in place `i`: the upper half goes from `i` to
`2 i`, the lower half from `k + j` to `2 j + 1`. -/
def place (k i : ℕ) : ℕ := if i < k then 2 * i else 2 * (i - k) + 1

/-- `σ` is the perfect shuffle of `2 k` cards: it moves every card as `place` says. -/
def IsShuffle (k : ℕ) (σ : Perm (Fin (2 * k))) : Prop := ∀ i, (σ i : ℕ) = place k i

/-- The rule `place` is a permutation of the places. -/
theorem exists_shuffle (k : ℕ) : ∃ σ : Perm (Fin (2 * k)), IsShuffle k σ := by
  have hlt : ∀ i : Fin (2 * k), place k i < 2 * k := by
    intro i
    have := i.2
    unfold place
    split_ifs <;> omega
  let f : Fin (2 * k) → Fin (2 * k) := fun i => ⟨place k i, hlt i⟩
  have hf : Function.Injective f := by
    intro i j h
    have h' : place k i = place k j := congrArg Fin.val h
    apply Fin.ext
    unfold place at h'
    split_ifs at h' <;> omega
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), fun i => rfl⟩

/-- The sign of a permutation of `0, ..., n - 1` that is given by a rule `g` for numbers: one factor
`-1` for each pair in the wrong order. -/
theorem sign_eq_prod_range {n : ℕ} (σ : Perm (Fin n)) (g : ℕ → ℕ) (h : ∀ i, (σ i : ℕ) = g i) :
    Perm.sign σ = ∏ j ∈ range n, ∏ i ∈ range j, (if g i < g j then 1 else -1) := by
  rw [Perm.sign_eq_prod_prod_Iio,
    ← Fin.prod_univ_eq_prod_range (fun j => ∏ i ∈ range j, (if g i < g j then (1 : ℤˣ) else -1)) n]
  refine prod_congr rfl fun j _ => ?_
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_Iio, prod_map]
  refine prod_congr rfl fun i _ => ?_
  simp only [Fin.lt_def, h, Fin.valEmbedding_apply]

/-- The sign of the shuffle. -/
theorem sign_shuffle {k : ℕ} {σ : Perm (Fin (2 * k))} (hσ : IsShuffle k σ) :
    Perm.sign σ = (-1) ^ (k * (k - 1) / 2) := by
  rw [sign_eq_prod_range σ (place k) hσ, two_mul, prod_range_add]
  have h1 : ∏ j ∈ range k, ∏ i ∈ range j, (if place k i < place k j then (1 : ℤˣ) else -1) = 1 := by
    refine prod_eq_one fun j hj => prod_eq_one fun i hi => ?_
    rw [mem_range] at hi hj
    rw [ite_eq_left]
    unfold place
    split_ifs <;> omega
  have h2 : ∀ j ∈ range k,
      ∏ i ∈ range (k + j), (if place k i < place k (k + j) then (1 : ℤˣ) else -1) =
        (-1) ^ (k - 1 - j) := by
    intro j hj
    rw [mem_range] at hj
    obtain ⟨d, rfl⟩ : ∃ d, k = j + 1 + d := ⟨k - (j + 1), by omega⟩
    rw [prod_range_add, prod_range_add]
    have a1 : ∏ i ∈ range (j + 1),
        (if place (j + 1 + d) i < place (j + 1 + d) (j + 1 + d + j) then (1 : ℤˣ) else -1) = 1 := by
      refine prod_eq_one fun i hi => ?_
      rw [mem_range] at hi
      rw [ite_eq_left]
      unfold place
      split_ifs <;> omega
    have a2 : ∏ i ∈ range d, (if place (j + 1 + d) (j + 1 + i) <
        place (j + 1 + d) (j + 1 + d + j) then (1 : ℤˣ) else -1) = (-1) ^ d := by
      rw [prod_congr rfl (g := fun _ => (-1 : ℤˣ)), prod_const, card_range]
      intro i hi
      rw [mem_range] at hi
      rw [ite_eq_right]
      unfold place
      split_ifs <;> omega
    have a3 : ∏ i ∈ range j, (if place (j + 1 + d) (j + 1 + d + i) <
        place (j + 1 + d) (j + 1 + d + j) then (1 : ℤˣ) else -1) = 1 := by
      refine prod_eq_one fun i hi => ?_
      rw [mem_range] at hi
      rw [ite_eq_left]
      unfold place
      split_ifs <;> omega
    rw [a1, a2, a3, one_mul, mul_one]
    congr 1
    omega
  rw [h1, one_mul, prod_congr rfl h2, prod_range_reflect (fun j => (-1 : ℤˣ) ^ j) k,
    prod_pow_eq_pow_sum, sum_range_id]

/-- `k (k - 1) / 2` is even exactly when 4 divides `k` or `k - 1`. -/
theorem even_iff {k : ℕ} (hk : 1 ≤ k) : Even (k * (k - 1) / 2) ↔ 4 ∣ k ∨ 4 ∣ k - 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r :=
    ⟨n / 4, n % 4, Nat.mod_lt _ (by decide), (Nat.div_add_mod n 4).symm⟩
  have e : (4 * q + r + 1) * (4 * q + r) =
      2 * (2 * (4 * (q * q) + q + 2 * (q * r))) + (r + 1) * r := by ring
  rw [e, Nat.even_iff]
  interval_cases r <;> omega

/-- For 54 cards the card from place 1 is in the place `2 ^ m` after `m` shuffles, up to multiples
of 53. -/
theorem pow_one_apply {σ : Perm (Fin (2 * 27))} (hσ : IsShuffle 27 σ) (m : ℕ) :
    ((σ ^ m) ⟨1, by decide⟩ : ℕ) = 2 ^ m % 53 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', Perm.mul_apply, hσ, ih, pow_succ]
    unfold place
    split_ifs <;> omega

/-- For 54 cards the places that move are all but the first and the last. -/
theorem fixed_iff {σ : Perm (Fin (2 * 27))} (hσ : IsShuffle 27 σ) (i : Fin (2 * 27)) :
    σ i = i ↔ i = ⟨0, by decide⟩ ∨ i = ⟨53, by decide⟩ := by
  have := i.2
  rw [Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, hσ]
  unfold place
  split_ifs <;> simp only <;> omega

/-- For 54 cards all places that move lie on one cycle. -/
theorem isCycle {σ : Perm (Fin (2 * 27))} (hσ : IsShuffle 27 σ) : σ.IsCycle := by
  refine ⟨⟨1, by decide⟩, fun h => ?_, fun y hy => ?_⟩
  · exact absurd ((fixed_iff hσ _).1 h) (by decide)
  · have key : ∀ y : Fin (2 * 27), y ≠ ⟨0, by decide⟩ → y ≠ ⟨53, by decide⟩ →
        ∃ m ∈ List.range 52, 2 ^ m % 53 = (y : ℕ) := by decide +kernel
    have hy' := fun h => hy ((fixed_iff hσ y).2 h)
    obtain ⟨m, -, hm⟩ := key y (fun h => hy' (.inl h)) (fun h => hy' (.inr h))
    exact ⟨m, Fin.ext (by rw [zpow_natCast, pow_one_apply hσ, hm])⟩

/-- For 54 cards exactly two places are fixed. -/
theorem card_fixed {σ : Perm (Fin (2 * 27))} (hσ : IsShuffle 27 σ) :
    #{i | σ i = i} = 2 := by
  simp only [fixed_iff hσ]
  decide +kernel

/-- For 54 cards 52 places move. -/
theorem card_moved {σ : Perm (Fin (2 * 27))} (hσ : IsShuffle 27 σ) :
    #{i | σ i ≠ i} = 52 := by
  simp only [ne_eq, fixed_iff hσ]
  decide +kernel

/-- The claim `m4`. -/
theorem certificate :
    -- for every `k ≥ 1` the shuffle is a permutation of the places
    (∀ k : ℕ, 1 ≤ k → ∃ σ : Perm (Fin (2 * k)), IsShuffle k σ) ∧
    -- its sign, and when it is even
    (∀ k : ℕ, 1 ≤ k → ∀ σ : Perm (Fin (2 * k)), IsShuffle k σ →
      Perm.sign σ = (-1) ^ (k * (k - 1) / 2) ∧ (Perm.sign σ = 1 ↔ 4 ∣ k ∨ 4 ∣ k - 1)) ∧
    -- with 52 and with 54 cards it is odd
    (∀ σ : Perm (Fin (2 * 26)), IsShuffle 26 σ → Perm.sign σ = -1) ∧
    (∀ σ : Perm (Fin (2 * 27)), IsShuffle 27 σ → Perm.sign σ = -1 ∧
      -- with 54 cards all places that move form one cycle; 52 places move and two are fixed
      σ.IsCycle ∧ #{i | σ i ≠ i} = 52 ∧ #{i | σ i = i} = 2) := by
  refine ⟨fun k _ => exists_shuffle k, fun k hk σ hσ => ⟨sign_shuffle hσ, ?_⟩, fun σ hσ => ?_,
    fun σ hσ => ⟨?_, isCycle hσ, card_moved hσ, card_fixed hσ⟩⟩
  · rw [sign_shuffle hσ, neg_one_pow_eq_one_iff_even (by decide), even_iff hk]
  · rw [sign_shuffle hσ, Odd.neg_one_pow (by decide)]
  · rw [sign_shuffle hσ, Odd.neg_one_pow (by decide)]

end Arche.Developments.TwentyFiveExchanges.Claim4
