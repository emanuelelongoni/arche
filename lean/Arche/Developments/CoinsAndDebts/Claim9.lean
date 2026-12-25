import Arche.Lessons.First.W5Exchange.AllPowers

set_option autoImplicit false

namespace Arche.Developments.CoinsAndDebts.Claim9

open Filter Topology Finset
open Arche.Lessons.First.W5Near.Series Arche.Lessons.First.W5Exchange
open Arche.Lessons.First.W5Exchange.AllPowers (zeta)

/-!
Certificate for the claim `m9` of `dev.ana.exchange.double-sum.coins-and-debts`, stated in the
problem "All the powers".

The exponent `s ≥ 2` and the base `n ≥ 2` are written `s + 2` and `n + 2` with `s, n ≥ 0`. The row
of the text is the exponent, the column the base. `ConvergesTo v t` says that the partial sums of
`v 0 + v 1 + ⋯` go to `t`. `HasSum` over the pairs is the total without order: the sums over finite
sets of places come as near to it as one likes, once the sets contain a suitable finite set.
-/

/-- The entry `1/n^s` of the first table, for the pair `(n - 2, s - 2)`. -/
noncomputable def entry (p : ℕ × ℕ) : ℝ := 1 / ((p.1 : ℝ) + 2) ^ (p.2 + 2)

theorem summable_entry : Summable entry :=
  summable_of_sum_le (fun p => by unfold entry; positivity) fun F =>
    (sum_le_sum fun p _ => Real.le_norm_self (entry p)).trans (AllPowers.finite_part F)

/-- The total of a table in which all sizes have a finite sum, found with the column sums. -/
theorem total {g : ℕ × ℕ → ℝ} {c : ℕ → ℝ} {t : ℝ} (hg : Summable g)
    (hc : ∀ n, ConvergesTo (fun s => g (n, s)) (c n)) (ht : ConvergesTo c t) : HasSum g t := by
  have h1 : ∀ n, HasSum (fun s => g (n, s)) (c n) := fun n =>
    (hg.prod_factor n).hasSum_iff_tendsto_nat.2 (hc n)
  have h2 := hg.hasSum.prod_fiberwise h1
  rw [← tendsto_nhds_unique h2.tendsto_sum_nat ht]
  exact hg.hasSum

theorem columns_total : ConvergesTo (fun n : ℕ => 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) 1 := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
  rw [sub_zero] at h
  exact h.congr fun J => (AllPowers.sum_rows J).symm

theorem columns_total_signs :
    ConvergesTo (fun n : ℕ => 1 / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 3)) (1 / 2) := by
  have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
    (tendsto_add_atTop_nat 1)).const_sub (1 / 2)
  rw [sub_zero] at h
  refine h.congr fun J => ?_
  rw [AllPowers.sum_rows_signs, Function.comp_apply]
  push_cast
  ring

/-- The claim `m9`. -/
theorem certificate :
    -- `ζ(s) = 1 + 1/2^s + 1/3^s + ⋯` for `s ≥ 2`, and the row `s` has the sum `ζ(s) - 1`
    (∀ s ≥ 2, ConvergesTo (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ s) (zeta s) ∧
      ConvergesTo (fun n : ℕ => 1 / ((n + 2 : ℕ) : ℝ) ^ s) (zeta s - 1)) ∧
    -- the column `n` has the sum `1/(n(n-1)) = 1/(n-1) - 1/n`,
    (∀ n : ℕ, n ≥ 2 → ConvergesTo (fun s => 1 / (n : ℝ) ^ (s + 2)) (1 / (n * (n - 1))) ∧
      1 / ((n : ℝ) * (n - 1)) = 1 / (n - 1) - 1 / n) ∧
    -- and with the signs `(-1)^s` the sum `1/(n(n+1)) = 1/n - 1/(n+1)`
    (∀ n : ℕ, n ≥ 2 →
      ConvergesTo (fun s => (-1) ^ (s + 2) * (1 / (n : ℝ) ^ (s + 2))) (1 / (n * (n + 1))) ∧
      1 / ((n : ℝ) * (n + 1)) = 1 / n - 1 / (n + 1)) ∧
    -- the sum of all `1/n^s` over `n, s ≥ 2` is `1`, without order
    HasSum (fun p : ℕ × ℕ => 1 / ((p.1 + 2 : ℕ) : ℝ) ^ (p.2 + 2)) 1 ∧
    -- and `(ζ(2) - 1) + (ζ(3) - 1) + ⋯ = 1`
    ConvergesTo (fun s => zeta (s + 2) - 1) 1 ∧
    -- the sizes in the second table have the total `1`,
    HasSum (fun p : ℕ × ℕ => |(-1) ^ (p.2 + 2) * (1 / ((p.1 + 2 : ℕ) : ℝ) ^ (p.2 + 2))|) 1 ∧
    -- its entries have the total `1/2`,
    HasSum (fun p : ℕ × ℕ => (-1) ^ (p.2 + 2) * (1 / ((p.1 + 2 : ℕ) : ℝ) ^ (p.2 + 2))) (1 / 2) ∧
    -- and `(ζ(2) - 1) - (ζ(3) - 1) + ⋯ = 1/2`
    ConvergesTo (fun s => (-1) ^ (s + 2) * (zeta (s + 2) - 1)) (1 / 2) := by
  have sg (s : ℕ) : (-1 : ℝ) ^ (s + 2) = (-1) ^ s := by rw [pow_add]; norm_num
  have ab (p : ℕ × ℕ) : |(-1 : ℝ) ^ p.2 * entry p| = entry p := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by unfold entry; positivity)]
  have h1 : HasSum entry 1 := total summable_entry AllPowers.row columns_total
  have hs : Summable fun p : ℕ × ℕ => (-1 : ℝ) ^ p.2 * entry p :=
    Summable.of_abs (by simpa only [ab] using summable_entry)
  have h2 : HasSum (fun p : ℕ × ℕ => (-1 : ℝ) ^ p.2 * entry p) (1 / 2) :=
    total hs AllPowers.row_signs columns_total_signs
  obtain ⟨-, a1, a2⟩ := AllPowers.all_powers
  refine ⟨fun s hs => ⟨AllPowers.zeta_spec hs, ?_⟩, ?_, ?_, ?_, a1, ?_, ?_, ?_⟩
  · simpa only [Nat.cast_add, Nat.cast_ofNat] using AllPowers.zeta_sub_one hs
  · intro n hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have e : 1 / (((j + 2 : ℕ) : ℝ) * ((j + 2 : ℕ) - 1))
        = 1 / (((j + 2 : ℕ) : ℝ) - 1) - 1 / ((j + 2 : ℕ) : ℝ) := by
      have h3 : (j : ℝ) + 2 - 1 ≠ 0 := by
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        linarith
      push_cast
      field_simp
      ring
    refine ⟨?_, e⟩
    rw [e]
    convert AllPowers.row j using 3 <;> push_cast <;> ring
  · intro n hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have e : 1 / (((j + 2 : ℕ) : ℝ) * ((j + 2 : ℕ) + 1))
        = 1 / ((j + 2 : ℕ) : ℝ) - 1 / (((j + 2 : ℕ) : ℝ) + 1) := by
      push_cast
      field_simp
      ring
    refine ⟨?_, e⟩
    rw [e]
    simp only [sg]
    convert AllPowers.row_signs j using 3 <;> push_cast <;> ring
  · simp only [Nat.cast_add, Nat.cast_ofNat]
    exact h1
  · simp only [sg, Nat.cast_add, Nat.cast_ofNat]
    exact (funext ab : (fun p : ℕ × ℕ => |(-1 : ℝ) ^ p.2 * entry p|) = entry) ▸ h1
  · simpa only [sg, entry, Nat.cast_add, Nat.cast_ofNat] using h2
  · simpa only [sg] using a2

end Arche.Developments.CoinsAndDebts.Claim9
