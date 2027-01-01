import Mathlib

/-! Certificate of `x.grp.sylow.no-simple-below-60.14.solution`. Written in River Pilot, set up with DeepSeek V4.1 Flash (the run does not record its model); read against the text by two Opus 5.6 sessions. -/

namespace Arche.Lessons.EasyPieces.FactorialTests

/-- Part (a): if `p^a` does not divide `(m-1)!`, then no allowed value `k` of `n_p`
satisfies `n ∣ k!`. -/
private lemma part_a (p a m n k : ℕ)
    (hn : n = p ^ a * m) (hm : 1 < m)
    (hf : ¬ p ^ a ∣ Nat.factorial (m - 1))
    (hk : k ∣ m) : ¬ n ∣ Nat.factorial k := by
  intro hnk
  apply hf
  have hm0 : 0 < m := by omega
  have hkm : k ≤ m := Nat.le_of_dvd hm0 hk
  have hkfac : Nat.factorial k ∣ Nat.factorial m :=
    Nat.factorial_dvd_factorial hkm
  have hnm : n ∣ Nat.factorial m := dvd_trans hnk hkfac
  rw [hn] at hnm
  have hfac : Nat.factorial m = m * Nat.factorial (m - 1) := by
    have h := Nat.factorial_succ (m - 1)
    have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel (by omega : 1 ≤ m)
    simpa [hm1] using h
  rw [hfac] at hnm
  rw [Nat.mul_comm (p ^ a) m] at hnm
  exact Nat.dvd_of_mul_dvd_mul_left hm0 hnm

/-- If `k > 1` and `k ≡ 1 [MOD p]`, then `p + 1 ≤ k`. -/
private lemma allowed_k_lower (p k : ℕ) (_hp : Nat.Prime p) (hk : 1 < k)
    (hmod : k ≡ 1 [MOD p]) : p + 1 ≤ k := by
  have h1k : 1 ≤ k := by omega
  obtain ⟨t, ht⟩ :=
    (Nat.modEq_iff_exists_eq_add (n := p) (a := 1) (b := k) h1k).mp hmod.symm
  have htpos : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; simp at ht; omega
    · exact h
  have hpt : p ≤ p * t := by
    have := Nat.mul_le_mul_left p htpos
    simpa using this
  omega

/-- The allowed values of `n_3` for `72 = 3^2 * 8`. -/
private lemma allowed_8 (k : ℕ) (hk : k ∣ 8) (hmod : k ≡ 1 [MOD 3]) :
    k = 1 ∨ k = 4 := by
  have hk8 : k ≤ 8 := Nat.le_of_dvd (by norm_num) hk
  interval_cases k <;> norm_num at hk <;> norm_num at hmod <;> simp

/-- No allowed `k > 1` divides `4!` into `72`. -/
private lemma allowed_gt1_no_div (k : ℕ) (hk1 : 1 < k) (hkd : k ∣ 8)
    (hmod : k ≡ 1 [MOD 3]) : ¬ 72 ∣ Nat.factorial k := by
  rcases allowed_8 k hkd hmod with h | h
  · omega
  · rw [h]
    decide

/-- `4` is an allowed value for `n_3` at `72 = 3^2 * 8`, and `72 ∤ 4! = 24`. -/
private lemma witness_four :
    1 < 4 ∧ 4 ∣ 8 ∧ 4 ≡ 1 [MOD 3] ∧
      ¬ 72 ∣ Nat.factorial 4 ∧ Nat.factorial 4 = 24 := by
  norm_num [Nat.factorial, Nat.ModEq]

/-- `9 = 3^2` divides `7! = 5040 = 9 * 560`. -/
private lemma witness_nine :
    3 ^ 2 ∣ Nat.factorial (8 - 1) ∧
      Nat.factorial (8 - 1) = 5040 ∧ 5040 = 9 * 560 := by
  norm_num [Nat.factorial]

/-- The numerical setup for the counterexample `n = 72`, `p = 3`, `a = 2`, `m = 8`. -/
private lemma witness_setup :
    Nat.Prime 3 ∧ 1 ≤ 2 ∧ 72 = 3 ^ 2 * 8 ∧ ¬ 3 ∣ 8 ∧ 1 < 8 := by
  norm_num

/-- Part (b) is false, with witness `n = 72`, `p = 3`. -/
private lemma part_b_false :
    ¬ (∀ (p a m n : ℕ),
      Nat.Prime p → 1 ≤ a → n = p ^ a * m → ¬ p ∣ m → 1 < m →
      (∃ k : ℕ, 1 < k ∧ k ∣ m ∧ k ≡ 1 [MOD p]) →
      (∀ k : ℕ, 1 < k → k ∣ m → k ≡ 1 [MOD p] → ¬ n ∣ Nat.factorial k) →
      ¬ p ^ a ∣ Nat.factorial (m - 1)) := by
  intro h
  have hb := h 3 2 8 72 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    ⟨4, witness_four.1, witness_four.2.1, witness_four.2.2.1⟩
    allowed_gt1_no_div
  exact hb witness_nine.1

/-- Finite kernel check recording that no `n < 72`, at any prime `p`, is a
counterexample to (b).  The bounds `p < 8`, `a < 6`, `m < 36` are derived below
from `p^a * m < 72` and the existence of an allowed `k > 1`. -/
private lemma no_below_72_core :
    ∀ p : Fin 8, ∀ a : Fin 6, ∀ m : Fin 36,
      Nat.Prime (p : ℕ) → 1 ≤ (a : ℕ) → ¬ (p : ℕ) ∣ (m : ℕ) → 1 < (m : ℕ) →
      (p : ℕ) ^ (a : ℕ) * (m : ℕ) < 72 →
      (∃ k : Fin ((m : ℕ) + 1),
        1 < (k : ℕ) ∧ (k : ℕ) ∣ (m : ℕ) ∧ (k : ℕ) ≡ 1 [MOD (p : ℕ)]) →
      (∀ k : Fin ((m : ℕ) + 1),
        1 < (k : ℕ) → (k : ℕ) ∣ (m : ℕ) → (k : ℕ) ≡ 1 [MOD (p : ℕ)] →
        ¬ (p : ℕ) ^ (a : ℕ) * (m : ℕ) ∣ Nat.factorial (k : ℕ)) →
      ¬ (p : ℕ) ^ (a : ℕ) ∣ Nat.factorial ((m : ℕ) - 1) := by
  decide

/-- Minimality of the witness `72`: no smaller `n` at any prime `p` is a
counterexample to (b). -/
private lemma no_small_counterexample (p a m n : ℕ)
    (hp : Nat.Prime p) (ha : 1 ≤ a)
    (hn : n = p ^ a * m) (hpm : ¬ p ∣ m) (hm : 1 < m) (hn72 : n < 72)
    (hallowed : ∃ k : ℕ, 1 < k ∧ k ∣ m ∧ k ≡ 1 [MOD p])
    (hfac : ∀ k : ℕ, 1 < k → k ∣ m → k ≡ 1 [MOD p] →
      ¬ n ∣ Nat.factorial k) :
    ¬ p ^ a ∣ Nat.factorial (m - 1) := by
  intro hdiv
  obtain ⟨k0, hk01, hk0d, hk0mod⟩ := hallowed
  have hm0 : 0 < m := by omega
  have hk0le : k0 ≤ m := Nat.le_of_dvd hm0 hk0d
  have hpk : p + 1 ≤ k0 := allowed_k_lower p k0 hp hk01 hk0mod
  have hp2 : 2 ≤ p := hp.two_le
  have hmk : p + 1 ≤ m := le_trans hpk hk0le
  have hp_le_pa : p ≤ p ^ a :=
    le_self_pow₀ (by omega : 1 ≤ p) (by omega : a ≠ 0)
  have hpmul_le : p * (p + 1) ≤ p ^ a * m := by
    have h1 : p * (p + 1) ≤ p ^ a * (p + 1) :=
      Nat.mul_le_mul_right (p + 1) hp_le_pa
    have h2 : p ^ a * (p + 1) ≤ p ^ a * m :=
      Nat.mul_le_mul_left (p ^ a) hmk
    exact le_trans h1 h2
  have hpmul_lt : p * (p + 1) < 72 := by
    rw [← hn] at hpmul_le
    exact lt_of_le_of_lt hpmul_le hn72
  have hp_lt8 : p < 8 := by
    by_contra h
    have hp8 : 8 ≤ p := by omega
    have h72 : 8 * 9 ≤ p * (p + 1) :=
      Nat.mul_le_mul hp8 (by omega : 9 ≤ p + 1)
    omega
  have hpa_le35 : p ^ a ≤ 35 := by
    have hm2 : 2 ≤ m := by omega
    have h2pa : p ^ a * 2 ≤ p ^ a * m := Nat.mul_le_mul_left (p ^ a) hm2
    rw [← hn] at h2pa
    omega
  have ha_lt6 : a < 6 := by
    by_contra h
    have ha6 : 6 ≤ a := by omega
    have h2a : 2 ^ 6 ≤ p ^ a := by
      have h1 : 2 ^ a ≤ p ^ a :=
        pow_le_pow_left₀ (by omega : 0 ≤ (2 : ℕ)) hp2 a
      have h2 : 2 ^ 6 ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha6
      exact le_trans h2 h1
    norm_num at h2a
    omega
  have hm_lt36 : m < 36 := by
    have h2 : 2 ≤ p ^ a := le_trans hp2 hp_le_pa
    have h2m : 2 * m ≤ p ^ a * m := Nat.mul_le_mul_right m h2
    rw [← hn] at h2m
    omega
  have hcore := no_below_72_core ⟨p, hp_lt8⟩ ⟨a, ha_lt6⟩ ⟨m, hm_lt36⟩
    hp ha hpm hm (by rw [← hn]; exact hn72)
    ⟨⟨k0, Nat.lt_succ_of_le hk0le⟩, hk01, hk0d, hk0mod⟩
    (by
      intro k hk1 hkd hkmod
      have h := hfac k hk1 hkd hkmod
      rwa [← hn])
  exact hcore hdiv

theorem main :
    -- (a) The prime-power test is weaker than the test on the allowed values of `n_p`.
    (∀ (p a m n k : ℕ), Nat.Prime p → 1 ≤ a → n = p ^ a * m → ¬ p ∣ m → 1 < m →
      ¬ p ^ a ∣ Nat.factorial (m - 1) →
      k ∣ m → k ≡ 1 [MOD p] → ¬ n ∣ Nat.factorial k) ∧
    -- (b) is false; the smallest witness is `n = 72` with `p = 3`, `a = 2`, `m = 8`.
    (¬ (∀ (p a m n : ℕ),
      Nat.Prime p → 1 ≤ a → n = p ^ a * m → ¬ p ∣ m → 1 < m →
      (∃ k : ℕ, 1 < k ∧ k ∣ m ∧ k ≡ 1 [MOD p]) →
      (∀ k : ℕ, 1 < k → k ∣ m → k ≡ 1 [MOD p] → ¬ n ∣ Nat.factorial k) →
      ¬ p ^ a ∣ Nat.factorial (m - 1))) ∧
    -- The witness data `72 = 3^2 * 8`, `3 ∤ 8`, `8 > 1`.
    (Nat.Prime 3 ∧ 1 ≤ 2 ∧ 72 = 3 ^ 2 * 8 ∧ ¬ 3 ∣ 8 ∧ 1 < 8) ∧
    -- The allowed values of `n_3` for `72 = 3^2 * 8` are `1` and `4`.
    (∀ k : ℕ, k ∣ 8 → k ≡ 1 [MOD 3] → k = 1 ∨ k = 4) ∧
    -- `4` is an allowed value greater than `1`, and `72 ∤ 4! = 24`.
    (1 < 4 ∧ 4 ∣ 8 ∧ 4 ≡ 1 [MOD 3] ∧
      ¬ 72 ∣ Nat.factorial 4 ∧ Nat.factorial 4 = 24) ∧
    -- `72 ∤ k!` for every allowed `k > 1`.
    (∀ k : ℕ, 1 < k → k ∣ 8 → k ≡ 1 [MOD 3] → ¬ 72 ∣ Nat.factorial k) ∧
    -- `9 = 3^2` divides `7! = 5040 = 9 * 560`.
    (3 ^ 2 ∣ Nat.factorial (8 - 1) ∧
      Nat.factorial (8 - 1) = 5040 ∧ 5040 = 9 * 560) ∧
    -- Minimality: no smaller `n`, at any prime `p`, is a counterexample to (b).
    (∀ (p a m n : ℕ), Nat.Prime p → 1 ≤ a → n = p ^ a * m → ¬ p ∣ m → 1 < m →
      n < 72 →
      (∃ k : ℕ, 1 < k ∧ k ∣ m ∧ k ≡ 1 [MOD p]) →
      (∀ k : ℕ, 1 < k → k ∣ m → k ≡ 1 [MOD p] → ¬ n ∣ Nat.factorial k) →
      ¬ p ^ a ∣ Nat.factorial (m - 1)) := by
  refine ⟨?_, part_b_false, witness_setup, allowed_8,
    witness_four, allowed_gt1_no_div, witness_nine, ?_⟩
  · intro p a m n k hp ha hn hpm hm hf hk hkmod
    exact part_a p a m n k hn hm hf hk
  · exact no_small_counterexample

end Arche.Lessons.EasyPieces.FactorialTests
