import Arche.Lessons.First.W8Digits.Seven
import Arche.Lessons.Padic.InverseLimit

/-!
Certificate for the claim `m6` of `dev.nt.digits.expansion.digits-to-the-left`, stated in the section
"Two ways to fill the holes".

The size `|q|_p` of a fraction is Mathlib's `padicNorm p q`, and `ℚ_[p]` is Mathlib's field of
`p`-adic numbers: the Cauchy sequences of fractions for this size, up to sequences that tend to `0`.
`Adic p` is the ring of the page, the systems of remainders. `toPadic` identifies it with Mathlib's
`ℤ_[p]`, the elements of `ℚ_[p]` of size at most `1`.
-/

set_option autoImplicit false

namespace Arche.Developments.DigitsToTheLeft.Claim6

open Arche.Lessons.First.W8Digits Arche.Lessons.First.W8Digits.System
open Arche.Lessons.Padic Filter Topology

instance seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- The systems of remainders are the elements of `ℚ_[p]` of size at most `1`. -/
noncomputable def toPadic (p : ℕ) [Fact p.Prime] : Adic p ≃+* ℤ_[p] :=
  ((RingEquiv.ofBijective (InverseLimit.residues p) InverseLimit.inverseLimit.2.1).trans
    (RingEquiv.subringCongr (by ext; rfl : InverseLimit.systems p = Adic p))).symm

/-- `|a - b|_p ≤ p ^ (-n)` for integers means that `p ^ n` divides the difference. -/
theorem norm_sub_le {p : ℕ} [Fact p.Prime] (a b : ℤ) (n : ℕ) :
    padicNorm p ((a : ℚ) - b) ≤ (p : ℚ) ^ (-(n : ℤ)) ↔ a ≡ b [ZMOD (p : ℤ) ^ n] := by
  rw [← Int.cast_sub, ← padicNorm.dvd_iff_norm_le, Int.modEq_comm, Int.modEq_iff_dvd]
  push_cast
  rfl

/-- Convergence to a fraction for the size at `p`, seen in `ℚ_[p]`. -/
theorem tendsto_padic {p : ℕ} [Fact p.Prime] {c : ℕ → ℤ} {q : ℚ}
    (h : Tendsto (fun n => padicNorm p ((c n : ℚ) - q)) atTop (𝓝 0)) :
    Tendsto (fun n => (c n : ℚ_[p])) atTop (𝓝 (q : ℚ_[p])) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have k : Tendsto (fun n => ((padicNorm p ((c n : ℚ) - q) : ℚ) : ℝ)) atTop (𝓝 ((0 : ℚ) : ℝ)) :=
    (Rat.continuous_coe_real.tendsto 0).comp h
  rw [Rat.cast_zero] at k
  refine k.congr fun n => ?_
  rw [← Padic.eq_padicNorm]
  push_cast
  rfl

/-- No fraction has the square `2`. -/
theorem no_root (x : ℚ) : x ^ 2 ≠ 2 := fun h =>
  Seven.seven.2.2.1 x.num x.den (by exact_mod_cast x.den_ne_zero)
    (by rwa [Int.cast_natCast, Rat.num_div_den])

/-- If `c n ^ 2 ≡ 2` modulo `7 ^ (n + 1)`, the sequence tends to no fraction. -/
theorem no_limit {c : ℕ → ℤ} (sq : ∀ n, c n ^ 2 ≡ 2 [ZMOD 7 ^ (n + 1)]) (q : ℚ) :
    ¬ Tendsto (fun n => padicNorm 7 ((c n : ℚ) - q)) atTop (𝓝 0) := by
  intro h
  have l1 := (tendsto_padic h).pow 2
  have l2 : Tendsto (fun n => (c n : ℚ_[7]) ^ 2) atTop (𝓝 2) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      ((InverseLimit.shrink (p := 7)).comp (tendsto_add_atTop_nat 1))
    have := (Padic.norm_int_le_pow_iff_dvd (p := 7) (c n ^ 2 - 2) (n + 1)).mpr
      (by exact_mod_cast (sq n).symm.dvd)
    rw [zpow_neg, zpow_natCast, ← inv_pow] at this
    push_cast at this
    simpa [InverseLimit.radius] using this
  have e := tendsto_nhds_unique l1 l2
  exact no_root q (by exact_mod_cast e)

/-- The remainders of a sequence that fits together stay the same. -/
theorem fits {c : ℕ → ℤ} (fit : ∀ n, c (n + 1) ≡ c n [ZMOD 7 ^ (n + 1)]) {m n : ℕ} (h : m ≤ n) :
    c n ≡ c m [ZMOD 7 ^ (m + 1)] := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih => exact ((fit n).of_dvd (pow_dvd_pow 7 (by omega))).trans ih

/-- The claim `m6`. -/
theorem certificate :
    -- no fraction has the square 2
    (∀ x : ℚ, x ^ 2 ≠ 2) ∧
    -- a sequence as in the text: it tends to no fraction for the size at 7, and its terms come
    -- close to each other
    (∀ c : ℕ → ℤ, (∀ n, c (n + 1) ≡ c n [ZMOD 7 ^ (n + 1)]) → (∀ n, c n ^ 2 ≡ 2 [ZMOD 7 ^ (n + 1)]) →
      (¬ ∃ q : ℚ, Tendsto (fun n => padicNorm 7 ((c n : ℚ) - q)) atTop (𝓝 0)) ∧
      ∀ n m : ℕ, padicNorm 7 ((c n : ℚ) - c m) ≤ (7 : ℚ) ^ (-(min n m : ℤ) - 1)) ∧
    -- there is such a sequence that begins with 3, 10, 108, 2166
    (∃ c : ℕ → ℤ, (∀ n, c (n + 1) ≡ c n [ZMOD 7 ^ (n + 1)]) ∧
      (∀ n, c n ^ 2 ≡ 2 [ZMOD 7 ^ (n + 1)]) ∧ c 0 = 3 ∧ c 1 = 10 ∧ c 2 = 108 ∧ c 3 = 2166) ∧
    (∀ (p : ℕ) [Fact p.Prime],
      -- every x in ℚ_p other than 0 becomes a p-adic integer after multiplication by a power of p
      (∀ x : ℚ_[p], x ≠ 0 → ∃ (k : ℕ) (y : Adic p), (p : ℚ_[p]) ^ k * x = toPadic p y) ∧
      -- the remainders modulo p ^ n of a Cauchy sequence of integers are constant from some place on
      (∀ c : ℕ → ℤ, IsCauSeq (padicNorm p) (fun i => (c i : ℚ)) →
        ∀ n : ℕ, ∃ N, ∀ i ≥ N, c i % (p : ℤ) ^ n = c N % (p : ℤ) ^ n)) := by
  refine ⟨no_root, fun c fit sq => ⟨fun ⟨q, hq⟩ => no_limit sq q hq, fun n m => ?_⟩, ?_,
    fun p hp => ⟨fun x _ => ?_, fun c hc n => ?_⟩⟩
  · have key : ∀ n m : ℕ, m ≤ n → padicNorm 7 ((c n : ℚ) - c m) ≤ (7 : ℚ) ^ (-(m : ℤ) - 1) :=
      fun n m h => by
        have := (norm_sub_le (p := 7) (c n) (c m) (m + 1)).mpr (by exact_mod_cast fits fit h)
        rwa [show (-((m + 1 : ℕ) : ℤ)) = -(m : ℤ) - 1 by push_cast; ring] at this
    rcases le_total m n with h | h
    · rw [min_eq_right (by exact_mod_cast h)]
      exact key n m h
    · rw [min_eq_left (by exact_mod_cast h), ← padicNorm.neg, neg_sub]
      exact key m n h
  · obtain ⟨x, hx, h1⟩ := Seven.existence
    obtain ⟨h2, h3, h4, -⟩ := Seven.remainders hx h1
    exact ⟨fun n => rem x (n + 1), fun n => by exact_mod_cast rem_succ x (n + 1),
      fun n => Seven.sq_iff.mp hx (n + 1), h1, h2, h3, h4⟩
  · have one : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖x‖ one
    have le : ‖(p : ℚ_[p]) ^ k * x‖ ≤ 1 := by
      rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]
      exact hk.le
    exact ⟨k, (toPadic p).symm ⟨_, le⟩,
      (congrArg Subtype.val ((toPadic p).apply_symm_apply ⟨_, le⟩)).symm⟩
  · have pos : (0 : ℚ) < (p : ℚ) ^ (-(n : ℤ)) := zpow_pos (by exact_mod_cast hp.out.pos) _
    obtain ⟨N, hN⟩ := hc _ pos
    exact ⟨N, fun i hi => (norm_sub_le _ _ n).mp (hN i hi).le⟩

end Arche.Developments.DigitsToTheLeft.Claim6
