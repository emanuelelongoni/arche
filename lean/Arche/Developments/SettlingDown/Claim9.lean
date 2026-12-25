import Arche.Developments.SettlingDown.Claim6

set_option autoImplicit false

namespace Arche.Developments.SettlingDown.Claim9

/-!
Certificate for the claim `m9` of `dev.top.filters.extend.settling-down`: the problem "All remainders
at once". The completion `Claim6.K` of the integers consists of the choices of remainders that fit
together, one for each `k ≥ 1`.
-/

open Arche.Lessons.First.W4Topology
open Entourages

/-- For each `k ≥ 1` the members are `k`-close to each other from some place on. -/
def Cauchy (a : ℕ → ℤ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N, ∀ m ≥ N, ∀ n ≥ N, (k : ℤ) ∣ a m - a n

/-- `r k` is the remainder on division by `k` that the members finally have, for each `k ≥ 1`. -/
def FinalRemainders (a : ℕ → ℤ) (r : ℕ → ℤ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N, ∀ n ≥ N, a n % k = r k

theorem close_iff {k : ℕ} {x y : ℤ} : (k : ℤ) ∣ x - y ↔ x % k = y % k :=
  ⟨fun h => Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd h),
    fun h => Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 h)⟩

theorem cauchy_iff (a : ℕ → ℤ) :
    Cauchy a ↔ CauchySequence SumOfFactorials.divisibility a := by
  constructor
  · intro h E hE
    obtain ⟨k, hk, hkE⟩ := (SumOfFactorials.mem_divisibility E).1 hE
    obtain ⟨N, hN⟩ := h k.toNat (by omega)
    rw [Int.toNat_of_nonneg (by omega)] at hN
    exact ⟨N, fun m hm n hn => hkE (hN n hn m hm)⟩
  · intro h k hk
    obtain ⟨N, hN⟩ := h _ ((SumOfFactorials.mem_divisibility _).2
      ⟨k, by exact_mod_cast hk, subset_rfl⟩)
    exact ⟨N, fun m hm n hn => hN n hn m hm⟩

/-- A sequence is a Cauchy sequence if and only if it has final remainders. -/
theorem cauchy_iff_final (a : ℕ → ℤ) : Cauchy a ↔ ∃ r, FinalRemainders a r := by
  constructor
  · intro h
    have h1 : ∀ k : ℕ, ∃ r : ℤ, 1 ≤ k → ∃ N, ∀ n ≥ N, a n % k = r := by
      intro k
      by_cases hk : 1 ≤ k
      · obtain ⟨N, hN⟩ := h k hk
        exact ⟨a N % k, fun _ => ⟨N, fun n hn => close_iff.1 (hN n hn N le_rfl)⟩⟩
      · exact ⟨0, fun h => absurd h hk⟩
    choose r hr using h1
    exact ⟨r, hr⟩
  · rintro ⟨r, hr⟩ k hk
    obtain ⟨N, hN⟩ := hr k hk
    exact ⟨N, fun m hm n hn => close_iff.2 ((hN m hm).trans (hN n hn).symm)⟩

/-- The first part. -/
theorem fit {a : ℕ → ℤ} {r : ℕ → ℤ} (h : FinalRemainders a r) {k l : ℕ} (hk : 1 ≤ k)
    (hl : 1 ≤ l) : (k : ℤ) ∣ r (k * l) - r k := by
  obtain ⟨N, hN⟩ := h k hk
  obtain ⟨M, hM⟩ := h (k * l) (Nat.mul_pos hk hl)
  rw [← hN _ (le_max_left N M), ← hM _ (le_max_right N M), close_iff,
    Int.emod_emod_of_dvd _ (by simp), Int.emod_emod_of_dvd _ (dvd_refl _)]

/-- The second part: `a n = r (n!)`. -/
theorem from_remainders {r : ℕ → ℤ} (h0 : ∀ k, 1 ≤ k → 0 ≤ r k ∧ r k < k)
    (h : ∀ k l : ℕ, 1 ≤ k → 1 ≤ l → (k : ℤ) ∣ r (k * l) - r k) {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    r n.factorial % k = r k := by
  obtain ⟨l, hl⟩ := Nat.dvd_factorial hk hn
  have hl0 : 1 ≤ l := Nat.pos_of_ne_zero fun e => n.factorial_ne_zero (by rw [hl, e, mul_zero])
  rw [hl]
  exact (close_iff.1 (h k l hk hl0)).trans (Int.emod_eq_of_lt (h0 k hk).1 (h0 k hk).2)

/-- The claim `m9`. -/
theorem certificate :
    -- Cauchy sequences for `k`-closeness; they are those that have final remainders
    (∀ a, Cauchy a ↔ CauchySequence SumOfFactorials.divisibility a) ∧
    (∀ a, Cauchy a ↔ ∃ r, FinalRemainders a r) ∧
    -- the first part
    (∀ a r, Cauchy a → FinalRemainders a r →
      ∀ k l : ℕ, 1 ≤ k → 1 ≤ l → (k : ℤ) ∣ r (k * l) - r k) ∧
    -- the second part
    (∀ r : ℕ → ℤ, (∀ k : ℕ, 1 ≤ k → 0 ≤ r k ∧ r k < k) →
      (∀ k l : ℕ, 1 ≤ k → 1 ≤ l → (k : ℤ) ∣ r (k * l) - r k) →
      Cauchy (fun n => r n.factorial) ∧
      ∀ k n : ℕ, 1 ≤ k → k ≤ n → r n.factorial % k = r k) ∧
    -- the third part: the same final remainders, if and only if the two settle down together
    (∀ a b, Cauchy a → Cauchy b →
      ((∃ r, FinalRemainders a r ∧ FinalRemainders b r) ↔
        ∀ k : ℕ, 1 ≤ k → ∃ N, ∀ m ≥ N, ∀ n ≥ N, (k : ℤ) ∣ a m - b n)) ∧
    -- the sum of all factorials is a choice of remainders that fit together
    ((∃ N, ∀ n ≥ N, SumOfFactorials.s n % 10 = 3) ∧
      (∃ N, ∀ n ≥ N, SumOfFactorials.s n % 100 = 13) ∧
      Claim6.sumOfAll.1 10 = 3 ∧ Claim6.sumOfAll.1 100 = 13) ∧
    -- such choices can be added and multiplied remainder by remainder
    (∀ r r' : ℕ+ → ℤ, Claim6.Fit r → Claim6.Fit r' →
      Claim6.Fit (fun k => (r k + r' k) % k) ∧ Claim6.Fit fun k => (r k * r' k) % k) := by
  have e4 := Claim1.certificate.2.1
  have e9 := Claim1.certificate.2.2.1
  have mk : ∀ f : ℕ+ → ℤ, (∀ k l : ℕ+, (k : ℤ) ∣ f (k * l) - f k) → Claim6.Fit fun k => f k % k := by
    refine fun f hf => ⟨fun k => ⟨Int.emod_nonneg _ (by simp), Int.emod_lt_of_pos _ (by simp)⟩,
      fun k l => close_iff.2 ?_⟩
    rw [Int.emod_emod_of_dvd _ (by simp), Int.emod_emod_of_dvd _ (dvd_refl _)]
    exact close_iff.1 (hf k l)
  refine ⟨cauchy_iff, cauchy_iff_final, fun a r _ h k l => fit h, fun r h0 h => ⟨?_, fun k n =>
    from_remainders h0 h⟩, fun a b ha hb => ⟨fun ⟨r, h1, h2⟩ k hk => ?_, fun h => ?_⟩,
    ⟨⟨4, e4⟩, ⟨9, e9⟩, e4 10 (by norm_num), e9 100 (by norm_num)⟩,
    fun r r' h h' => ⟨mk _ fun k l => ?_, mk _ fun k l => ?_⟩⟩
  · exact (cauchy_iff_final _).2 ⟨r, fun k hk => ⟨k, fun n hn => from_remainders h0 h hk hn⟩⟩
  · obtain ⟨N, hN⟩ := h1 k hk
    obtain ⟨M, hM⟩ := h2 k hk
    exact ⟨max N M, fun m hm n hn => close_iff.2 ((hN m ((le_max_left _ _).trans hm)).trans
      (hM n ((le_max_right _ _).trans hn)).symm)⟩
  · obtain ⟨r, hr⟩ := (cauchy_iff_final a).1 ha
    refine ⟨r, hr, fun k hk => ?_⟩
    obtain ⟨N, hN⟩ := h k hk
    obtain ⟨M, hM⟩ := hr k hk
    exact ⟨N, fun n hn => (close_iff.1 (hN (max N M) (le_max_left _ _) n hn)).symm.trans
      (hM _ (le_max_right _ _))⟩
  · have := dvd_add (h.2 k l) (h'.2 k l)
    rwa [show r (k * l) - r k + (r' (k * l) - r' k) = r (k * l) + r' (k * l) - (r k + r' k) by
      ring] at this
  · have := dvd_add ((h.2 k l).mul_right (r' (k * l))) ((h'.2 k l).mul_left (r k))
    rwa [show (r (k * l) - r k) * r' (k * l) + r k * (r' (k * l) - r' k) =
      r (k * l) * r' (k * l) - r k * r' k by ring] at this

end Arche.Developments.SettlingDown.Claim9
