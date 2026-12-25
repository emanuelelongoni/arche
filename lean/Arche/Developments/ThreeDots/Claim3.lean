import Arche.Lessons.First.W1Numbers.Reals

set_option autoImplicit false

namespace Arche.Developments.ThreeDots.Claim3

open Arche.Lessons.First.W1Numbers.Reals
open Arche.Lessons.RealLine.Forms

/-!
Certificate for the claim `m3` of `dev.set.numbers.reals.three-dots`, stated in the section
"Are there new gaps?".

`R` is the set of classes of Cauchy sequences of fractions, `cls x _` the class of `x` and `ι r` the
class of `r, r, r, ...`, from the certificate of `set.numbers.reals-work`. For an ordered field `K`
the four sentences of `ana.line.equivalent-forms` are `A K`, `B K`, `C K`, `D K`, from its
certificate; `Lim x s` says that `x` converges to `s`, and `CauchySeqK x` that `x` settles, both with
every positive `ε` in `K`.
-/

universe u

/-- A list approaches the number that it is. The proof is that of the margin note. -/
theorem approach {x : ℕ → ℚ} (hx : IsCauchy x) {ε : ℚ} {N : ℕ}
    (h : ∀ m ≥ N, ∀ n ≥ N, |x m - x n| < ε) {k : ℕ} (hk : k ≥ N) :
    |cls x hx - ι (x k)| ≤ ι ε := by
  have up : cls x hx ≤ ι (x k + ε) := by
    refine not_lt.1 fun l => ?_
    obtain ⟨δ, hδ, L, hL⟩ := l
    have h1 := hL (max N L) (le_max_right _ _)
    have h2 := abs_lt.1 (h (max N L) (le_max_left _ _) k hk)
    simp only at h1
    linarith
  have down : ι (x k - ε) ≤ cls x hx := by
    refine not_lt.1 fun l => ?_
    obtain ⟨δ, hδ, L, hL⟩ := l
    have h1 := hL (max N L) (le_max_right _ _)
    have h2 := abs_lt.1 (h (max N L) (le_max_left _ _) k hk)
    simp only at h1
    linarith
  rw [map_add] at up
  rw [map_sub] at down
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The last multiple of `1/k` that is not above `ξ`. -/
theorem last_multiple (ξ : R) (k : ℕ) (hk : 1 ≤ k) :
    ∃ m : ℤ, ι ((m : ℚ) / k) ≤ ξ ∧ ξ < ι (((m : ℚ) + 1) / k) := by
  have p : (0 : R) < k := by exact_mod_cast hk
  obtain ⟨m, hm⟩ := exists_floor ((k : R) * ξ)
  have h1 : (m : R) ≤ (k : R) * ξ := (hm m).1 le_rfl
  have h2 : (k : R) * ξ < (m : R) + 1 := by
    by_contra h
    have h3 : m + 1 ≤ m := (hm (m + 1)).2 (by push_cast; exact not_lt.1 h)
    omega
  refine ⟨m, ?_, ?_⟩
  · simp only [map_div₀, map_natCast, map_intCast]
    rw [div_le_iff₀ p]; linarith
  · simp only [map_div₀, map_add, map_one, map_natCast, map_intCast]
    rw [lt_div_iff₀ p]; linarith

theorem small_inverse {ε : ℚ} (hε : 0 < ε) : ∃ N : ℕ, 1 ≤ N ∧ ∀ k ≥ N, 1 / (k : ℚ) < ε := by
  obtain ⟨N, hN⟩ := small_fraction hε
  refine ⟨N + 1, by omega, fun k hk => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  push_cast
  exact hN j (by omega)

theorem ι_pos {r : ℚ} (h : 0 < r) : (0 : R) < ι r := by simpa using ι_lt.2 h

/-- The way from `q k` to `q l` over `ξ k` and `ξ l`. -/
theorem fractions_estimate {ξ : ℕ → R} {q : ℕ → ℚ}
    (h : ∀ k ≥ 1, ι (q k) ≤ ξ k ∧ ξ k < ι (q k + 1 / k)) (k l : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    |ι (q k) - ι (q l)| ≤ ι (1 / k) + |ξ k - ξ l| + ι (1 / l) := by
  have a := h k hk
  have b := h l hl
  rw [map_add] at a b
  have c := neg_abs_le (ξ k - ξ l)
  have d := le_abs_self (ξ k - ξ l)
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem fractions_settle {ξ : ℕ → R} (hξ : CauchySeqK ξ) {q : ℕ → ℚ}
    (h : ∀ k ≥ 1, ι (q k) ≤ ξ k ∧ ξ k < ι (q k + 1 / k)) : IsCauchy q := by
  intro ε hε
  have t : (0 : ℚ) < ε / 3 := by positivity
  obtain ⟨N, hN⟩ := hξ (ι (ε / 3)) (ι_pos t)
  obtain ⟨M, hM1, hM⟩ := small_inverse t
  refine ⟨max N M, fun k hk l hl => ?_⟩
  have hk2 := le_of_max_le_right hk
  have hl2 := le_of_max_le_right hl
  have h0 := hN k (le_of_max_le_left hk) l (le_of_max_le_left hl)
  have hk1 := ι_lt.2 (hM k hk2)
  have hl1 := ι_lt.2 (hM l hl2)
  have e : ι ε = ι (ε / 3) + ι (ε / 3) + ι (ε / 3) := by
    rw [← map_add, ← map_add]; congr 1; ring
  rw [← ι_lt, ι_abs, map_sub, e]
  linarith [fractions_estimate h k l (hM1.trans hk2) (hM1.trans hl2)]

/-- Once is enough: the class of the fractions is the limit. -/
theorem fractions_limit {ξ : ℕ → R} {q : ℕ → ℚ}
    (h : ∀ k ≥ 1, ι (q k) ≤ ξ k ∧ ξ k < ι (q k + 1 / k)) (hq : IsCauchy q) :
    Lim ξ (cls q hq) := by
  intro ε hε
  obtain ⟨r, hr, hrε⟩ := rational_below hε
  obtain ⟨N, hN⟩ := hq (r / 2) (half_pos hr)
  obtain ⟨M, hM1, hM⟩ := small_inverse (half_pos hr)
  refine ⟨max N M, fun k hk => ?_⟩
  have hk2 := le_of_max_le_right hk
  have a := h k (hM1.trans hk2)
  have b := abs_le.1 (approach hq hN (le_of_max_le_left hk))
  have c := ι_lt.2 (hM k hk2)
  have e : ι r = ι (r / 2) + ι (r / 2) := by rw [← map_add, add_halves]
  rw [map_add] at a
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- The proof of the page: `s - ε` is no upper bound, so some member is above it. -/
theorem rising {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {x : ℕ → K}
    (hx : Monotone x) {s : K} (hs : IsLUB (Set.range x) s) : Lim x s := by
  intro ε hε
  obtain ⟨_, ⟨N, rfl⟩, h, -⟩ := hs.exists_between (sub_lt_self s hε)
  refine ⟨N, fun n hn => abs_lt.2 ⟨?_, ?_⟩⟩
  · linarith [hx hn]
  · linarith [hs.1 ⟨n, rfl⟩]

/-- The claim `m3`. -/
theorem certificate :
    -- a list approaches the number that it is
    (∀ x (hx : IsCauchy x) (ε : ℚ) (N : ℕ), (∀ m ≥ N, ∀ n ≥ N, |x m - x n| < ε) →
      ∀ k ≥ N, |cls x hx - ι (x k)| ≤ ι ε) ∧
    (∀ x (hx : IsCauchy x), Lim (fun n => ι (x n)) (cls x hx)) ∧
    -- the fraction with denominator `k` below a real number
    (∀ (ξ : R) (k : ℕ), 1 ≤ k → ∃ m : ℤ, ι ((m : ℚ) / k) ≤ ξ ∧ ξ < ι (((m : ℚ) + 1) / k)) ∧
    -- such fractions for real numbers that settle: they settle, and their class is the limit
    (∀ (ξ : ℕ → R) (q : ℕ → ℚ), CauchySeqK ξ →
      (∀ k ≥ 1, ι (q k) ≤ ξ k ∧ ξ k < ι (q k + 1 / k)) →
      (∀ k ≥ 1, ∀ l ≥ 1, |ι (q k) - ι (q l)| ≤ ι (1 / k) + |ξ k - ξ l| + ι (1 / l)) ∧
      ∃ hq : IsCauchy q, Lim ξ (cls q hq)) ∧
    -- so the fourth sentence holds for the real numbers, and the other three
    (D R ∧ A R ∧ B R ∧ C R) ∧
    -- in every ordered field the four are equivalent; from the fourth to the first by bisection
    (∀ (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      (D K → A K) ∧ (A K ↔ B K) ∧ (B K ↔ C K) ∧ (C K ↔ D K)) ∧
    -- a rising sequence with an upper bound converges to its least upper bound
    (∀ x : ℕ → R, Monotone x → BddAbove (Set.range x) → ∃ s, IsLUB (Set.range x) s ∧ Lim x s) ∧
    ∀ (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (x : ℕ → K) (s : K),
      Monotone x → IsLUB (Set.range x) s → Lim x s := by
  have hD : D R := ⟨archimedean, cauchy_converges⟩
  have f := forms R
  refine ⟨fun x hx ε N h k hk => approach hx h hk, ?_, last_multiple, fun ξ q hξ h =>
    ⟨fun k hk l hl => fractions_estimate h k l hk hl, fractions_settle hξ h, fractions_limit h _⟩,
    ⟨hD, complete, f.1 complete, f.2.1 (f.1 complete)⟩, ?_, ?_, fun K _ _ _ x s h hs => rising h hs⟩
  · intro x hx ε hε
    obtain ⟨r, hr, hrε⟩ := rational_below hε
    obtain ⟨N, hN⟩ := hx r hr
    refine ⟨N, fun n hn => ?_⟩
    rw [abs_sub_comm]
    exact (approach hx hN hn).trans_lt hrε
  · intro K _ _ _
    obtain ⟨ab, bc, cd, da⟩ := forms K
    exact ⟨da, ⟨ab, fun h => da (cd (bc h))⟩, ⟨bc, fun h => ab (da (cd h))⟩,
      ⟨cd, fun h => bc (ab (da h))⟩⟩
  · intro x hx hb
    obtain ⟨s, hs⟩ := complete _ (Set.range_nonempty x) hb
    exact ⟨s, hs, rising hx hs⟩

end Arche.Developments.ThreeDots.Claim3
