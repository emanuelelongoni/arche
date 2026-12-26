import Mathlib
import Arche.Lessons.Next.N5Mutual.ByDifference
import Arche.Lessons.Reciprocity.GaussLemma
import Arche.Lessons.Primes.Cyclotomic

/-!
# Squares in a row

A prime that leaves the remainder `1` on division by `8` and by every odd prime up to `N` has all
of `1, …, N` among its squares, by reciprocity. This is `nt.mutual.long-runs`.
-/

namespace Arche.Lessons.Next.N5Mutual.LongRuns
open Finset

/-- `8` times the product of all odd primes up to `N`. -/
def M (N : ℕ) : ℕ := 8 * ∏ r ∈ Icc 1 N with r.Prime ∧ Odd r, r

lemma M_pos (N : ℕ) : 1 ≤ M N := by
  have : 0 < ∏ r ∈ Icc 1 N with r.Prime ∧ Odd r, r :=
    prod_pos fun r hr => (mem_filter.mp hr).2.1.pos
  unfold M
  omega

/-- Step 1. Infinitely many primes are `1` modulo `M`. -/
theorem step1 (N : ℕ) : {p : ℕ | p.Prime ∧ p ≡ 1 [MOD M N]}.Infinite :=
  Primes.Cyclotomic.infinitelyMany (M N) (M_pos N)

/-- Step 2. For such a prime `p` the symbol of every prime `r ≤ N` is `1`. -/
theorem step2 {N p r : ℕ} [hp : Fact p.Prime] [hr : Fact r.Prime] (h : p ≡ 1 [MOD M N])
    (hrN : r ≤ N) : ¬p ∣ r ∧ legendreSym p r = 1 := by
  have p8 : p % 8 = 1 := h.of_dvd (Dvd.intro _ rfl)
  have ho : Odd p := Nat.odd_iff.mpr (by omega)
  by_cases r2 : r = 2
  · subst r2
    have np : ¬p ∣ 2 := fun d => by
      have := (Nat.prime_dvd_prime_iff_eq hp.out hr.out).mp d
      omega
    refine ⟨np, ?_⟩
    exact (legendreSym.eq_one_iff p (a := ((2 : ℕ) : ℤ))
      (by rwa [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff])).mpr
      (by simpa using (Reciprocity.GaussLemma.two ho).1.mpr (Or.inl p8))
  · have hor : Odd r := hr.out.odd_of_ne_two r2
    have rM : r ∣ M N := Dvd.dvd.mul_left (dvd_prod_of_mem (fun r => r)
      (mem_filter.mpr ⟨mem_Icc.mpr ⟨hr.out.one_le, hrN⟩, hr.out, hor⟩)) 8
    have pr : p ≡ 1 [MOD r] := h.of_dvd rM
    have ne : p ≠ r := by
      rintro rfl
      have : p ∣ 1 := (Nat.modEq_iff_dvd' hp.out.one_le).mp pr.symm |> fun d =>
        (Nat.dvd_sub_iff_right hp.out.one_le dvd_rfl).mp d
      exact hp.out.one_lt.ne' (Nat.dvd_one.mp this)
    refine ⟨fun d => ne ((Nat.prime_dvd_prime_iff_eq hp.out hr.out).mp d), ?_⟩
    -- the law, with the even exponent `(p - 1) / 2 * ((r - 1) / 2)`
    have l := ByDifference.law ho hor ne
    have ev : Even ((p - 1) / 2 * ((r - 1) / 2)) :=
      (Nat.even_iff.mpr (by omega) : Even ((p - 1) / 2)).mul_right _
    have one : legendreSym r p = 1 := by
      have e : ((p : ℤ) : ZMod r) = ((1 : ℤ) : ZMod r) := by
        have := (ZMod.natCast_eq_natCast_iff p 1 r).mpr pr
        simpa using this
      rw [legendreSym, e]
      exact legendreSym.at_one r
    rwa [ev.neg_one_pow, one, one_mul] at l

/-- Step 3. Every number from `1` to `N` is a square modulo `p` and not divisible by `p`, because
it is `1` or a product of primes `r ≤ N`. -/
theorem step3 {N p : ℕ} [hp : Fact p.Prime] (h : p ≡ 1 [MOD M N]) (n : ℕ) :
    1 ≤ n → n ≤ N → IsSquare (n : ZMod p) ∧ ¬p ∣ n := by
  induction n using Nat.recOnMul with
  | zero => intro h; omega
  | one => exact fun _ _ => ⟨⟨1, by simp⟩, fun d => hp.out.one_lt.ne' (Nat.dvd_one.mp d)⟩
  | prime r hr =>
    intro _ hN
    have : Fact r.Prime := ⟨hr⟩
    obtain ⟨np, s⟩ := step2 h hN
    refine ⟨?_, np⟩
    simpa using (legendreSym.eq_one_iff p (a := (r : ℤ))
      (by rwa [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff])).mp s
  | mul a b ha hb =>
    intro h1 hN
    have a1 : 1 ≤ a := Nat.pos_of_ne_zero (by rintro rfl; simp at h1)
    have b1 : 1 ≤ b := Nat.pos_of_ne_zero (by rintro rfl; simp at h1)
    obtain ⟨sa, na⟩ := ha a1 ((Nat.le_mul_of_pos_right a b1).trans hN)
    obtain ⟨sb, nb⟩ := hb b1 ((Nat.le_mul_of_pos_left b a1).trans hN)
    exact ⟨by rw [Nat.cast_mul]; exact sa.mul sb, hp.out.not_dvd_mul na nb⟩

/-- `nt.mutual.long-runs.proof`, with the examples `71` and `311` of the statement. -/
theorem longRuns :
    (∀ N : ℕ, 1 ≤ N →
      {p : ℕ | p.Prime ∧ ∀ n, 1 ≤ n → n ≤ N → IsSquare (n : ZMod p) ∧ ¬p ∣ n}.Infinite) ∧
    (Nat.Prime 71 ∧ (∀ n : ℕ, 1 ≤ n → n ≤ 6 → IsSquare (n : ZMod 71)) ∧
      12 ^ 2 = 2 * 71 + 2 ∧ 28 ^ 2 = 11 * 71 + 3 ∧ 17 ^ 2 = 4 * 71 + 5) ∧
    (Nat.Prime 311 ∧ ∀ n : ℕ, 1 ≤ n → n ≤ 10 → IsSquare (n : ZMod 311)) := by
  refine ⟨fun N _ => (step1 N).mono ?_, ⟨by norm_num, ?_, by norm_num⟩, by norm_num, ?_⟩
  · rintro p ⟨hp, h⟩
    have : Fact p.Prime := ⟨hp⟩
    exact ⟨hp, step3 h⟩
  · intro n h h'
    interval_cases n
    exacts [⟨1, by decide⟩, ⟨12, by decide⟩, ⟨28, by decide⟩, ⟨2, by decide⟩, ⟨17, by decide⟩,
      ⟨19, by decide⟩]
  · intro n h h'
    interval_cases n
    exacts [⟨1, by decide⟩, ⟨66, by decide⟩, ⟨25, by decide⟩, ⟨2, by decide⟩, ⟨117, by decide⟩,
      ⟨95, by decide⟩, ⟨140, by decide⟩, ⟨132, by decide⟩, ⟨3, by decide⟩, ⟨53, by decide⟩]

end Arche.Lessons.Next.N5Mutual.LongRuns
