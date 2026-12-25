import Arche.Lessons.First.W8Digits.Units

/-!
Certificate for the claim `m2` of `dev.nt.digits.expansion.digits-to-the-left`, stated after the box
on units and in the margin note on `1/3`.
-/

set_option autoImplicit false

namespace Arche.Developments.DigitsToTheLeft.Claim2

open Arche.Lessons.First.W8Digits Arche.Lessons.First.W8Digits.System
open Arche.Lessons.First.W8Digits.Expansion

/-- Division digit by digit. If `b x = a`, there are integers `c 0 = a, c 1, c 2, …`, all of size at
most `|a| + |b|`, with `c n - b * d n = g * c (n + 1)` for the digits `d n` of `x`. -/
theorem division {g : ℕ} [g.AtLeastTwo] {x : Adic g} {a b : ℤ} (hx : (b : Adic g) * x = a)
    {d : ℕ → ℤ} (h : IsExpansion x d) :
    ∃ c : ℕ → ℤ, c 0 = a ∧ (∀ n, c n - b * d n = g * c (n + 1)) ∧ ∀ n, |c n| ≤ |a| + |b| := by
  have ex : ∀ n, ∃ c : ℤ, a - b * rem x n = (g : ℤ) ^ n * c := fun n => by
    refine (cast_eq_iff (g := g).mp ?_).dvd
    push_cast
    rw [cast_rem]
    simpa using congrArg (cls n) hx
  choose c hc using ex
  refine ⟨c, ?_, fun n => ?_, fun n => ?_⟩
  · simpa using (hc 0).symm
  · refine mul_left_cancel₀ (pos_pow (g := g) n).ne' ?_
    have h1 := hc n
    have h2 := hc (n + 1)
    have h3 := h.succ n
    rw [pow_succ] at h2
    linear_combination h2 - h1 + b * h3
  · have pos := pos_pow (g := g) n
    refine le_of_mul_le_mul_left ?_ pos
    calc (g : ℤ) ^ n * |c n| = |a - b * rem x n| := by rw [hc, abs_mul, abs_of_pos pos]
      _ ≤ |a| + |b * rem x n| := abs_sub _ _
      _ = |a| + |b| * rem x n := by rw [abs_mul, abs_of_nonneg (rem_nonneg x n)]
      _ ≤ (g : ℤ) ^ n * |a| + |b| * (g : ℤ) ^ n :=
          add_le_add (le_mul_of_one_le_left (abs_nonneg a) (by omega))
            (mul_le_mul_of_nonneg_left (rem_lt x n).le (abs_nonneg b))
      _ = (g : ℤ) ^ n * (|a| + |b|) := by ring

/-- The number `c n` determines the digit `d n` and the number `c (n + 1)`. -/
theorem next {p : ℕ} [hp : Fact p.Prime] {b : ℤ} (hb : ¬ (p : ℤ) ∣ b) {c d : ℕ → ℤ}
    (hd : Digits p d) (h : ∀ n, c n - b * d n = p * c (n + 1)) {m n : ℕ} (e : c m = c n) :
    d m = d n ∧ c (m + 1) = c (n + 1) := by
  have h1 := h m
  have h2 := h n
  have dvd : (p : ℤ) ∣ b * (d m - d n) := ⟨c (n + 1) - c (m + 1), by linear_combination h2 - h1 + e⟩
  have dvd' := ((Nat.prime_iff_prime_int.mp hp.out).dvd_or_dvd dvd).resolve_left hb
  have lt : |d m - d n| < p := by
    have := hd m
    have := hd n
    rw [abs_lt]
    constructor <;> omega
  have e' : d m = d n := by
    have := Int.eq_zero_of_abs_lt_dvd dvd' lt
    omega
  refine ⟨e', mul_left_cancel₀ (by exact_mod_cast hp.out.ne_zero : (p : ℤ) ≠ 0) ?_⟩
  rw [← h1, ← h2, e, e']

/-- The digits of a fraction repeat from some place on, because the bounded integers `c n` take
some value twice. -/
theorem periodic {p : ℕ} [Fact p.Prime] {a b : ℤ} (hb : ¬ (p : ℤ) ∣ b) {x : Adic p}
    (hx : (b : Adic p) * x = a) {d : ℕ → ℤ} (h : IsExpansion x d) :
    ∃ N, ∃ k ≥ 1, ∀ i ≥ N, d (i + k) = d i := by
  obtain ⟨c, -, hc, bound⟩ := division hx h
  let f : ℕ → Set.Icc (-(|a| + |b|)) (|a| + |b|) := fun n => ⟨c n, abs_le.mp (bound n)⟩
  obtain ⟨m, n, hne, e⟩ := Finite.exists_ne_map_eq_of_infinite f
  replace e : c m = c n := congrArg Subtype.val e
  wlog lt : m < n generalizing m n
  · exact this n m hne.symm e.symm (by omega)
  have all : ∀ j, c (m + j) = c (n + j) := fun j => by
    induction j with
    | zero => exact e
    | succ j ih => exact (next hb h.1 hc ih).2
  refine ⟨m, n - m, by omega, fun i hi => ?_⟩
  have := (next hb h.1 hc (all (i - m))).1
  rw [show m + (i - m) = i by omega, show n + (i - m) = i + (n - m) by omega] at this
  exact this.symm

/-- The claim `m2`. -/
theorem certificate :
    -- for p prime and b not divisible by p there is exactly one x with b x = a
    (∀ (p : ℕ) [Fact p.Prime] (a b : ℤ), ¬ (p : ℤ) ∣ b → ∃! x : Adic p, (b : Adic p) * x = a) ∧
    -- p = 5, b = 3, a = 1: the digits from the right are 2, then 3, 1, 3, 1, …
    (∀ (x : Adic 5) (d : ℕ → ℤ), 3 * x = 1 → IsExpansion x d →
      d 0 = 2 ∧ ∀ k, d (2 * k + 1) = 3 ∧ d (2 * k + 2) = 1) ∧
    -- the digits of every such x repeat from some place on
    (∀ (p : ℕ) [Fact p.Prime] (a b : ℤ), ¬ (p : ℤ) ∣ b → ∀ (x : Adic p) (d : ℕ → ℤ),
      (b : Adic p) * x = a → IsExpansion x d → ∃ N, ∃ k ≥ 1, ∀ i ≥ N, d (i + k) = d i) := by
  refine ⟨fun p _ a b hb => Units.fractions a b hb, fun x d hx h => ?_,
    fun p _ a b hb x d hx h => periodic hb hx h⟩
  obtain ⟨c, c0, hc, -⟩ := division (g := 5) (a := 1) (b := 3) (by push_cast; exact hx) h
  have dig : ∀ n, 0 ≤ d n ∧ d n < 5 := fun n => by exact_mod_cast h.1 n
  push_cast at hc
  have first : d 0 = 2 ∧ c 1 = -1 := by
    have h1 := hc 0
    have h2 := dig 0
    rw [zero_add] at h1
    omega
  have step : ∀ k, c (2 * k + 1) = -1 → (d (2 * k + 1) = 3 ∧ d (2 * k + 2) = 1) ∧
      c (2 * (k + 1) + 1) = -1 := fun k hk => by
    have h1 := hc (2 * k + 1)
    have h2 := hc (2 * k + 2)
    have h3 := dig (2 * k + 1)
    have h4 := dig (2 * k + 2)
    rw [show 2 * k + 1 + 1 = 2 * k + 2 by ring] at h1
    rw [show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by ring] at h2
    omega
  have all : ∀ k, c (2 * k + 1) = -1 := fun k => by
    induction k with
    | zero => exact first.2
    | succ k ih => exact (step k ih).2
  exact ⟨first.1, fun k => (step k (all k)).1⟩

end Arche.Developments.DigitsToTheLeft.Claim2
