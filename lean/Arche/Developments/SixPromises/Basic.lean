import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.SixPromises

/-!
The six promises of `dev.ana.line.equivalent-forms.six-promises` for an ordered field `K`, with their
companion. Limits and open sets are meant with `ε` in `K`. No topology on `K` is assumed.
-/

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The sequence `x` converges to `s`: for each `ε > 0` in `K` all terms from some place on are
closer than `ε` to `s`. -/
def Lim (x : ℕ → K) (s : K) : Prop := ∀ e : K, 0 < e → ∃ N, ∀ n ≥ N, |x n - s| < e

/-- The terms of `x` settle among themselves (a Cauchy sequence): for each `ε > 0` in `K` all terms
from some place on are closer than `ε` to each other. -/
def Settles (x : ℕ → K) : Prop := ∀ e : K, 0 < e → ∃ N, ∀ m ≥ N, ∀ n ≥ N, |x m - x n| < e

/-- `U` is open: with each of its points `x` it contains all points closer to `x` than some
`ε > 0`. -/
def Opn (U : Set K) : Prop := ∀ x ∈ U, ∃ e : K, 0 < e ∧ ∀ y, |y - x| < e → y ∈ U

variable (K)

/-- *Border*: a set that is not empty and has an upper bound has a least one. -/
def Border : Prop := ∀ S : Set K, S.Nonempty → BddAbove S → ∃ s, IsLUB S s

/-- *Rise*: a rising sequence (equal neighbours allowed) with an upper bound converges. -/
def Rise : Prop := ∀ x : ℕ → K, Monotone x → BddAbove (Set.range x) → ∃ s, Lim x s

/-- *Nest*: closed intervals, each inside the one before, have a common point. -/
def Nest : Prop := ∀ a b : ℕ → K, (∀ n, a n ≤ b n) →
  (∀ n, Set.Icc (a (n + 1)) (b (n + 1)) ⊆ Set.Icc (a n) (b n)) → ∃ s, ∀ n, s ∈ Set.Icc (a n) (b n)

/-- *Settle*: a sequence whose terms settle among themselves converges. -/
def Settle : Prop := ∀ x : ℕ → K, Settles x → ∃ s, Lim x s

/-- *Select*: a sequence between two bounds has a convergent subsequence. -/
def Select : Prop := ∀ (a b : K) (x : ℕ → K), (∀ n, x n ∈ Set.Icc a b) →
  ∃ i : ℕ → ℕ, StrictMono i ∧ ∃ s, Lim (fun k => x (i k)) s

/-- *Cover*: if open sets cover a closed interval, finitely many of them cover it. -/
def Cover : Prop := ∀ a b : K, a ≤ b → ∀ C : Set (Set K), (∀ U ∈ C, Opn U) →
  Set.Icc a b ⊆ ⋃₀ C → ∃ F ⊆ C, F.Finite ∧ Set.Icc a b ⊆ ⋃₀ F

/-- The companion: nobody is infinitely large, each element is below some natural number. -/
def Companion : Prop := ∀ x : K, ∃ n : ℕ, x < n

/-- The companion is what Mathlib calls Archimedean. -/
theorem companion_iff : Companion K ↔ Archimedean K := archimedean_iff_nat_lt.symm

variable {K}

/-- A sequence converges to at most one element. -/
theorem lim_unique {x : ℕ → K} {s t : K} (a : Lim x s) (b : Lim x t) : s = t := by
  by_contra ne
  have hp := abs_pos.2 (sub_ne_zero.2 ne)
  obtain ⟨i, hi⟩ := a _ (half_pos hp)
  obtain ⟨j, hj⟩ := b _ (half_pos hp)
  have p := abs_lt.1 (hi _ (le_max_left i j))
  have q := abs_lt.1 (hj _ (le_max_right i j))
  rcases abs_cases (s - t) with r | r <;> linarith

/-- If all terms are at most `c`, so is the limit. -/
theorem lim_le {x : ℕ → K} {s c : K} (h : Lim x s) (hc : ∀ n, x n ≤ c) : s ≤ c := by
  by_contra! lt
  obtain ⟨N, hN⟩ := h _ (sub_pos.2 lt)
  linarith [(abs_lt.1 (hN N le_rfl)).1, hc N]

/-- A rising sequence stays on or below its limit. -/
theorem le_lim {x : ℕ → K} {s : K} (hx : Monotone x) (h : Lim x s) (n : ℕ) : x n ≤ s := by
  by_contra! lt
  obtain ⟨N, hN⟩ := h _ (sub_pos.2 lt)
  linarith [(abs_lt.1 (hN _ (le_max_left N n))).2, hx (le_max_right N n)]

/-- With the companion, `d / 2 ^ k` becomes smaller than every `ε > 0`. -/
theorem halves_small (h : Companion K) (d : K) {e : K} (he : 0 < e) : ∃ k : ℕ, d / 2 ^ k < e := by
  obtain ⟨k, hk⟩ := h (d / e)
  refine ⟨k, ?_⟩
  have two : (k : K) < 2 ^ k := by exact_mod_cast k.lt_two_pow_self
  rw [div_lt_iff₀ he] at hk
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

/-- *Halving.* If a property of closed intervals passes from each interval that has it to at least
one of its halves, then from an interval that has it one can go on halving for ever. -/
theorem halving (P : K → K → Prop)
    (h : ∀ a b, a ≤ b → P a b → P a ((a + b) / 2) ∨ P ((a + b) / 2) b)
    {a b : K} (hab : a ≤ b) (h0 : P a b) :
    ∃ u v : ℕ → K, u 0 = a ∧ v 0 = b ∧
      (∀ k, u k ≤ v k ∧ P (u k) (v k) ∧ v k - u k = (b - a) / 2 ^ k) ∧
      ∀ k, u k ≤ u (k + 1) ∧ v (k + 1) ≤ v k := by
  classical
  let next : K × K → K × K := fun p =>
    if P p.1 ((p.1 + p.2) / 2) then (p.1, (p.1 + p.2) / 2) else ((p.1 + p.2) / 2, p.2)
  let p : ℕ → K × K := Nat.rec (a, b) fun _ q => next q
  have step (k) (l : (p k).1 ≤ (p k).2) (q : P (p k).1 (p k).2) :
      P (p (k + 1)).1 (p (k + 1)).2 ∧
      (p (k + 1)).2 - (p (k + 1)).1 = ((p k).2 - (p k).1) / 2 ∧
      (p k).1 ≤ (p (k + 1)).1 ∧ (p (k + 1)).2 ≤ (p k).2 := by
    change P (next (p k)).1 (next (p k)).2 ∧ (next (p k)).2 - (next (p k)).1 = _ ∧
      _ ≤ (next (p k)).1 ∧ (next (p k)).2 ≤ _
    by_cases c : P (p k).1 (((p k).1 + (p k).2) / 2)
    · simp only [next, ite_eq_left c]
      exact ⟨c, by ring, le_rfl, by linarith⟩
    · simp only [next, ite_eq_right c]
      exact ⟨(h _ _ l q).resolve_left c, by ring, by linarith, le_rfl⟩
  have inv (k) : (p k).1 ≤ (p k).2 ∧ P (p k).1 (p k).2 ∧
      (p k).2 - (p k).1 = (b - a) / 2 ^ k := by
    induction k with
    | zero => exact ⟨hab, h0, by simp [p]⟩
    | succ k ih =>
      obtain ⟨q, l, -, -⟩ := step k ih.1 ih.2.1
      refine ⟨by linarith [ih.1], q, ?_⟩
      rw [l, ih.2.2, pow_succ, div_div]
  exact ⟨fun k => (p k).1, fun k => (p k).2, rfl, rfl, inv,
    fun k => (step k (inv k).1 (inv k).2.1).2.2⟩

/-- A ray to the left without its end is open. -/
theorem opn_Iio (c : K) : Opn (Set.Iio c) := fun x hx =>
  ⟨c - x, sub_pos.2 hx, fun y hy => by
    have := (abs_lt.1 hy).2
    exact Set.mem_Iio.2 (by linarith)⟩

/-- A ray to the right without its end is open. -/
theorem opn_Ioi (c : K) : Opn (Set.Ioi c) := fun x hx =>
  ⟨x - c, sub_pos.2 hx, fun y hy => by
    have := (abs_lt.1 hy).1
    exact Set.mem_Ioi.2 (by linarith)⟩

end Arche.Developments.SixPromises
