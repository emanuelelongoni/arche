import Mathlib.Order.Filter.Germ.Basic
import Arche.Lessons.First.W1Numbers.Reals

set_option autoImplicit false

namespace Arche.Developments.ThreeDots.Claim6

open Filter
open Arche.Lessons.First.W1Numbers.Reals (IsCauchy IsNull cauchy_const cauchy_add cauchy_mul
  cauchy_neg small_fraction)

/-!
Certificate for the claim `m6` of `dev.set.numbers.reals.three-dots`: the problem
"Whoever does not want to forget".

`W` is the set of the sequences of fractions that settle, where two count as equal if they agree from
some place on (Mathlib's germs at infinity). It is a commutative ring with the sum and the product
member by member. Sequences are indexed from `0`, so the place `k` of the text is the index `k - 1`,
and the odd places have the even indices.
-/

/-- The ring of the problem. -/
def W : Subring (Germ (atTop : Filter ℕ) ℚ) where
  carrier := {g | ∃ x : ℕ → ℚ, IsCauchy x ∧ g = (x : Germ atTop ℚ)}
  zero_mem' := ⟨_, cauchy_const 0, rfl⟩
  one_mem' := ⟨_, cauchy_const 1, rfl⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨_, cauchy_add hx hy, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨_, cauchy_mul hx hy, rfl⟩
  neg_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, cauchy_neg hx, rfl⟩

/-- The element of `W` that is given by a sequence. -/
def el (x : ℕ → ℚ) (hx : IsCauchy x) : W := ⟨(x : Germ atTop ℚ), x, hx, rfl⟩

/-- `a < b`: from some place on the members of `a` are less than those of `b`. -/
def Lt (a b : W) : Prop := Germ.LiftRel (· < ·) a.1 b.1

theorem el_eq_iff {x y : ℕ → ℚ} (hx : IsCauchy x) (hy : IsCauchy y) :
    el x hx = el y hy ↔ ∃ N, ∀ n ≥ N, x n = y n :=
  Subtype.ext_iff.trans (Germ.coe_eq.trans eventually_atTop)

theorem lt_iff {x y : ℕ → ℚ} (hx : IsCauchy x) (hy : IsCauchy y) :
    Lt (el x hx) (el y hy) ↔ ∃ N, ∀ n ≥ N, x n < y n := by
  rw [Lt, el, el, Germ.liftRel_coe]
  exact eventually_atTop

theorem el_surj (a : W) : ∃ x hx, a = el x hx := by
  obtain ⟨_, x, hx, rfl⟩ := a
  exact ⟨x, hx, rfl⟩

theorem null_cauchy {x : ℕ → ℚ} (h : IsNull x) : IsCauchy x := by
  intro ε hε
  obtain ⟨N, hN⟩ := h _ (half_pos hε)
  refine ⟨N, fun m hm n hn => ?_⟩
  have h1 := abs_lt.1 (hN m hm)
  have h2 := abs_lt.1 (hN n hn)
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- The differences `1/10, 1/100, ...`. -/
def rest (n : ℕ) : ℚ := 1 / 10 ^ (n + 1)

/-- `1, 0, 1/3, 0, 1/5, ...`. -/
def odds (n : ℕ) : ℚ := if Even n then 1 / ((n : ℚ) + 1) else 0

/-- `0, 1/2, 0, 1/4, 0, ...`. -/
def evens (n : ℕ) : ℚ := if Even n then 0 else 1 / ((n : ℚ) + 1)

theorem rest_pos (n : ℕ) : 0 < rest n := by unfold rest; positivity

theorem rest_lt (n : ℕ) : rest n < 1 / ((n : ℚ) + 1) := by
  have h : n + 1 < 10 ^ (n + 1) := Nat.lt_pow_self (by norm_num)
  exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast h)

theorem null_of_le {x : ℕ → ℚ} (h : ∀ n, 0 ≤ x n ∧ x n ≤ 1 / ((n : ℚ) + 1)) : IsNull x := by
  intro ε hε
  obtain ⟨N, hN⟩ := small_fraction hε
  refine ⟨N, fun n hn => ?_⟩
  rw [abs_of_nonneg (h n).1]
  exact (h n).2.trans_lt (hN n hn)

theorem rest_null : IsNull rest := null_of_le fun n => ⟨(rest_pos n).le, (rest_lt n).le⟩

theorem odds_null : IsNull odds := null_of_le fun n => by
  have : (0 : ℚ) ≤ (n : ℚ) + 1 := by positivity
  unfold odds; split_ifs <;> simpa using this

theorem evens_null : IsNull evens := null_of_le fun n => by
  have : (0 : ℚ) ≤ (n : ℚ) + 1 := by positivity
  unfold evens; split_ifs <;> simpa using this

theorem at_even (N : ℕ) : 0 < odds (2 * N) ∧ evens (2 * N) = 0 := by
  have h : Even (2 * N) := even_two_mul N
  rw [odds, evens, ite_eq_left h, ite_eq_left h]
  exact ⟨by positivity, rfl⟩

theorem at_odd (N : ℕ) : odds (2 * N + 1) = 0 ∧ 0 < evens (2 * N + 1) := by
  have h : ¬ Even (2 * N + 1) := by simp
  rw [odds, evens, ite_eq_right h, ite_eq_right h]
  exact ⟨rfl, by positivity⟩

theorem odds_mul_evens (n : ℕ) : odds n * evens n = 0 := by
  unfold odds evens; split_ifs <;> simp

theorem nines : IsCauchy fun n => 1 - rest n := by
  simpa only [sub_eq_add_neg] using cauchy_add (cauchy_const 1) (cauchy_neg (null_cauchy rest_null))

/-- The claim `m6`. -/
theorem certificate :
    -- the ring of the problem: classes of sequences that settle, equal if they agree from some place
    -- on, with the sum, the product and the comparison of the problem
    (∀ a : W, ∃ x hx, a = el x hx) ∧
    (∀ x y hx hy, (el x hx = el y hy ↔ ∃ N, ∀ n ≥ N, x n = y n) ∧
      el x hx + el y hy = el (fun n => x n + y n) (cauchy_add hx hy) ∧
      el x hx * el y hy = el (fun n => x n * y n) (cauchy_mul hx hy) ∧
      (Lt (el x hx) (el y hy) ↔ ∃ N, ∀ n ≥ N, x n < y n)) ∧
    (0 : W) = el (fun _ => 0) (cauchy_const 0) ∧ (1 : W) = el (fun _ => 1) (cauchy_const 1) ∧
    -- part 1: the list `0.9, 0.99, ...` is not `1`, and the difference is `1/10, 1/100, ...`, which
    -- is not `0` and lies between `0` and `1/n` for every `n ≥ 1`
    (∃ (h : IsCauchy fun n => 1 - 1 / 10 ^ (n + 1)) (hd : IsCauchy fun n => 1 / 10 ^ (n + 1)),
      el _ h ≠ 1 ∧ 1 - el _ h = el _ hd ∧ el _ hd ≠ 0 ∧ Lt 0 (el _ hd) ∧
      ∀ n : ℕ, 1 ≤ n → Lt (el _ hd) (el (fun _ => 1 / (n : ℚ)) (cauchy_const _))) ∧
    -- parts 2 and 3: the two sequences
    (∀ n, odds n = if Even n then 1 / ((n : ℚ) + 1) else 0) ∧
    (∀ n, evens n = if Even n then 0 else 1 / ((n : ℚ) + 1)) ∧
    IsNull odds ∧ IsNull evens ∧ (∀ n, odds n * evens n = 0) ∧
    ∃ (hx : IsCauchy odds) (hy : IsCauchy evens),
      el _ hx ≠ 0 ∧ el _ hy ≠ 0 ∧ el _ hx * el _ hy = 0 ∧
      -- no comparison
      ¬ Lt (el _ hx) (el _ hy) ∧ ¬ Lt (el _ hy) (el _ hx) ∧ el _ hx ≠ el _ hy ∧
      -- no inverse
      ¬ ∃ z : W, el _ hx * z = 1 := by
  have zero : (0 : W) = el (fun _ => 0) (cauchy_const 0) := rfl
  have one : (1 : W) = el (fun _ => 1) (cauchy_const 1) := rfl
  have hx := null_cauchy odds_null
  have hy := null_cauchy evens_null
  have x0 : el _ hx ≠ 0 := by
    rw [zero, Ne, el_eq_iff]
    rintro ⟨N, hN⟩
    exact (at_even N).1.ne' (hN (2 * N) (by omega))
  have y0 : el _ hy ≠ 0 := by
    rw [zero, Ne, el_eq_iff]
    rintro ⟨N, hN⟩
    exact (at_odd N).2.ne' (hN (2 * N + 1) (by omega))
  have xy : el _ hx * el _ hy = 0 := (el_eq_iff (cauchy_mul hx hy) (cauchy_const 0)).2
    ⟨0, fun n _ => odds_mul_evens n⟩
  refine ⟨el_surj, fun _ _ hx hy => ⟨el_eq_iff hx hy, rfl, rfl, lt_iff hx hy⟩, zero, one,
    ⟨nines, null_cauchy rest_null, ?_, ?_, ?_, ?_, fun n hn => ?_⟩, fun _ => rfl, fun _ => rfl,
    odds_null, evens_null, odds_mul_evens, hx, hy, x0, y0, xy, ?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨N, hN⟩ := (el_eq_iff nines (cauchy_const 1)).1 h
    have h1 := hN N le_rfl
    linarith [rest_pos N]
  · rw [sub_eq_iff_eq_add, one]
    exact (el_eq_iff _ (cauchy_add (null_cauchy rest_null) nines)).2
      ⟨0, fun n _ => (add_sub_cancel (rest n) 1).symm⟩
  · rw [zero, Ne, el_eq_iff]
    rintro ⟨N, hN⟩
    exact (rest_pos N).ne' (hN N le_rfl)
  · rw [zero, lt_iff]
    exact ⟨0, fun n _ => rest_pos n⟩
  · rw [lt_iff]
    refine ⟨n, fun k hk => (rest_lt k).trans_le ?_⟩
    have p : (0 : ℚ) < n := by exact_mod_cast hn
    have q : (n : ℚ) ≤ k := by exact_mod_cast hk
    exact one_div_le_one_div_of_le p (by linarith)
  · rw [lt_iff]
    rintro ⟨N, hN⟩
    have h1 := hN (2 * N) (by omega)
    rw [(at_even N).2] at h1
    exact lt_asymm h1 (at_even N).1
  · rw [lt_iff]
    rintro ⟨N, hN⟩
    have h1 := hN (2 * N + 1) (by omega)
    rw [(at_odd N).1] at h1
    exact lt_asymm h1 (at_odd N).2
  · rw [Ne, el_eq_iff]
    rintro ⟨N, hN⟩
    have h1 := hN (2 * N) (by omega)
    rw [(at_even N).2] at h1
    exact (at_even N).1.ne' h1
  · rintro ⟨z, hz⟩
    refine y0 ?_
    calc el _ hy = (el _ hx * z) * el _ hy := by rw [hz, one_mul]
      _ = (el _ hx * el _ hy) * z := mul_right_comm _ _ _
      _ = 0 := by rw [xy, zero_mul]

end Arche.Developments.ThreeDots.Claim6
