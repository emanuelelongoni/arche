import Arche.Lessons.First.W8Digits.Order
import Arche.Lessons.First.W8Digits.Matrix
import Arche.Lessons.ContinuedFractions.Pi

/-! Certificates for the fixed drills of `dev.nt.approx.convergents.name-for-every-number`.

`value a [b, c, …]` is the finite fraction `[a; b, c, …]`, a real number. For a sequence `s` of
digits, `seg s 0 k` is `[s 0; s 1, …, s k]`, and `Names s x` says that the endless list `s` is the
name of `x`. By `names_iff` this is the same as: `x` is irrational and `s k` is the digit `a x k`
that is found by splitting off integer parts. `t x k` is the rest after `k` steps. -/

set_option autoImplicit false

namespace Arche.Drills.Items.NameForEveryNumber

open Filter Topology
open Arche.Lessons.Approximation.ContinuedFraction hiding value
open Arche.Lessons.ContinuedFractions (EverySequence.P EverySequence.Q EverySequence.everySequence
  EverySequence.of_limit EverySequence.to_number EverySequence.p_eq EverySequence.q_eq
  Error.error Error.digit_pos Comparison.compare Pairs.t_step)
open Arche.Lessons.ContinuedFractions.EverySequence (P Q)
open Arche.Lessons.First.W8Digits.Finite
open Arche.Lessons.First.W8Digits (Matrix.fraction Matrix.coprime Order.steps Order.floor_lt
  Order.golden Order.golden_digits Order.golden_irrational Order.golden_facts Order.big
  Order.big_digits Order.big_irrational Order.big_facts Order.false_order)

noncomputable section

/-! ### Tools -/

/-- `x = [s 0; s 1, s 2, …]`: the digits after the first are at least `1`, and the fractions
`[s 0; s 1, …, s k]` converge to `x`. -/
def Names (s : ℕ → ℤ) (x : ℝ) : Prop :=
  (∀ k, 1 ≤ s (k + 1)) ∧ Tendsto (fun k => seg s 0 k) atTop (𝓝 x)

/-- The endless list of a number consists of its digits. -/
lemma names_iff {s : ℕ → ℤ} {x : ℝ} : Names s x ↔ Irrational x ∧ ∀ k, a x k = s k := by
  constructor
  · rintro ⟨hs, lim⟩
    exact EverySequence.of_limit hs (lim.congr fun k => (Matrix.fraction hs k).1)
  · rintro ⟨h, e⟩
    obtain rfl : a x = s := funext e
    have hs := Error.digit_pos h
    exact ⟨hs, (EverySequence.to_number h).congr fun k => (Matrix.fraction hs k).1.symm⟩

/-- Every allowed list is the name of a number. -/
lemma exists_number {s : ℕ → ℤ} (hs : ∀ k, 1 ≤ s (k + 1)) : ∃ x, Names s x := by
  obtain ⟨x, ⟨-, h⟩, e, -⟩ := EverySequence.everySequence hs
  exact ⟨x, names_iff.mpr ⟨h, e⟩⟩

/-- The digits of `l`, and then ones without end. -/
def thenOnes (l : List ℤ) (k : ℕ) : ℤ := l.getD k 1

lemma thenOnes_number {l : List ℤ} (hl : ∀ d ∈ l, 1 ≤ d) : ∃ x, Names (thenOnes l) x := by
  refine exists_number fun k => ?_
  unfold thenOnes
  by_cases h : k + 1 < l.length
  · rw [List.getD_eq_getElem _ _ h]; exact hl _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ (not_lt.mp h)]

/-- The number `q ^ 2 * |x - p / q|`. -/
def size (x : ℝ) (p q : ℤ) : ℝ := (q : ℝ) ^ 2 * |x - p / q|

/-- The next digit decides. -/
lemma size_bounds {s : ℕ → ℤ} {x : ℝ} (h : Names s x) (k : ℕ) :
    1 / ((s (k + 1) : ℝ) + 2) < size x (P s (k + 1)) (Q s (k + 1)) ∧
      size x (P s (k + 1)) (Q s (k + 1)) < 1 / (s (k + 1) : ℝ) := by
  have hs := h.1
  obtain ⟨hx, e⟩ := names_iff.mp h
  obtain rfl : a x = s := funext e
  obtain ⟨lo, hi⟩ := (Error.error hx).2.2 k
  rw [EverySequence.p_eq, EverySequence.q_eq] at lo hi
  have A : (1 : ℝ) ≤ a x (k + 1) := by exact_mod_cast hs k
  have B : (0 : ℝ) < Q (a x) (k + 1) := by
    exact_mod_cast lt_of_lt_of_le one_pos (Matrix.fraction hs k).2
  have B2 := pow_pos B 2
  unfold size
  constructor
  · rw [div_lt_iff₀ (by positivity)] at lo ⊢
    linarith
  · rw [lt_div_iff₀ (by positivity)] at hi ⊢
    linarith

/-- The first difference decides. -/
lemma first_difference {s u : ℕ → ℤ} {x y : ℝ} (hx : Names s x) (hy : Names u y) {k : ℕ}
    (hk : s k ≠ u k) (h : ∀ j < k, s j = u j) :
    (Even k → (x < y ↔ s k < u k)) ∧ (Odd k → (x < y ↔ u k < s k)) := by
  obtain ⟨ix, ex⟩ := names_iff.mp hx
  obtain ⟨iy, ey⟩ := names_iff.mp hy
  obtain ⟨e, o⟩ := Order.steps ix iy k fun j hj => by rw [ex, ey, h j hj]
  rw [← ex, ← ey] at hk ⊢
  exact ⟨fun c => (e c).trans (Order.floor_lt hk), fun c => (o c).trans (Order.floor_lt hk.symm)⟩

/-- Even convergents lie below the number and odd ones above it. -/
lemma sides {s : ℕ → ℤ} {x : ℝ} (h : Names s x) (k : ℕ) :
    (Even k → seg s 0 k < x) ∧ (Odd k → x < seg s 0 k) := by
  have hs := h.1
  obtain ⟨hx, e⟩ := names_iff.mp h
  obtain rfl : a x = s := funext e
  have c := (convergents hx k).2.2.2.2
  rwa [EverySequence.p_eq, EverySequence.q_eq, ← (Matrix.fraction hs k).1] at c

/-- The digits `2, 1, 2, 1, …` -/
def twoOne (k : ℕ) : ℤ := if Even k then 2 else 1

lemma big_names : Names twoOne (1 + √3) := by
  refine names_iff.mpr ⟨Order.big_irrational.1, fun k => ?_⟩
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' k
  · exact (Order.big_digits n).1.2.trans (by simp [twoOne])
  · exact (Order.big_digits n).2.2.trans (by simp [twoOne])

lemma names_unique {s u : ℕ → ℤ} {x : ℝ} (h : Names s x) (h' : Names u x) : s = u :=
  funext fun k => ((names_iff.mp h).2 k).symm.trans ((names_iff.mp h').2 k)

lemma root_three : (1.732 : ℝ) < √3 ∧ √3 < 1.7321 ∧ √3 ^ 2 = 3 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num),
    Real.sq_sqrt (by norm_num)⟩

/-! ### The drills -/

/-- The digits of `√3` are `1`, and then `1, 2` for ever, and no other list is a name of `√3`; so
`a, b, c, d` are the first four digits exactly if they are `1, 1, 2, 1`. The rests are those of the
explanation. -/
theorem first_digits :
    ((∃ s, Names s √3) ∧ ∀ s, Names s √3 → ∀ a b c d : ℤ,
      (s 0 = a ∧ s 1 = b ∧ s 2 = c ∧ s 3 = d) ↔ (a = 1 ∧ b = 1 ∧ c = 2 ∧ d = 1)) ∧
    (∀ s, Names s √3 → s 0 = 1 ∧ ∀ n, s (2 * n + 1) = 1 ∧ s (2 * n + 2) = 2) ∧
    -- the calculation
    (1 < √3 ∧ √3 < 2) ∧
    (t √3 1 = 1 / (√3 - 1) ∧ t √3 1 = (√3 + 1) / 2 ∧ 1.36 < t √3 1 ∧ t √3 1 < 1.37) ∧
    (t √3 2 = 2 / (√3 - 1) ∧ t √3 2 = √3 + 1 ∧ 2.73 < t √3 2 ∧ t √3 2 < 2.74) ∧
    t √3 3 = 1 / (√3 - 1) := by
  obtain ⟨l, u, S⟩ := root_three
  have ir : Irrational √3 := by
    simpa using Nat.Prime.irrational_sqrt (show Nat.Prime 3 by norm_num)
  have ne : √3 - 1 ≠ 0 := by linarith
  have E1 : 1 / (√3 - 1) = (√3 + 1) / 2 := by
    rw [div_eq_div_iff ne two_ne_zero]; linarith
  have E2 : 2 / (√3 - 1) = √3 + 1 := by rw [div_eq_iff ne]; linarith
  have E3 : 1 / ((√3 + 1) / 2 - 1) = √3 + 1 := by
    rw [show (√3 + 1) / 2 - 1 = (√3 - 1) / 2 by ring, one_div_div, E2]
  have f0 : ⌊√3⌋ = 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  have f1 : ⌊(√3 + 1) / 2⌋ = 1 :=
    Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  have f2 : ⌊√3 + 1⌋ = 2 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  have next {k : ℕ} (h : t √3 k = (√3 + 1) / 2) : t √3 (k + 1) = √3 + 1 := by
    rw [t, h, f1, Int.cast_one, E3]
  have next' {k : ℕ} (h : t √3 k = √3 + 1) : t √3 (k + 1) = 1 / (√3 - 1) := by
    rw [t, h, f2]; congr 1; push_cast; ring
  have T1 : t √3 1 = 1 / (√3 - 1) := by rw [t, t, f0, Int.cast_one]
  have T (n : ℕ) : t √3 (2 * n + 1) = (√3 + 1) / 2 := by
    induction n with
    | zero => exact T1.trans E1
    | succ n ih => exact (next' (next ih)).trans E1
  have D : ∀ s, Names s √3 → s 0 = 1 ∧ ∀ n, s (2 * n + 1) = 1 ∧ s (2 * n + 2) = 2 := by
    intro s hs
    have e := (names_iff.mp hs).2
    exact ⟨(e 0).symm.trans f0, fun n => ⟨by rw [← e, a, T, f1], by rw [← e, a, next (T n), f2]⟩⟩
  have T2 := next (T 0)
  have T10 := T 0
  simp only [mul_zero, zero_add] at T10 T2
  refine ⟨⟨⟨a √3, names_iff.mpr ⟨ir, fun _ => rfl⟩⟩, fun s hs a b c d => ?_⟩, D,
    ⟨by linarith, by linarith⟩, ⟨T1, T10, ?_, ?_⟩, ⟨T2.trans E2.symm, T2, ?_, ?_⟩, next' T2⟩
  · obtain ⟨h0, h⟩ := D s hs
    have h1 := (h 0).1
    have h2 := (h 0).2
    have h3 := (h 1).1
    simp only [mul_zero, zero_add, mul_one] at h1 h2 h3
    rw [h0, h1, h2, show s 3 = 1 from h3]
    constructor <;> (rintro ⟨rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩)
  · rw [T10]; norm_num; linarith
  · rw [T10]; norm_num; linarith
  · rw [T2]; norm_num; linarith
  · rw [T2]; norm_num; linarith

/-- `[2; 2, 2, …]` is `1 + √2` and no other number, so the other three options are wrong. Their
digits are those of the notes. The equation of the explanation has the positive solution `1 + √2`
only. -/
theorem number_from_digits :
    (∀ x : ℝ, Names (fun _ => 2) x ↔ x = 1 + √2) ∧
    (¬ Names (fun _ => 2) √2 ∧ ¬ Names (fun _ => 2) ((1 + √5) / 2) ∧
      ¬ Names (fun _ => 2) (1 + √3)) ∧
    -- the notes
    ((∀ s, Names s √2 → s 0 = 1) ∧ Names (fun _ => 1) ((1 + √5) / 2) ∧
      Names twoOne (1 + √3) ∧ ∀ n, twoOne (2 * n) = 2 ∧ twoOne (2 * n + 1) = 1) ∧
    -- the explanation
    ((∀ x : ℝ, Names (fun _ => 2) x → x = 2 + 1 / x ∧ x ^ 2 = 2 * x + 1) ∧
      ∀ x : ℝ, 0 < x → (x ^ 2 = 2 * x + 1 ↔ x = 1 + √2)) := by
  have S : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have L : 1 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have key : ∀ x : ℝ, 0 < x → (x ^ 2 = 2 * x + 1 ↔ x = 1 + √2) := by
    refine fun x hx => ⟨fun e => ?_, ?_⟩
    · have : (x - (1 + √2)) * (x - 1 + √2) = 0 := by linear_combination e - S
      rcases mul_eq_zero.mp this with h | h <;> linarith
    · rintro rfl; linear_combination S
  have N : Names (fun _ => 2) (1 + √2) := by
    refine names_iff.mpr ⟨by simpa using irrational_sqrt_two.ratCast_add 1, fun k => ?_⟩
    have T := (digits.2 0).1
    have E := (digits.2 k).2
    rw [a, Arche.Lessons.ContinuedFractions.EverySequence.t_shift, T] at E
    rwa [a, add_comm]
  have only : ∀ x : ℝ, Names (fun _ => 2) x ↔ x = 1 + √2 :=
    fun x => ⟨fun h => tendsto_nhds_unique h.2 N.2, by rintro rfl; exact N⟩
  have G : Names (fun _ => 1) ((1 + √5) / 2) :=
    names_iff.mpr ⟨Order.golden_irrational, Order.golden_digits⟩
  have R2 : ∀ s, Names s √2 → s 0 = 1 := fun s h => ((names_iff.mp h).2 0).symm.trans digits.1
  refine ⟨only, ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, ⟨R2, G, big_names, fun n => ?_⟩,
    fun x h => ?_, key⟩
  · exact absurd (R2 _ h) (by norm_num)
  · exact absurd (congrFun (names_unique h G) 0) (by norm_num)
  · exact absurd (congrFun (names_unique h big_names) 1) (by simp [twoOne])
  · simp [twoOne]
  · obtain rfl := (only x).mp h
    have e := (key (1 + √2) (by linarith)).mpr rfl
    refine ⟨?_, e⟩
    field_simp
    linarith

/-- For every number with the digits `[1; 2, 30, 1, 500, 2, …]` the convergent `[1; 2, 30, 1]` gives
the smallest value of `q ^ 2 * |α - p / q|` among the four. The values are compared as in the
explanation, and the bounds by the next digit hold for every number and every convergent. -/
theorem where_to_stop :
    (∀ (s : ℕ → ℤ) (α : ℝ), Names s α →
      s 0 = 1 → s 1 = 2 → s 2 = 30 → s 3 = 1 → s 4 = 500 → s 5 = 2 →
      (size α 94 63 < size α 3 2 ∧ size α 94 63 < size α 91 61 ∧
        size α 94 63 < size α 47091 31561) ∧
      size α 94 63 < 1 / 500 ∧ 1 / 32 < size α 3 2 ∧ 1 / 3 < size α 91 61 ∧
        1 / 4 < size α 47091 31561) ∧
    -- the four convergents in lowest terms
    ((value 1 [2] = 3 / 2 ∧ value 1 [2, 30] = 91 / 61 ∧ value 1 [2, 30, 1] = 94 / 63 ∧
        value 1 [2, 30, 1, 500] = 47091 / 31561) ∧
      IsCoprime (3 : ℤ) 2 ∧ IsCoprime (91 : ℤ) 61 ∧ IsCoprime (94 : ℤ) 63 ∧
        IsCoprime (47091 : ℤ) 31561) ∧
    -- the next digit decides
    (∀ (s : ℕ → ℤ) (α : ℝ), Names s α → ∀ k, ∀ p q : ℤ, 0 < q → IsCoprime p q →
      seg s 0 k = p / q →
      1 / ((s (k + 1) : ℝ) + 2) < size α p q ∧ size α p q < 1 / (s (k + 1) : ℝ)) ∧
    -- there are such numbers
    ∃ (s : ℕ → ℤ) (α : ℝ), Names s α ∧
      s 0 = 1 ∧ s 1 = 2 ∧ s 2 = 30 ∧ s 3 = 1 ∧ s 4 = 500 ∧ s 5 = 2 := by
  refine ⟨fun s α h h0 h1 h2 h3 h4 h5 => ?_, ⟨?_, by norm_num, by norm_num, by norm_num,
    by norm_num⟩, fun s α h k p q hq hc e => ?_, ?_⟩
  · have b1 := (size_bounds h 1).1
    have b2 := (size_bounds h 2).1
    have b3 := (size_bounds h 3).2
    have b4 := (size_bounds h 4).1
    norm_num [P, Q, h0, h1, h2, h3, h4, h5] at b1 b2 b3 b4
    norm_num
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> linarith
  · norm_num [value, cf]
  · obtain ⟨f, g⟩ := Matrix.fraction h.1 k
    obtain ⟨rfl, rfl⟩ := Rat.div_int_inj (a := p) (b := q) (c := P s (k + 1)) (d := Q s (k + 1)) hq
      (by omega) (Int.isCoprime_iff_gcd_eq_one.mp hc)
      (Int.isCoprime_iff_gcd_eq_one.mp (Matrix.coprime s k)) (by exact_mod_cast e.symm.trans f)
    exact size_bounds h k
  · obtain ⟨x, hx⟩ := thenOnes_number (l := [1, 2, 30, 1, 500, 2]) (by simp)
    exact ⟨_, x, hx, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every number whose digits begin with `2, 1, 3` is larger than `[2; 1, 3] = 11/4`, whatever the
other digits are. The steps of the explanation hold, and for every number the convergents lie in
turn below and above it. -/
theorem which_side :
    (∀ (s : ℕ → ℤ) (α : ℝ), Names s α → s 0 = 2 → s 1 = 1 → s 2 = 3 →
      value 2 [1, 3] < α ∧ (2 : ℝ) < α ∧
      -- the rest `t α 2` stands in the place of the digit `3`
      α = 2 + 1 / (1 + 1 / t α 2) ∧ 3 < t α 2 ∧ 1 + 1 / t α 2 < 1 + 1 / 3 ∧
      1 / (1 + 1 / 3) < 1 / (1 + 1 / t α 2)) ∧
    value 2 [1, 3] = 11 / 4 ∧
    (∀ (s : ℕ → ℤ) (α : ℝ), Names s α → ∀ k,
      (Even k → seg s 0 k < α) ∧ (Odd k → α < seg s 0 k)) ∧
    ∃ (s : ℕ → ℤ) (α : ℝ), Names s α ∧ s 0 = 2 ∧ s 1 = 1 ∧ s 2 = 3 ∧ s 3 = 1 := by
  refine ⟨fun s α h h0 h1 h2 => ?_, by norm_num [value, cf], fun s α h => sides h, ?_⟩
  · obtain ⟨hx, e⟩ := names_iff.mp h
    have s2 := (sides h 2).1 (by decide)
    have s0 := (sides h 0).1 (by decide)
    have E0 := Pairs.t_step α 0
    have E1 := Pairs.t_step α 1
    have g := gap hx 2
    rw [e, h0] at E0
    rw [e, h1] at E1
    rw [e, h2] at g
    rw [seg_zero, h0] at s0
    simp only [seg, tail, List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, zero_add,
      h0, h1, h2, Nat.reduceAdd] at s2
    push_cast at E0 E1 g s0
    rw [E1] at E0
    have i : 1 / t α 2 < 1 / 3 := one_div_lt_one_div_of_lt (by norm_num) g
    have i0 : 0 < 1 / t α 2 := one_div_pos.mpr (by linarith)
    exact ⟨s2, s0, E0, g, by linarith, one_div_lt_one_div_of_lt (by linarith) (by linarith)⟩
  · obtain ⟨x, hx⟩ := thenOnes_number (l := [2, 1, 3, 1]) (by simp)
    exact ⟨_, x, hx, rfl, rfl, rfl, rfl⟩

/-- The first and the third claim are true and the second is false, by `311/99`. The convergents of
`π` and the numbers of the explanation are those of the text. -/
theorem two_senses :
    (∀ p q : ℤ, 1 ≤ q → q ≤ 105 → |7 * Real.pi - 22| ≤ |q * Real.pi - p|) ∧
    (¬ ∀ p q : ℤ, 1 ≤ q → q ≤ 105 → |Real.pi - 22 / 7| ≤ |Real.pi - p / q|) ∧
    (∀ p q : ℤ, 1 ≤ q → q ≤ 112 → |106 * Real.pi - 333| ≤ |q * Real.pi - p|) ∧
    -- the first convergents, with the denominators `7, 106, 113` one after the other
    (List.range 4).map (fun n => (p Real.pi (n + 1), q Real.pi (n + 1))) =
      [(3, 1), (22, 7), (333, 106), (355, 113)] ∧
    -- `311/99`
    (|Real.pi - 311 / 99| < |Real.pi - 22 / 7| ∧ (3.1414 : ℝ) < 311 / 99 ∧ (311 : ℝ) / 99 < 3.1415 ∧
      (3.142 : ℝ) < 22 / 7 ∧ (22 : ℝ) / 7 < 3.143 ∧
      1.9 * |7 * Real.pi - 22| < |99 * Real.pi - 311| ∧
      |99 * Real.pi - 311| < 2.1 * |7 * Real.pi - 22|) := by
  have l := Real.pi_gt_d6
  have u := Real.pi_lt_d6
  have ir := Arche.Lessons.Approximation.Pi.piIrrational
  have T := Arche.Lessons.ContinuedFractions.Pi.table
  have R : List.range 5 = [0, 1, 2, 3, 4] := by decide
  rw [R] at T
  simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq, zero_add, Nat.reduceAdd] at T
  obtain ⟨⟨p1, q1⟩, ⟨p2, q2⟩, ⟨p3, q3⟩, ⟨p4, q4⟩, -⟩ := T
  have A7 : |7 * Real.pi - 22| = 22 - 7 * Real.pi := by rw [abs_of_neg (by linarith)]; ring
  have A99 : |99 * Real.pi - 311| = 99 * Real.pi - 311 := abs_of_pos (by linarith)
  have B7 : |Real.pi - 22 / 7| = 22 / 7 - Real.pi := by rw [abs_of_neg (by linarith)]; ring
  have B99 : |Real.pi - 311 / 99| = Real.pi - 311 / 99 := abs_of_pos (by linarith)
  have near : |Real.pi - 311 / 99| < |Real.pi - 22 / 7| := by rw [B7, B99]; linarith
  refine ⟨fun p q h1 h2 => ?_, fun H => ?_, fun p q h1 h2 => ?_, ?_, near, by norm_num, by norm_num,
    by norm_num, by norm_num, by rw [A7, A99]; linarith, by rw [A7, A99]; linarith⟩
  · have c := Comparison.compare ir 1 p q (by omega) (by rw [q3]; omega)
    rw [p2, q2] at c
    exact_mod_cast c
  · have c := H 311 99 (by norm_num) (by norm_num)
    push_cast at c
    exact absurd c (not_le.mpr near)
  · have c := Comparison.compare ir 2 p q (by omega) (by rw [q4]; omega)
    rw [p3, q3] at c
    exact_mod_cast c
  · rw [show List.range 4 = [0, 1, 2, 3] by decide]
    simp [p1, q1, p2, q2, p3, q3, p4, q4]

/-- `(3, 4) = u (2, 3) + v (5, 7)` holds for the integers `u = -1`, `v = 1` only, and every point
with integer coordinates is a combination of the two arrows with integers. -/
theorem two_arrows :
    (∀ u v : ℤ, ((3, 4) : ℤ × ℤ) = u • (2, 3) + v • (5, 7) ↔ u = -1 ∧ v = 1) ∧
    (∀ u v : ℤ, ((3, 4) : ℤ × ℤ) = u • (2, 3) + v • (5, 7) ↔
      2 * u + 5 * v = 3 ∧ 3 * u + 7 * v = 4) ∧
    (∀ u v : ℤ, 3 * (2 * u + 5 * v) - 2 * (3 * u + 7 * v) = v) ∧ (3 * 3 - 2 * 4 : ℤ) = 1 ∧
    (2 * 7 - 5 * 3 : ℤ) = -1 ∧
    ∀ z : ℤ × ℤ, ∃ u v : ℤ, z = u • (2, 3) + v • (5, 7) := by
  refine ⟨fun u v => ?_, fun u v => ?_, fun u v => by ring, by norm_num, by norm_num,
    fun ⟨x, y⟩ => ⟨5 * y - 7 * x, 3 * x - 2 * y, ?_⟩⟩
  · simp [Prod.ext_iff]; omega
  · simp [Prod.ext_iff]; omega
  · simp [Prod.ext_iff]; constructor <;> ring

/-- For all numbers `α = [1; 3, 1, …]`, `β = [1; 2, 3, …]`, `γ = [1; 2, 5, …]`, whatever the other
digits are, `α < β < γ`. So the other two orders never hold, and nothing depends on the digits that
are not shown. The first difference decides for any two numbers. -/
theorem compare_names :
    (∀ (s u w : ℕ → ℤ) (α β γ : ℝ), Names s α → Names u β → Names w γ →
      (s 0 = 1 ∧ s 1 = 3 ∧ s 2 = 1) → (u 0 = 1 ∧ u 1 = 2 ∧ u 2 = 3) →
      (w 0 = 1 ∧ w 1 = 2 ∧ w 2 = 5) →
      (α < β ∧ β < γ) ∧ ¬ (β < γ ∧ γ < α) ∧ ¬ (α < γ ∧ γ < β)) ∧
    (∀ (s u : ℕ → ℤ) (x y : ℝ), Names s x → Names u y → ∀ k, s k ≠ u k → (∀ j < k, s j = u j) →
      (Even k → (x < y ↔ s k < u k)) ∧ (Odd k → (x < y ↔ u k < s k))) ∧
    ∃ (s u w : ℕ → ℤ) (α β γ : ℝ), Names s α ∧ Names u β ∧ Names w γ ∧
      (s 0 = 1 ∧ s 1 = 3 ∧ s 2 = 1) ∧ (u 0 = 1 ∧ u 1 = 2 ∧ u 2 = 3) ∧
      (w 0 = 1 ∧ w 1 = 2 ∧ w 2 = 5) := by
  refine ⟨?_, fun s u x y hx hy k hk h => first_difference hx hy hk h, ?_⟩
  · rintro s u w α β γ hα hβ hγ ⟨s0, s1, s2⟩ ⟨u0, u1, u2⟩ ⟨w0, w1, w2⟩
    have A : α < β := ((first_difference hα hβ (k := 1) (by omega) fun j hj => by
      obtain rfl : j = 0 := by omega
      omega).2 (by decide)).mpr (by omega)
    have B : β < γ := ((first_difference hβ hγ (k := 2) (by omega) fun j hj => by
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      all_goals omega).1 (by decide)).mpr (by omega)
    exact ⟨⟨A, B⟩, fun h => lt_asymm (A.trans B) h.2, fun h => lt_asymm B h.2⟩
  · obtain ⟨x, hx⟩ := thenOnes_number (l := [1, 3, 1]) (by simp)
    obtain ⟨y, hy⟩ := thenOnes_number (l := [1, 2, 3]) (by simp)
    obtain ⟨z, hz⟩ := thenOnes_number (l := [1, 2, 5]) (by simp)
    exact ⟨_, _, _, x, y, z, hx, hy, hz, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- Among the numbers whose digits are all `1` or `2` there is a largest one, `1 + √3`, and no
other number is the largest. Its digits are `2, 1, 2, 1, …`, so the first four are `2, 1, 2, 1`. -/
theorem largest_with_one_two :
    (∀ M : ℝ, IsGreatest {x : ℝ | ∃ s, Names s x ∧ ∀ k, s k = 1 ∨ s k = 2} M ↔ M = 1 + √3) ∧
    (∀ s, Names s (1 + √3) → ∀ a b c d : ℤ,
      (s 0 = a ∧ s 1 = b ∧ s 2 = c ∧ s 3 = d) ↔ (a = 2 ∧ b = 1 ∧ c = 2 ∧ d = 1)) ∧
    (∀ s, Names s (1 + √3) ↔ ∀ n, s (2 * n) = 2 ∧ s (2 * n + 1) = 1) ∧
    -- the equations of the explanation
    ((1 + √3) = 2 + 1 / (1 + 1 / (1 + √3)) ∧
      ∀ x : ℝ, 0 < x → ((x = 2 + 1 / (1 + 1 / x) ↔ x ^ 2 = 2 * x + 2) ∧
        (x ^ 2 = 2 * x + 2 ↔ x = 1 + √3))) := by
  obtain ⟨l, -, S⟩ := root_three
  have F := Order.false_order.2.2.2.2.2.1.1
  have set_eq : {x : ℝ | ∃ s, Names s x ∧ ∀ k, s k = 1 ∨ s k = 2} =
      {x : ℝ | Irrational x ∧ ∀ k, a x k = 1 ∨ a x k = 2} := by
    ext x
    constructor
    · rintro ⟨s, hs, h⟩
      obtain ⟨i, e⟩ := names_iff.mp hs
      exact ⟨i, fun k => by rw [e]; exact h k⟩
    · rintro ⟨i, h⟩
      exact ⟨a x, names_iff.mpr ⟨i, fun _ => rfl⟩, h⟩
  have D (n : ℕ) : twoOne (2 * n) = 2 ∧ twoOne (2 * n + 1) = 1 := by simp [twoOne]
  refine ⟨fun M => ?_, fun s hs a b c d => ?_, fun s => ⟨fun h => ?_, fun h => ?_⟩,
    Order.big_facts.2.2.2.1, fun x hx => ⟨?_, fun e => ?_, ?_⟩⟩
  · rw [set_eq]
    exact ⟨fun h => h.unique F, by rintro rfl; exact F⟩
  · obtain rfl := names_unique hs big_names
    rw [show twoOne 0 = 2 from (D 0).1, show twoOne 1 = 1 from (D 0).2,
      show twoOne 2 = 2 from (D 1).1, show twoOne 3 = 1 from (D 1).2]
    constructor <;> (rintro ⟨rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩)
  · obtain rfl := names_unique h big_names
    exact D
  · obtain rfl : s = twoOne := by
      funext k
      obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' k
      · rw [(h n).1, (D n).1]
      · rw [(h n).2, (D n).2]
    exact big_names
  · have E : 2 + 1 / (1 + 1 / x) = 2 + x / (x + 1) := by field_simp
    rw [E, ← sub_eq_iff_eq_add', eq_div_iff (by linarith)]
    constructor <;> intro h <;> linarith
  · have : (x - (1 + √3)) * (x - 1 + √3) = 0 := by linear_combination e - S
    rcases mul_eq_zero.mp this with h | h <;> linarith
  · rintro rfl; linear_combination S

end

end Arche.Drills.Items.NameForEveryNumber
