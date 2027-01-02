import Arche.Lessons.QSeries.TwoSquares
import Mathlib

/-! Jacobi's count for four odd squares, by a pairing of solutions with opposite signs. -/

namespace Arche.Lessons.Next.N5SquareSums.FourOdd

open Finset

/-! ### Signs of integers -/

/-- The integer with the absolute value `n` and the sign `b`. -/
def sg (b : Bool) (n : ℕ) : ℤ := if b then n else -n

lemma sg_natAbs (b : Bool) (n : ℕ) : (sg b n).natAbs = n := by cases b <;> simp [sg]

lemma sg_sq (b : Bool) (n : ℕ) : (sg b n)^2 = (n:ℤ)^2 := by cases b <;> simp [sg]

lemma sg_pos (b : Bool) {n : ℕ} (h : 0 < n) : decide (0 < sg b n) = b := by
  cases b <;> simp [sg, h]

lemma sg_self (x : ℤ) : sg (decide (0 < x)) x.natAbs = x := by
  simp only [sg, decide_eq_true_eq]
  split_ifs <;> omega

lemma sq_mod (a : ℕ) : (a % 2 = 0 ∧ a^2 % 4 = 0) ∨ (a % 2 = 1 ∧ a^2 % 4 = 1) := by
  rcases Nat.even_or_odd' a with ⟨k, rfl | rfl⟩
  · left; rw [show (2*k)^2 = 4*k^2 by ring]; omega
  · right; rw [show (2*k+1)^2 = 4*(k^2+k)+1 by ring]; omega

/-! ### Step 1: a linear equation with signs -/

/-- `χ(d)` is `1` for `d ≡ 1`, and `-1` for `d ≡ 3` modulo `4`. -/
def χ (d : ℕ) : ℤ := (if d % 4 = 1 then 1 else 0) - (if d % 4 = 3 then 1 else 0)

/-- The pairs of positive odd integers with `a² + b² = 2m`. -/
def P (m : ℕ) : Finset (ℕ × ℕ) :=
  {p ∈ range (2*m+1) ×ˢ range (2*m+1) | p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1^2 + p.2^2 = 2*m}

lemma mem_P {m : ℕ} {p : ℕ × ℕ} :
    p ∈ P m ↔ p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1^2 + p.2^2 = 2*m := by
  rw [P, mem_filter, and_iff_right_iff_imp]
  rintro ⟨-, -, h⟩
  have := Nat.le_self_pow two_ne_zero p.1
  have := Nat.le_self_pow two_ne_zero p.2
  simp only [mem_product, mem_range]
  omega

/-- For odd `m` the integer solutions of `a² + b² = 2m` are the pairs of odd numbers with signs. -/
def signs {m : ℕ} (hm : m % 2 = 1) :
    {p : ℤ × ℤ // p.1^2 + p.2^2 = ((2*m : ℕ) : ℤ)} ≃ (Bool × Bool) × P m where
  toFun p := ((decide (0 < p.1.1), decide (0 < p.1.2)), ⟨(p.1.1.natAbs, p.1.2.natAbs), by
    have h : p.1.1.natAbs^2 + p.1.2.natAbs^2 = 2*m := by
      have := p.2
      rw [← Int.natAbs_sq p.1.1, ← Int.natAbs_sq p.1.2] at this
      exact_mod_cast this
    have := sq_mod p.1.1.natAbs
    have := sq_mod p.1.2.natAbs
    exact mem_P.mpr ⟨by dsimp only; omega, by dsimp only; omega, h⟩⟩)
  invFun q := ⟨(sg q.1.1 q.2.1.1, sg q.1.2 q.2.1.2), by
    have := (mem_P.mp q.2.2).2.2
    simp only [sg_sq]
    exact_mod_cast this⟩
  left_inv p := by simp [sg_self]
  right_inv q := by
    have h := mem_P.mp q.2.2
    simp [sg_natAbs, sg_pos _ (show 0 < q.2.1.1 by omega), sg_pos _ (show 0 < q.2.1.2 by omega)]

/-- For odd `m` the number of the pairs is `∑ χ(d)` over the divisors `d` of `m`. -/
lemma card_P {m : ℕ} (hm : m % 2 = 1) : (#(P m) : ℤ) = ∑ d ∈ m.divisors, χ d := by
  have h := (Arche.Lessons.QSeries.TwoSquares.two_squares (2*m) (by omega)).2
  rw [Nat.card_congr (signs hm), Nat.card_prod, Nat.card_eq_fintype_card (α := Bool × Bool),
    Nat.card_eq_fintype_card, Fintype.card_coe] at h
  -- even divisors do not count
  have odd (s : ℕ) (hs : s % 2 = 1) (c : ℕ) (hc : c % 4 = s) : c ∣ 2*m ↔ c ∣ m :=
    Nat.Coprime.dvd_mul_left (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega)))
  have same (s : ℕ) (hs : s % 2 = 1) :
      {c ∈ (2*m).divisors | c % 4 = s} = {c ∈ m.divisors | c % 4 = s} := by
    ext c
    simp only [mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨a, _⟩, b⟩; exact ⟨⟨(odd s hs c b).mp a, by omega⟩, b⟩
    · rintro ⟨⟨a, _⟩, b⟩; exact ⟨⟨(odd s hs c b).mpr a, by omega⟩, b⟩
  rw [same 1 rfl, same 3 rfl] at h
  simp only [χ, sum_sub_distrib, sum_boole]
  simp only [Fintype.card_prod, Fintype.card_bool] at h
  push_cast at h
  linarith

/-- The quadruples `((a,b),(c,d))` of positive odd integers with `a² + b² + c² + d² = 4u`. -/
def Q (u : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  {q ∈ (range (4*u+1) ×ˢ range (4*u+1)) ×ˢ (range (4*u+1) ×ˢ range (4*u+1)) |
    (q.1.1 % 2 = 1 ∧ q.1.2 % 2 = 1 ∧ q.2.1 % 2 = 1 ∧ q.2.2 % 2 = 1) ∧
      q.1.1^2 + q.1.2^2 + (q.2.1^2 + q.2.2^2) = 4*u}

lemma mem_Q {u : ℕ} {q : (ℕ × ℕ) × (ℕ × ℕ)} : q ∈ Q u ↔
    (q.1.1 % 2 = 1 ∧ q.1.2 % 2 = 1 ∧ q.2.1 % 2 = 1 ∧ q.2.2 % 2 = 1) ∧
      q.1.1^2 + q.1.2^2 + (q.2.1^2 + q.2.2^2) = 4*u := by
  rw [Q, mem_filter, and_iff_right_iff_imp]
  rintro ⟨-, h⟩
  have := Nat.le_self_pow two_ne_zero q.1.1
  have := Nat.le_self_pow two_ne_zero q.1.2
  have := Nat.le_self_pow two_ne_zero q.2.1
  have := Nat.le_self_pow two_ne_zero q.2.2
  simp only [mem_product, mem_range]
  omega

/-- The solutions `((x,d),(y,e))` of `xd + ye = 2u` in positive odd integers. -/
def S (u : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  {q ∈ (range (2*u+1) ×ˢ range (2*u+1)) ×ˢ (range (2*u+1) ×ˢ range (2*u+1)) |
    (q.1.1 % 2 = 1 ∧ q.1.2 % 2 = 1 ∧ q.2.1 % 2 = 1 ∧ q.2.2 % 2 = 1) ∧
      q.1.1*q.1.2 + q.2.1*q.2.2 = 2*u}

lemma mem_S {u : ℕ} {q : (ℕ × ℕ) × (ℕ × ℕ)} : q ∈ S u ↔
    (q.1.1 % 2 = 1 ∧ q.1.2 % 2 = 1 ∧ q.2.1 % 2 = 1 ∧ q.2.2 % 2 = 1) ∧
      q.1.1*q.1.2 + q.2.1*q.2.2 = 2*u := by
  rw [S, mem_filter, and_iff_right_iff_imp]
  rintro ⟨⟨a, b, c, d⟩, h⟩
  have := Nat.le_mul_of_pos_right q.1.1 (show 0 < q.1.2 by omega)
  have := Nat.le_mul_of_pos_left q.1.2 (show 0 < q.1.1 by omega)
  have := Nat.le_mul_of_pos_right q.2.1 (show 0 < q.2.2 by omega)
  have := Nat.le_mul_of_pos_left q.2.2 (show 0 < q.2.1 by omega)
  simp only [mem_product, mem_range]
  omega

/-- The pairs of odd numbers `m`, `n` with `m + n = 2u`. -/
def T (u : ℕ) : Finset (ℕ × ℕ) := {t ∈ antidiagonal (2*u) | t.1 % 2 = 1 ∧ t.2 % 2 = 1}

lemma mem_T {u : ℕ} {t : ℕ × ℕ} : t ∈ T u ↔ t.1 + t.2 = 2*u ∧ t.1 % 2 = 1 ∧ t.2 % 2 = 1 := by
  rw [T, mem_filter, HasAntidiagonal.mem_antidiagonal]

/-- Step 1, first half: with `a² + b² = 2m` and `c² + d² = 2n`. -/
lemma split_squares (u : ℕ) : (#(Q u) : ℤ) =
    ∑ t ∈ T u, (∑ d ∈ t.1.divisors, χ d) * ∑ e ∈ t.2.divisors, χ e := by
  have maps : ∀ q ∈ Q u, ((q.1.1^2+q.1.2^2)/2, (q.2.1^2+q.2.2^2)/2) ∈ T u := by
    intro q hq
    obtain ⟨⟨a, b, c, d⟩, h⟩ := mem_Q.mp hq
    have odd (a : ℕ) (h : a % 2 = 1) : a^2 % 8 = 1 := by
      rw [Nat.pow_mod]
      have : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
      rcases this with h | h | h | h <;> rw [h]
    have := odd _ a
    have := odd _ b
    have := odd _ c
    have := odd _ d
    rw [mem_T]
    dsimp only
    omega
  rw [card_eq_sum_card_fiberwise maps, Nat.cast_sum]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨ht, h1, h2⟩ := mem_T.mp ht
  rw [← card_P h1, ← card_P h2, ← Nat.cast_mul, ← card_product]
  congr 2
  ext q
  simp only [mem_filter, mem_Q, mem_product, mem_P, Prod.ext_iff]
  constructor
  · rintro ⟨⟨⟨a, b, c, d⟩, h⟩, e, f⟩
    have := sq_mod q.1.1
    have := sq_mod q.1.2
    have := sq_mod q.2.1
    have := sq_mod q.2.2
    exact ⟨⟨a, b, by omega⟩, c, d, by omega⟩
  · rintro ⟨⟨a, b, e⟩, c, d, f⟩
    exact ⟨⟨⟨a, b, c, d⟩, by omega⟩, by omega, by omega⟩

/-- Step 1. The number is `∑ χ(d)χ(e)` over the solutions of `xd + ye = 2u`: put `m = xd` and
`n = ye`. -/
theorem linear (u : ℕ) : (#(Q u) : ℤ) = ∑ q ∈ S u, χ q.1.2 * χ q.2.2 := by
  have maps : ∀ q ∈ S u, (q.1.1*q.1.2, q.2.1*q.2.2) ∈ T u := by
    intro q hq
    obtain ⟨⟨a, b, c, d⟩, h⟩ := mem_S.mp hq
    exact mem_T.mpr ⟨h, Nat.odd_iff.mp ((Nat.odd_iff.mpr a).mul (Nat.odd_iff.mpr b)),
      Nat.odd_iff.mp ((Nat.odd_iff.mpr c).mul (Nat.odd_iff.mpr d))⟩
  rw [split_squares, ← sum_fiberwise_of_maps_to maps]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨ht, h1, h2⟩ := mem_T.mp ht
  rw [← Nat.sum_divisorsAntidiagonal' (fun _ d => χ d), ← Nat.sum_divisorsAntidiagonal'
    (fun _ d => χ d), sum_mul_sum, ← sum_product']
  refine sum_congr ?_ fun _ _ => rfl
  ext q
  simp only [mem_filter, mem_S, mem_product, Nat.mem_divisorsAntidiagonal, Prod.ext_iff]
  constructor
  · rintro ⟨⟨e, _⟩, f, _⟩
    have o1 := Nat.odd_mul.mp (e ▸ Nat.odd_iff.mpr h1)
    have o2 := Nat.odd_mul.mp (f ▸ Nat.odd_iff.mpr h2)
    simp only [Nat.odd_iff] at o1 o2
    exact ⟨⟨⟨o1.1, o1.2, o2.1, o2.2⟩, by omega⟩, e, f⟩
  · rintro ⟨_, e, f⟩
    exact ⟨⟨e, by omega⟩, f, by omega⟩

/-! ### Step 2: equal divisors -/

/-- Products of signs: `χ(d)χ(e) = (-1)^((d-e)/2)`, written for `d = e + 2k`. -/
lemma χ_mul {e : ℕ} (he : e % 2 = 1) (k : ℕ) : χ (e+2*k) * χ e = (-1)^k := by
  rcases Nat.even_or_odd k with hk | hk
  · rw [hk.neg_one_pow]
    have := Nat.even_iff.mp hk
    have h : e % 4 = 1 ∨ e % 4 = 3 := by omega
    rcases h with h | h
    · simp [χ, h, show (e+2*k) % 4 = 1 by omega]
    · simp [χ, h, show (e+2*k) % 4 = 3 by omega]
  · rw [hk.neg_one_pow]
    have := Nat.odd_iff.mp hk
    have h : e % 4 = 1 ∨ e % 4 = 3 := by omega
    rcases h with h | h
    · simp [χ, h, show (e+2*k) % 4 = 3 by omega]
    · simp [χ, h, show (e+2*k) % 4 = 1 by omega]

/-- Step 2. The solutions with `d = e` contribute `σ(u)`. -/
theorem equal {u : ℕ} (hu : u % 2 = 1) :
    ∑ q ∈ S u with q.1.2 = q.2.2, χ q.1.2 * χ q.2.2 = ((∑ d ∈ u.divisors, d : ℕ) : ℤ) := by
  have one : ∀ q ∈ {q ∈ S u | q.1.2 = q.2.2}, χ q.1.2 * χ q.2.2 = 1 := by
    intro q hq
    rw [mem_filter, mem_S] at hq
    rw [hq.2]
    simpa using χ_mul hq.1.1.2.2.2 0
  rw [sum_congr rfl one, sum_const, nsmul_one, Nat.cast_inj]
  have maps : ∀ q ∈ {q ∈ S u | q.1.2 = q.2.2}, q.1.2 ∈ u.divisors := by
    intro q hq
    rw [mem_filter, mem_S] at hq
    obtain ⟨⟨⟨a, b, c, d⟩, h⟩, e⟩ := hq
    have : q.1.2 ∣ 2*u := ⟨q.1.1+q.2.1, by rw [← h, ← e]; ring⟩
    exact Nat.mem_divisors.mpr
      ⟨(Nat.coprime_two_right.mpr (Nat.odd_iff.mpr b)).dvd_mul_left.mp this, by omega⟩
  rw [card_eq_sum_card_fiberwise maps, ← Nat.sum_div_divisors u (fun d => d)]
  refine sum_congr rfl fun d hd => ?_
  -- `x` is one of the `u/d` odd numbers below `2u/d`
  obtain ⟨⟨k, hk⟩, u0⟩ := Nat.mem_divisors.mp hd
  have dodd : d % 2 = 1 := Nat.odd_iff.mp (Nat.odd_mul.mp (hk ▸ Nat.odd_iff.mpr hu)).1
  have kd : u / d = k := by rw [hk]; exact Nat.mul_div_cancel_left _ (by omega)
  rw [kd]
  conv_rhs => rw [← card_range k]
  refine card_nbij' (fun q => q.1.1/2) (fun i => ((2*i+1, d), (2*k-2*i-1, d))) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [coe_filter, mem_filter, mem_S, Set.mem_ofPred_eq] at hq
    obtain ⟨⟨⟨⟨a, b, c, _⟩, h⟩, e⟩, f⟩ := hq
    rw [← e, f, ← add_mul, hk, show 2*(d*k) = (2*k)*d by ring] at h
    have := Nat.eq_of_mul_eq_mul_right (by omega) h
    simp only [coe_range, Set.mem_Iio]
    omega
  · intro i hi
    simp only [coe_range, Set.mem_Iio] at hi
    simp only [coe_filter, mem_filter, mem_S, Set.mem_ofPred_eq]
    refine ⟨⟨⟨⟨by omega, dodd, by omega, dodd⟩, ?_⟩, trivial⟩, trivial⟩
    rw [← add_mul, show 2*i+1+(2*k-2*i-1) = 2*k by omega, hk]
    ring
  · intro q hq
    simp only [coe_filter, mem_filter, mem_S, Set.mem_ofPred_eq] at hq
    obtain ⟨⟨⟨⟨a, b, c, _⟩, h⟩, e⟩, f⟩ := hq
    rw [← e, f, ← add_mul, hk, show 2*(d*k) = (2*k)*d by ring] at h
    have := Nat.eq_of_mul_eq_mul_right (by omega) h
    ext <;> dsimp only <;> omega
  · intro i _
    dsimp only
    omega

/-! ### Step 3: a symmetry that changes the sign -/

/-- The quadruples `(k,l,x,e)` of positive integers with `kx + le = u`, odd `x`, `e`, and
`x < 2l`. -/
def R (u : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  {q ∈ range (u+1) ×ˢ range (u+1) ×ˢ range (u+1) ×ˢ range (u+1) |
    (0 < q.1 ∧ 0 < q.2.1 ∧ q.2.2.1 % 2 = 1 ∧ q.2.2.2 % 2 = 1 ∧ q.2.2.1 < 2*q.2.1) ∧
      q.1*q.2.2.1 + q.2.1*q.2.2.2 = u}

lemma mem_R {u : ℕ} {q : ℕ × ℕ × ℕ × ℕ} : q ∈ R u ↔
    (0 < q.1 ∧ 0 < q.2.1 ∧ q.2.2.1 % 2 = 1 ∧ q.2.2.2 % 2 = 1 ∧ q.2.2.1 < 2*q.2.1) ∧
      q.1*q.2.2.1 + q.2.1*q.2.2.2 = u := by
  rw [R, mem_filter, and_iff_right_iff_imp]
  rintro ⟨⟨a, b, c, d, -⟩, h⟩
  have := Nat.le_mul_of_pos_right q.1 (show 0 < q.2.2.1 by omega)
  have := Nat.le_mul_of_pos_left q.2.2.1 a
  have := Nat.le_mul_of_pos_right q.2.1 (show 0 < q.2.2.2 by omega)
  have := Nat.le_mul_of_pos_left q.2.2.2 b
  simp only [mem_product, mem_range]
  omega

/-- The correspondence `d - e = 2k`, `x + y = 2l`. -/
lemma substitute (u : ℕ) :
    ∑ q ∈ S u with q.2.2 < q.1.2, χ q.1.2 * χ q.2.2 = ∑ q ∈ R u, (-1)^q.1 := by
  refine sum_nbij' (fun q => ((q.1.2-q.2.2)/2, (q.1.1+q.2.1)/2, q.1.1, q.2.2))
    (fun q => ((q.2.2.1, q.2.2.2+2*q.1), (2*q.2.1-q.2.2.1, q.2.2.2))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨x, d⟩, y, e⟩ hq
    simp only [mem_filter, mem_S] at hq
    obtain ⟨⟨⟨a, b, c, f⟩, h⟩, lt⟩ := hq
    obtain ⟨k, hk⟩ : ∃ k, d = e + 2*k := ⟨(d-e)/2, by omega⟩
    obtain ⟨l, hl⟩ : ∃ l, x + y = 2*l := ⟨(x+y)/2, by omega⟩
    subst hk
    simp only [mem_R, hl, show (e+2*k-e)/2 = k by omega, show 2*l/2 = l by omega]
    refine ⟨by omega, ?_⟩
    have : (x+y)*e = 2*l*e := by rw [hl]
    nlinarith
  · rintro ⟨k, l, x, e⟩ hq
    simp only [mem_R] at hq
    obtain ⟨⟨a, b, c, d, lt⟩, h⟩ := hq
    simp only [mem_filter, mem_S]
    refine ⟨⟨by omega, ?_⟩, by omega⟩
    obtain ⟨y, hy⟩ : ∃ y, 2*l = x + y := ⟨2*l-x, by omega⟩
    rw [hy, Nat.add_sub_cancel_left]
    have : 2*l*e = (x+y)*e := by rw [hy]
    nlinarith
  · rintro ⟨⟨x, d⟩, y, e⟩ hq
    simp only [mem_filter, mem_S] at hq
    simp only [Prod.mk.injEq, true_and, and_true]
    omega
  · rintro ⟨k, l, x, e⟩ hq
    simp only [mem_R] at hq
    simp only [Prod.mk.injEq, and_true]
    omega
  · rintro ⟨⟨x, d⟩, y, e⟩ hq
    simp only [mem_filter, mem_S] at hq
    have := χ_mul hq.1.1.2.2.2 ((d-e)/2)
    simp only at this ⊢
    rwa [show e + 2*((d-e)/2) = d by omega] at this

/-- With `e = 2kt + x'` and `0 < x' < 2k`, send `(k,l,x,e)` to `(l,k,x',x+2lt)`. -/
def flip (q : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (q.2.1, q.1, q.2.2.2 % (2*q.1), q.2.2.1 + 2*q.2.1*(q.2.2.2/(2*q.1)))

/-- The image is of the same kind. -/
lemma flip_mem {u : ℕ} {q : ℕ × ℕ × ℕ × ℕ} (hq : q ∈ R u) : flip q ∈ R u := by
  obtain ⟨k, l, x, e⟩ := q
  simp only [mem_R] at hq
  obtain ⟨⟨a, b, c, d, lt⟩, h⟩ := hq
  simp only [flip, mem_R]
  have div := Nat.mod_add_div e (2*k)
  have r := Nat.mod_lt e (show 0 < 2*k by omega)
  set t := e/(2*k)
  set x' := e % (2*k)
  refine ⟨⟨b, a, ?_, ?_, r⟩, ?_⟩
  · rw [mul_assoc] at div; omega
  · rw [mul_assoc]; omega
  · rw [← h, ← div]; ring

/-- Applying the map again gives the quadruple back: `x + 2lt` has the quotient `t` and the remainder
`x` on division by `2l`. -/
lemma flip_flip {u : ℕ} {q : ℕ × ℕ × ℕ × ℕ} (hq : q ∈ R u) : flip (flip q) = q := by
  obtain ⟨k, l, x, e⟩ := q
  simp only [mem_R] at hq
  obtain ⟨⟨a, b, c, d, lt⟩, h⟩ := hq
  simp only [flip, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt,
    Nat.add_mul_div_left _ _ (show 0 < 2*l by omega), Nat.div_eq_of_lt lt, zero_add,
    Nat.mod_add_div]

/-- The signs of a quadruple and its image are opposite: one of `k`, `l` is even and one is odd. -/
lemma flip_sign {u : ℕ} (hu : u % 2 = 1) {q : ℕ × ℕ × ℕ × ℕ} (hq : q ∈ R u) :
    (-1 : ℤ)^q.1 + (-1)^(flip q).1 = 0 := by
  obtain ⟨k, l, x, e⟩ := q
  simp only [mem_R] at hq
  obtain ⟨⟨a, b, c, d, lt⟩, h⟩ := hq
  simp only [flip]
  have kl : Odd (k + l) := by
    have o : Odd (k*x + l*e) := h ▸ Nat.odd_iff.mpr hu
    have p : ¬ Even x := Nat.not_even_iff.mpr c
    have r : ¬ Even e := Nat.not_even_iff.mpr d
    rw [← Nat.not_even_iff_odd, Nat.even_add] at o ⊢
    simpa [Nat.even_mul, p, r] using o
  have m : (-1:ℤ)^k * (-1)^l = -1 := by rw [← pow_add, kl.neg_one_pow]
  rcases neg_one_pow_eq_or ℤ k with g | g <;> rw [g] at m ⊢ <;> linarith

/-- Step 3. The solutions with `d > e` contribute `0`. -/
theorem greater {u : ℕ} (hu : u % 2 = 1) :
    ∑ q ∈ S u with q.2.2 < q.1.2, χ q.1.2 * χ q.2.2 = 0 := by
  rw [substitute]
  refine sum_involution (fun q _ => flip q) (fun q hq => flip_sign hu hq) (fun q hq _ e => ?_)
    (fun q hq => flip_mem hq) (fun q hq => flip_flip hq)
  have := flip_sign hu hq
  rw [e] at this
  rcases neg_one_pow_eq_or ℤ q.1 with g | g <;> rw [g] at this <;> norm_num at this

/-- Step 4, the solutions with `d < e`: exchange `(x,d)` and `(y,e)`. -/
lemma less {u : ℕ} (hu : u % 2 = 1) :
    ∑ q ∈ S u with q.1.2 < q.2.2, χ q.1.2 * χ q.2.2 = 0 := by
  rw [← greater hu]
  refine sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => mul_comm _ _)
  all_goals
    rintro ⟨⟨x, d⟩, y, e⟩ hq
    simp only [mem_filter, mem_S, Prod.swap_prod_mk] at hq ⊢
    omega

/-- Step 4. The number is `σ(u)`. -/
theorem card_Q {u : ℕ} (hu : u % 2 = 1) : #(Q u) = ∑ d ∈ u.divisors, d := by
  apply Nat.cast_injective (R := ℤ)
  rw [linear, ← sum_filter_add_sum_filter_not (S u) (fun q => q.1.2 = q.2.2), equal hu,
    ← sum_filter_add_sum_filter_not ({q ∈ S u | ¬ q.1.2 = q.2.2}) (fun q => q.2.2 < q.1.2),
    filter_filter, filter_filter]
  have a : {q ∈ S u | ¬ q.1.2 = q.2.2 ∧ q.2.2 < q.1.2} = {q ∈ S u | q.2.2 < q.1.2} :=
    filter_congr fun q _ => by omega
  have b : {q ∈ S u | ¬ q.1.2 = q.2.2 ∧ ¬ q.2.2 < q.1.2} = {q ∈ S u | q.1.2 < q.2.2} :=
    filter_congr fun q _ => by omega
  rw [a, b, greater hu, less hu, add_zero, add_zero]

/-- The quadruples of positive odd integers with `a² + b² + c² + d² = 4u`. -/
abbrev Quadruples (u : ℕ) : Type := {q : ℕ × ℕ × ℕ × ℕ //
  (Odd q.1 ∧ Odd q.2.1 ∧ Odd q.2.2.1 ∧ Odd q.2.2.2) ∧
    q.1^2 + q.2.1^2 + q.2.2.1^2 + q.2.2.2^2 = 4*u}

def bracket (u : ℕ) : Quadruples u ≃ Q u :=
  (Equiv.prodAssoc ℕ ℕ (ℕ × ℕ)).symm.subtypeEquiv fun q => by
    simp only [mem_Q, Nat.odd_iff, Equiv.prodAssoc_symm_apply, add_assoc]

/-- nt.counting-squares.four-odd.proof. For odd `u ≥ 1` the number of quadruples of positive odd
integers with `a² + b² + c² + d² = 4u` is the sum of the positive divisors of `u`. The second part is
the remark: for `u = 3` the quadruples are `(3,1,1,1)` and its orders, and `σ(3) = 4`. -/
theorem fourOdd :
    (∀ u : ℕ, Odd u → Finite (Quadruples u) ∧ Nat.card (Quadruples u) = ∑ d ∈ u.divisors, d) ∧
    ((∀ q : ℕ × ℕ × ℕ × ℕ, ((Odd q.1 ∧ Odd q.2.1 ∧ Odd q.2.2.1 ∧ Odd q.2.2.2) ∧
        q.1^2 + q.2.1^2 + q.2.2.1^2 + q.2.2.2^2 = 4*3) ↔
      q = (3,1,1,1) ∨ q = (1,3,1,1) ∨ q = (1,1,3,1) ∨ q = (1,1,1,3)) ∧
      ∑ d ∈ Nat.divisors 3, d = 4) := by
  refine ⟨fun u hu => ⟨Finite.of_equiv _ (bracket u).symm, ?_⟩, ?_, by decide⟩
  · rw [Nat.card_congr (bracket u), Nat.card_eq_fintype_card, Fintype.card_coe,
      card_Q (Nat.odd_iff.mp hu)]
  · rintro ⟨a, b, c, d⟩
    constructor
    · rintro ⟨⟨ha, hb, hc, hd⟩, h⟩
      simp only at ha hb hc hd h
      have : a ≤ 3 := by nlinarith
      have : b ≤ 3 := by nlinarith
      have : c ≤ 3 := by nlinarith
      have : d ≤ 3 := by nlinarith
      rw [Nat.odd_iff] at ha hb hc hd
      have ha : a = 1 ∨ a = 3 := by omega
      have hb : b = 1 ∨ b = 3 := by omega
      have hc : c = 1 ∨ c = 3 := by omega
      have hd : d = 1 ∨ d = 3 := by omega
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
        rcases hd with rfl | rfl <;> simp_all
    · rintro (h | h | h | h) <;> cases h <;> decide

end Arche.Lessons.Next.N5SquareSums.FourOdd
