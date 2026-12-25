import Mathlib.NumberTheory.Real.Irrational
import Arche.Lessons.First.W8Digits.Expansion

/-! # A square root of two in base seven -/

namespace Arche.Lessons.First.W8Digits.Seven

open Arche.Lessons.First.W8Digits.System Arche.Lessons.First.W8Digits.Expansion Finset

/-- Modulo `7` the squares are `0, 1, 2, 4`, and `x² ≡ 2` has the solutions `3` and `4`. -/
theorem mod_seven : (univ.image fun x : ZMod 7 => x ^ 2) = {0, 1, 2, 4} ∧
    ∀ x : ZMod 7, x ^ 2 = 2 ↔ x = 3 ∨ x = 4 := by decide

theorem int_mod_seven {r : ℤ} : r ^ 2 ≡ 2 [ZMOD 7] ↔ r ≡ 3 [ZMOD 7] ∨ r ≡ 4 [ZMOD 7] := by
  have := mod_seven.2 r
  have k : ∀ a b : ℤ, a ≡ b [ZMOD 7] ↔ (a : ZMod 7) = b := fun a b =>
    (ZMod.intCast_eq_intCast_iff a b 7).symm
  rw [k, k, k]
  exact_mod_cast this

/-- The next digit after `3`: `(3 + 7t)² ≡ 2` modulo `49` means `1 + 6t ≡ 0` modulo `7`, so `t`
is `1` modulo `7`. -/
theorem next_digit (t : ℤ) : ((3 + 7 * t) ^ 2 ≡ 2 [ZMOD 49] ↔ 1 + 6 * t ≡ 0 [ZMOD 7]) ∧
    (1 + 6 * t ≡ 0 [ZMOD 7] ↔ t ≡ 1 [ZMOD 7]) := by
  have e : (3 + 7 * t) ^ 2 = 9 + 42 * t + 49 * t ^ 2 := by ring
  constructor
  · rw [e]
    generalize t ^ 2 = u
    simp only [Int.ModEq]
    omega
  · simp only [Int.ModEq]
    omega

/-- The five numbers of the prose. -/
theorem table : (10 : ℤ) ^ 2 - 2 = 2 * 7 ^ 2 ∧ (108 : ℤ) ^ 2 - 2 = 34 * 7 ^ 3 ∧
    (2166 : ℤ) ^ 2 - 2 = 1954 * 7 ^ 4 ∧ (4567 : ℤ) ^ 2 - 2 = 1241 * 7 ^ 5 := by norm_num

/-- Why it goes on for ever: a solution modulo `7 ^ n`, `n ≥ 1`, is continued by exactly one
digit. -/
theorem continued {r : ℤ} {n : ℕ} (hn : 1 ≤ n) (h : r ^ 2 ≡ 2 [ZMOD 7 ^ n]) :
    ∃! t : ℤ, (0 ≤ t ∧ t < 7) ∧ (r + 7 ^ n * t) ^ 2 ≡ 2 [ZMOD 7 ^ (n + 1)] := by
  obtain ⟨q, hq⟩ := h.symm.dvd
  have pos : (0 : ℤ) < 7 ^ n := by positivity
  -- modulo `7 ^ (n + 1)` the square is `r² + 2 r 7 ^ n t`, so the condition is `q + 2 r t ≡ 0`
  have key : ∀ t : ℤ, (r + 7 ^ n * t) ^ 2 ≡ 2 [ZMOD 7 ^ (n + 1)] ↔ (7 : ℤ) ∣ q + 2 * r * t := by
    intro t
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have e : (r + 7 ^ (m + 1) * t) ^ 2 - 2 =
        7 ^ (m + 1) * (q + 2 * r * t) + 7 ^ (m + 1) * 7 * (7 ^ m * t ^ 2) := by
      linear_combination hq
    rw [Int.modEq_comm, Int.modEq_iff_dvd, e, pow_succ (7 : ℤ) (m + 1),
      Int.dvd_add_left (dvd_mul_right _ _), mul_dvd_mul_iff_left pos.ne']
  -- `7` does not divide `2 r`
  have hr := int_mod_seven.mp (h.of_dvd (dvd_pow_self 7 (by omega)))
  simp only [key]
  have inv : ∃ i : ℤ, 2 * r * i ≡ 1 [ZMOD 7] := by
    rcases hr with hr | hr
    · exact ⟨6, by simp only [Int.ModEq] at hr ⊢; omega⟩
    · exact ⟨1, by simp only [Int.ModEq] at hr ⊢; omega⟩
  obtain ⟨i, hi⟩ := inv
  refine ⟨(-q * i) % 7, ⟨⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩, ?_⟩,
    fun t ⟨ht, d⟩ => ?_⟩
  · refine Int.modEq_zero_iff_dvd.mp ?_
    calc q + 2 * r * (-q * i % 7) ≡ q + 2 * r * (-q * i) [ZMOD 7] :=
          ((Int.mod_modEq _ _).mul_left _).add_left _
      _ = q + -q * (2 * r * i) := by ring
      _ ≡ q + -q * 1 [ZMOD 7] := (hi.mul_left _).add_left _
      _ = 0 := by ring
  · have : t ≡ -q * i [ZMOD 7] := by
      calc t = 1 * t := by ring
        _ ≡ 2 * r * i * t [ZMOD 7] := hi.symm.mul_right _
        _ = (q + 2 * r * t) * i + -q * i := by ring
        _ ≡ 0 * i + -q * i [ZMOD 7] := ((Int.modEq_zero_iff_dvd.mpr d).mul_right _).add_right _
        _ = -q * i := by ring
    exact (Int.emod_eq_of_lt ht.1 ht.2).symm.trans this

/-- The equation `y² = c` modulo each power of seven. -/
theorem sq_iff {y : Adic 7} {c : ℤ} :
    y ^ 2 = c ↔ ∀ n, rem y n ^ 2 ≡ c [ZMOD 7 ^ n] := by
  have e : ∀ n, cls n (y ^ 2) = cls n (c : Adic 7) ↔ rem y n ^ 2 ≡ c [ZMOD 7 ^ n] := fun n => by
    rw [map_pow, map_intCast, ← cast_rem, ← Int.cast_pow]
    exact cast_eq_iff
  exact ⟨fun h n => (e n).mp (by rw [h]), fun h => ext_cls fun n => (e n).mpr (h n)⟩

/-- The digit that continues a solution is the next digit of `y`. -/
theorem rem_next {y : Adic 7} (hy : y ^ 2 = (2 : ℤ)) {n : ℕ} (hn : 1 ≤ n) {t : ℤ}
    (ht : 0 ≤ t ∧ t < 7) (h : (rem y n + 7 ^ n * t) ^ 2 ≡ 2 [ZMOD 7 ^ (n + 1)]) :
    rem y (n + 1) = rem y n + 7 ^ n * t := by
  obtain ⟨a, ha, -⟩ := Expansion.step1 y
  have e : rem y (n + 1) = rem y n + 7 ^ n * a n := by
    have := ha.succ n
    push_cast at this
    linarith
  have sq := sq_iff.mp hy (n + 1)
  rw [e] at sq
  rw [e, (continued hn (sq_iff.mp hy n)).unique ⟨by simpa using ha.1 n, sq⟩ ⟨ht, h⟩]

/-- There is a system that begins with `3`: continue digit by digit. -/
theorem existence : ∃ x : Adic 7, x ^ 2 = (2 : ℤ) ∧ rem x 1 = 3 := by
  have next : ∀ (n : ℕ) (r : {r : ℤ // r ^ 2 ≡ 2 [ZMOD 7 ^ (n + 1)]}),
      ∃ s : {r : ℤ // r ^ 2 ≡ 2 [ZMOD 7 ^ (n + 1 + 1)]}, s.1 ≡ r.1 [ZMOD 7 ^ (n + 1)] := by
    intro n r
    obtain ⟨t, ht, -⟩ := continued (by omega) r.2
    exact ⟨⟨_, ht.2⟩, (Int.modEq_iff_dvd.mpr ⟨t, by ring⟩).symm⟩
  choose f hf using next
  let s : ∀ n, {r : ℤ // r ^ 2 ≡ 2 [ZMOD 7 ^ (n + 1)]} := fun n =>
    Nat.rec ⟨3, by decide⟩ (fun n r => f n r) n
  have hs : ∀ n, (s (n + 1)).1 ≡ (s n).1 [ZMOD 7 ^ (n + 1)] := fun n => hf n (s n)
  let r : ℕ → ℤ := fun n => (s n).1
  have fit : ∀ n, r (n + 1) ≡ r n [ZMOD ((7 : ℕ) : ℤ) ^ n] := fun n =>
    (hs n).of_dvd (pow_dvd_pow 7 n.le_succ)
  have hr : ∀ n, rem (mk r fit) n ≡ r n [ZMOD 7 ^ n] := fun n =>
    cast_eq_iff.mp ((cast_rem _ n).trans (cls_mk r fit n))
  refine ⟨mk r fit, sq_iff.mpr fun n => ?_, ?_⟩
  · exact ((hr n).pow 2).trans ((s n).2.of_dvd (pow_dvd_pow 7 n.le_succ))
  · have e : rem (mk r fit) 1 ≡ 3 [ZMOD 7] := (hr 1).trans (hs 0)
    have h0 := rem_nonneg (mk r fit) 1
    have h1 := rem_lt (mk r fit) 1
    simp only [Int.ModEq] at e
    norm_num at h1
    omega

/-- The system can be continued in only one way. -/
theorem uniqueness {x y : Adic 7} (hx : x ^ 2 = (2 : ℤ)) (hy : y ^ 2 = (2 : ℤ))
    (h : rem x 1 = rem y 1) : x = y := by
  have : ∀ n, rem x (n + 1) = rem y (n + 1) := by
    intro n
    induction n with
    | zero => exact h
    | succ n ih =>
      obtain ⟨t, ⟨ht, e⟩, -⟩ := continued (Nat.le_add_left 1 n) (sq_iff.mp hx (n + 1))
      rw [rem_next hx (by omega) ht e, rem_next hy (by omega) ht (ih ▸ e), ih]
  exact ext_rem fun n => by
    cases n with
    | zero => rw [rem_zero, rem_zero]
    | succ n => exact this n

/-- The remainders of the solution that begins with `3`. -/
theorem remainders {x : Adic 7} (hx : x ^ 2 = (2 : ℤ)) (h1 : rem x 1 = 3) :
    rem x 2 = 10 ∧ rem x 3 = 108 ∧ rem x 4 = 2166 ∧ rem x 5 = 4567 := by
  have h2 : rem x 2 = 10 := by
    rw [rem_next hx (n := 1) (t := 1) (by norm_num) (by norm_num) (by rw [h1]; decide), h1]; norm_num
  have h3 : rem x 3 = 108 := by
    rw [rem_next hx (n := 2) (t := 2) (by norm_num) (by norm_num) (by rw [h2]; decide), h2]; norm_num
  have h4 : rem x 4 = 2166 := by
    rw [rem_next hx (n := 3) (t := 6) (by norm_num) (by norm_num) (by rw [h3]; decide), h3]; norm_num
  have h5 : rem x 5 = 4567 := by
    rw [rem_next hx (n := 4) (t := 1) (by norm_num) (by norm_num) (by rw [h4]; decide), h4]; norm_num
  exact ⟨h2, h3, h4, h5⟩

/-- The last five digits, from the remainders. -/
theorem last_digits {x : Adic 7} {a : ℕ → ℤ} (h : IsExpansion x a) :
    rem x 1 = a 0 ∧ rem x 2 - rem x 1 = a 1 * 7 ∧ rem x 3 - rem x 2 = a 2 * 49 ∧
      rem x 4 - rem x 3 = a 3 * 343 ∧ rem x 5 - rem x 4 = a 4 * 2401 := by
  have h0 := h.succ 0
  have h1 := h.succ 1
  have h2 := h.succ 2
  have h3 := h.succ 3
  have h4 := h.succ 4
  norm_num at h0 h1 h2 h3 h4
  exact ⟨h0, h1, h2, h3, h4⟩

/-- No integer and no fraction has the square `2`. -/
theorem no_fraction {a b : ℤ} (hb : b ≠ 0) : a ^ 2 ≠ 2 * b ^ 2 := by
  intro h
  refine (irrational_iff_ne_rational _).mp irrational_sqrt_two |a| |b| (abs_ne_zero.mpr hb) ?_
  have hb' : (0 : ℝ) < |(b : ℝ)| := abs_pos.mpr (by exact_mod_cast hb)
  push_cast
  rw [eq_div_iff hb'.ne', ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by norm_num)]
  congr 1
  exact_mod_cast h.symm

/-- Certifies `nt.digits.eg-seven`, together with `mod_seven`, `next_digit`, `table` and
`continued`. There is exactly one `7`-adic integer `x` with `x² = 2` and last digit `3`; its
remainders and digits are those of the prose; the only other solution is `-x`, with the last digits
`50454`; `x` is not a fraction; and no `7`-adic integer has the square `3`. -/
theorem seven :
    (∃! x : Adic 7, x ^ 2 = 2 ∧ rem x 1 = 3) ∧
    (∀ x : Adic 7, x ^ 2 = 2 → rem x 1 = 3 →
      (rem x 2 = 10 ∧ rem x 3 = 108 ∧ rem x 4 = 2166 ∧ rem x 5 = 4567) ∧
      (∀ a, IsExpansion x a → a 4 = 1 ∧ a 3 = 6 ∧ a 2 = 2 ∧ a 1 = 1 ∧ a 0 = 3) ∧
      (∀ a, IsExpansion (-x) a → a 4 = 5 ∧ a 3 = 0 ∧ a 2 = 4 ∧ a 1 = 5 ∧ a 0 = 4) ∧
      (-x ≠ x ∧ ∀ y : Adic 7, y ^ 2 = 2 ↔ y = x ∨ y = -x) ∧
      (∀ a b : ℤ, b ≠ 0 → (b : Adic 7) * x ≠ a)) ∧
    (∀ a b : ℤ, b ≠ 0 → ((a : ℚ) / b) ^ 2 ≠ 2) ∧
    ¬ ∃ y : Adic 7, y ^ 2 = 3 := by
  have c2 : (2 : Adic 7) = ((2 : ℤ) : Adic 7) := by norm_num
  have c3 : (3 : Adic 7) = ((3 : ℤ) : Adic 7) := by norm_num
  have neg : ∀ (x : Adic 7) (n : ℕ), rem (-x) n = (-rem x n) % 7 ^ n := fun x n => by
    exact_mod_cast rem_eq_emod (x := -x) (r := -rem x n) (by simp)
  rw [c2, c3]
  refine ⟨?_, fun x hx h1 => ?_, fun a b hb h => ?_, ?_⟩
  · obtain ⟨x, hx, h1⟩ := existence
    exact ⟨x, ⟨hx, h1⟩, fun y hy => uniqueness hy.1 hx (hy.2.trans h1.symm)⟩
  · obtain ⟨h2, h3, h4, h5⟩ := remainders hx h1
    have n1 : rem (-x) 1 = 4 := by rw [neg, h1]; norm_num
    refine ⟨⟨h2, h3, h4, h5⟩, fun a ha => ?_, fun a ha => ?_, ⟨fun e => ?_, fun y => ⟨fun hy => ?_, ?_⟩⟩,
      fun a b hb h => ?_⟩
    · have := last_digits ha
      omega
    · have := last_digits ha
      rw [neg x 2, neg x 3, neg x 4, neg x 5, n1, h2, h3, h4, h5] at this
      norm_num at this
      omega
    · rw [e, h1] at n1
      norm_num at n1
    · -- the last digit of a solution is `3` or `4`
      have q := int_mod_seven.mp (by simpa using sq_iff.mp hy 1)
      have b0 := rem_nonneg y 1
      have b1 := rem_lt y 1
      norm_num at b1
      simp only [Int.ModEq] at q
      rcases (by omega : rem y 1 = 3 ∨ rem y 1 = 4) with q | q
      · exact Or.inl (uniqueness hy hx (q.trans h1.symm))
      · exact Or.inr (uniqueness hy (by rw [neg_sq, hx]) (q.trans n1.symm))
    · rintro (rfl | rfl)
      · exact hx
      · rw [neg_sq, hx]
    · -- `a² = 2 b²` in the ring, so also for the integers
      refine no_fraction (a := a) hb (integers (g := 7) ?_)
      change ((a ^ 2 : ℤ) : Adic 7) = ((2 * b ^ 2 : ℤ) : Adic 7)
      push_cast at hx ⊢
      rw [← h, mul_pow, hx, mul_comm]
  · have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hb')] at h
    exact no_fraction hb (by exact_mod_cast h)
  · -- `3` is not a square modulo `7`
    rintro ⟨y, hy⟩
    have q : rem y 1 ^ 2 ≡ 3 [ZMOD 7] := by simpa using sq_iff.mp hy 1
    have no : ∀ z : ZMod 7, z ^ 2 ≠ 3 := by decide
    refine no (rem y 1 : ℤ) ?_
    exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ 7).mpr q

end Arche.Lessons.First.W8Digits.Seven
