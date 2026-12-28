import Arche.Lessons.Next.N13Machines.FracShared
import Mathlib.Tactic

/-! Small lists of fractions (logic.machines.eg-fractions and
x.logic.machines.fraction-lists.solution). -/
namespace Arche.Lessons.Next.N13Machines.FractionExamples
open Shared FracShared

/-! ### Tools -/

lemma head {C : Type*} {s : Sys C} {c d e : C} (h : s c = some d) (k : StopsAt s d e) :
    StopsAt s c e := by
  obtain ⟨t, ht, hf⟩ := k
  exact ⟨1 + t, (Steps.one h).trans ht, hf⟩

lemma stop {C : Type*} {s : Sys C} {c : C} (h : s c = none) : StopsAt s c c := ⟨0, .zero c, h⟩

lemma split {C : Type*} {s : Sys C} {t u : ℕ} {c e : C} (h : Steps s (t + u) c e) :
    ∃ d, Steps s t c d ∧ Steps s u d e := by
  induction u generalizing e with
  | zero => exact ⟨e, h, .zero e⟩
  | succ u ih =>
    cases h with
    | succ h hs => obtain ⟨d, h1, h2⟩ := ih h; exact ⟨d, h1, h2.succ hs⟩

lemma stuck {C : Type*} {s : Sys C} {u : ℕ} {d e : C} (h : Steps s u d e) (hd : s d = none) :
    e = d := by
  induction h with
  | zero => rfl
  | succ _ hs ih => rw [ih hd, hd] at hs; cases hs

/-- A run stops in at most one place. -/
lemma stopsAt_unique {C : Type*} {s : Sys C} {c d e : C} (h : StopsAt s c d)
    (k : StopsAt s c e) : d = e := by
  obtain ⟨t, h, hd⟩ := h
  obtain ⟨u, k, he⟩ := k
  rcases le_total t u with l | l <;> obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le l
  · obtain ⟨f, h1, h2⟩ := split k
    cases h.unique h1
    exact (stuck h2 hd).symm
  · obtain ⟨f, h1, h2⟩ := split h
    cases k.unique h1
    exact stuck h2 he

/-- The first fraction is used. -/
lemma use (m : ℕ) {L : List Frac} {a b n n' : ℕ} (hb : 0 < b) (h : a * n = b * m) (h' : m = n') :
    fracStep ((a, b) :: L) n = some n' := by
  subst h'
  simp [fracStep, h, Nat.mul_div_cancel_left _ hb]

/-- The first fraction cannot be used: a prime `p` of its denominator divides neither its
numerator nor the number. -/
lemma skip (p : ℕ) {L : List Frac} {a b n : ℕ} (hp : p.Prime) (hb : p ∣ b) (ha : ¬ p ∣ a)
    (hn : ¬ p ∣ n) : fracStep ((a, b) :: L) n = fracStep L n := by
  have h : ¬ b ∣ a * n := fun h => ((hp.dvd_mul.mp (hb.trans h)).elim ha hn)
  simp [fracStep, h]

lemma nothing (n : ℕ) : fracStep [] n = none := rfl

/-- Skip the first fraction, because its denominator contains the prime `p`. -/
macro "sk" p:num : tactic => `(tactic| rw [skip $p (by norm_num) (by norm_num) (by norm_num) (by
  repeat' refine (Nat.Prime.dvd_mul (by norm_num)).not.mpr (not_or.mpr ⟨?_, ?_⟩)
  all_goals first
    | (norm_num; done)
    | (intro h; have := Nat.Prime.dvd_of_dvd_pow (by norm_num) h; revert this; norm_num))])

/-! ### logic.machines.eg-fractions -/

/-- `3/2`: each step makes `2^(a-1) 3^(b+1)` from `2^a 3^b`, as long as `a > 0`. -/
lemma add_step (a b : ℕ) : fracStep [(3, 2)] (2 ^ (a + 1) * 3 ^ b) = some (2 ^ a * 3 ^ (b + 1)) :=
  use (2 ^ a * 3 ^ (b + 1)) (by norm_num) (by ring) rfl

lemma add_run (a b : ℕ) : StopsAt (fracStep [(3, 2)]) (2 ^ a * 3 ^ b) (3 ^ (a + b)) := by
  induction a generalizing b with
  | zero =>
    simp only [pow_zero, one_mul, zero_add]
    exact stop (by sk 2; rfl)
  | succ a ih =>
    refine head (add_step a b) ?_
    have := ih (b + 1)
    rwa [show a + (b + 1) = a + 1 + b by ring] at this

/-- The list `5/6, 1/2, 1/3`. -/
abbrev minList : List Frac := [(5, 6), (1, 2), (1, 3)]

lemma min_run (a b c : ℕ) :
    StopsAt (fracStep minList) (2 ^ a * 3 ^ b * 5 ^ c) (5 ^ (c + min a b)) := by
  induction a generalizing b c with
  | zero =>
    simp only [pow_zero, one_mul, Nat.zero_min, add_zero]
    induction b with
    | zero => simp only [pow_zero, one_mul]; exact stop (by sk 2; sk 2; sk 3; rfl)
    | succ b ih =>
      refine head ?_ ih
      sk 2; sk 2
      exact use (3 ^ b * 5 ^ c) (by norm_num) (by ring) rfl
  | succ a ih =>
    cases b with
    | zero =>
      have := ih 0 c
      simp only [pow_zero, mul_one, Nat.min_zero, add_zero] at this ⊢
      refine head ?_ this
      sk 3
      exact use (2 ^ a * 5 ^ c) (by norm_num) (by ring) rfl
    | succ b =>
      have := ih b (c + 1)
      rw [show c + 1 + min a b = c + min (a + 1) (b + 1) by omega] at this
      exact head (use (2 ^ a * 3 ^ b * 5 ^ (c + 1)) (by norm_num) (by ring) rfl) this

/-- The list `455/33, 11/13, 1/11, 3/7, 11/2, 1/3`. -/
abbrev mulList : List Frac := [(455, 33), (11, 13), (1, 11), (3, 7), (11, 2), (1, 3)]

/-- With the mark `11` each factor `3` is moved to `7` and gives a factor `5`; then the mark is
removed. The marks `11` and `13` take turns. -/
lemma mul_round (a b c d : ℕ) {z : ℕ}
    (h : StopsAt (fracStep mulList) (2 ^ a * 5 ^ (c + b) * 7 ^ (d + b)) z) :
    StopsAt (fracStep mulList) (11 * 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d) z := by
  induction b generalizing c d with
  | zero =>
    refine head ?_ h
    simp only [pow_zero, mul_one, add_zero]
    sk 3; sk 13
    exact use (2 ^ a * 5 ^ c * 7 ^ d) (by norm_num) (by ring) rfl
  | succ b ih =>
    refine head (use (13 * 2 ^ a * 3 ^ b * 5 ^ (c + 1) * 7 ^ (d + 1)) (by norm_num) (by ring) rfl) ?_
    refine head (d := 11 * 2 ^ a * 3 ^ b * 5 ^ (c + 1) * 7 ^ (d + 1)) ?_ ?_
    · sk 11
      exact use _ (by norm_num) (by ring) rfl
    · refine ih (c + 1) (d + 1) ?_
      rwa [show c + 1 + b = c + (b + 1) by ring, show d + 1 + b = d + (b + 1) by ring]

/-- `3/7` brings the factors `7` back to `3`. -/
lemma mul_back (a b c d : ℕ) {z : ℕ}
    (h : StopsAt (fracStep mulList) (2 ^ a * 3 ^ (b + d) * 5 ^ c) z) :
    StopsAt (fracStep mulList) (2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d) z := by
  induction d generalizing b with
  | zero => simpa using h
  | succ d ih =>
    refine head (d := 2 ^ a * 3 ^ (b + 1) * 5 ^ c * 7 ^ d) ?_ (ih (b + 1) ?_)
    · sk 11; sk 13; sk 11
      exact use _ (by norm_num) (by ring) rfl
    · rwa [show b + 1 + d = b + (d + 1) by ring]

/-- `1/3` removes the factors `3`, when there is no factor `2`. -/
lemma mul_clear (b c : ℕ) : StopsAt (fracStep mulList) (3 ^ b * 5 ^ c) (5 ^ c) := by
  induction b with
  | zero =>
    simp only [pow_zero, one_mul]
    exact stop (by sk 11; sk 13; sk 11; sk 7; sk 2; sk 3; rfl)
  | succ b ih =>
    refine head ?_ ih
    sk 11; sk 13; sk 11; sk 7; sk 2
    exact use (3 ^ b * 5 ^ c) (by norm_num) (by ring) rfl

/-- One factor `2` is used up in each round, and `b` is added to the exponent of `5`. -/
lemma mul_run (a b c : ℕ) :
    StopsAt (fracStep mulList) (2 ^ a * 3 ^ b * 5 ^ c) (5 ^ (c + a * b)) := by
  induction a generalizing c with
  | zero => simpa using mul_clear b c
  | succ a ih =>
    refine head (d := 11 * 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ 0) ?_ (mul_round a b c 0 ?_)
    · sk 11; sk 13; sk 11; sk 7
      exact use _ (by norm_num) (by ring) rfl
    · have h := mul_back a 0 (c + b) b (z := 5 ^ (c + (a + 1) * b)) (by
        have := ih (c + b)
        rw [show c + b + a * b = c + (a + 1) * b by ring] at this
        simpa using this)
      simpa using h

/-- **logic.machines.eg-fractions.** `3/2` leads from `2^a 3^b` to `3^(a+b)`; the list
`5/6, 1/2, 1/3` leads to `5^(min a b)`, with the run `72, 60, 50, 25`; the six fractions
lead to `5^(ab)`. -/
theorem examples :
    (∀ a b, fracStep [(3, 2)] (2 ^ (a + 1) * 3 ^ b) = some (2 ^ a * 3 ^ (b + 1))) ∧
    (∀ a b, StopsAt (fracStep [(3, 2)]) (2 ^ a * 3 ^ b) (3 ^ (a + b))) ∧
    (∀ a b, StopsAt (fracStep [(5, 6), (1, 2), (1, 3)]) (2 ^ a * 3 ^ b) (5 ^ min a b)) ∧
    (2 ^ 3 * 3 ^ 2 = 72 ∧ fracStep minList 72 = some 60 ∧ fracStep minList 60 = some 50 ∧
      fracStep minList 50 = some 25 ∧ fracStep minList 25 = none) ∧
    (455 = 5 * 7 * 13 ∧ 33 = 3 * 11) ∧
    ∀ a b, StopsAt (fracStep [(455, 33), (11, 13), (1, 11), (3, 7), (11, 2), (1, 3)])
      (2 ^ a * 3 ^ b) (5 ^ (a * b)) :=
  ⟨add_step, add_run, fun a b => by simpa using min_run a b 0, by decide, by decide,
    fun a b => by simpa using mul_run a b 0⟩

/-! ### x.logic.machines.fraction-lists.solution -/

/-- Steps 1 and 2 together: the first fraction `5^u/6` removes the pairs and writes `u` factors
`5` for each; then `5/2` or `5/3` turns what is left into factors `5`. -/
lemma pairs_run (u a b c : ℕ) : StopsAt (fracStep [(5 ^ u, 6), (5, 2), (5, 3)])
    (2 ^ a * 3 ^ b * 5 ^ c) (5 ^ (c + u * min a b + (max a b - min a b))) := by
  have two : ¬ 2 ∣ 5 ^ u := fun h => by
    have := Nat.prime_two.dvd_of_dvd_pow h; omega
  have three : ¬ 3 ∣ 5 ^ u := fun h => by
    have := Nat.prime_three.dvd_of_dvd_pow h; omega
  induction a generalizing b c with
  | zero =>
    simp only [pow_zero, one_mul, Nat.zero_min, Nat.zero_max, mul_zero, add_zero, Nat.sub_zero]
    induction b generalizing c with
    | zero =>
      simp only [pow_zero, one_mul, add_zero]
      refine stop ?_
      rw [skip 2 (by norm_num) (by norm_num) two fun h => ?_]
      · sk 2; sk 3; rfl
      · have := Nat.prime_two.dvd_of_dvd_pow h; omega
    | succ b ih =>
      have := ih (c + 1)
      rw [show c + 1 + b = c + (b + 1) by ring] at this
      refine head ?_ this
      have h2 : ¬ 2 ∣ 3 ^ (b + 1) * 5 ^ c := fun h => by
        rcases Nat.prime_two.dvd_mul.mp h with h | h <;>
          · have := Nat.prime_two.dvd_of_dvd_pow h; omega
      rw [skip 2 (by norm_num) (by norm_num) two h2]
      sk 2
      exact use _ (by norm_num) (by ring) rfl
  | succ a ih =>
    cases b with
    | zero =>
      have := ih 0 (c + 1)
      simp only [pow_zero, mul_one, Nat.min_zero, Nat.max_zero, mul_zero, add_zero,
        Nat.sub_zero] at this ⊢
      rw [show c + 1 + a = c + (a + 1) by ring] at this
      refine head ?_ this
      have h3 : ¬ 3 ∣ 2 ^ (a + 1) * 5 ^ c := fun h => by
        rcases Nat.prime_three.dvd_mul.mp h with h | h <;>
          · have := Nat.prime_three.dvd_of_dvd_pow h; omega
      rw [skip 3 (by norm_num) (by norm_num) three h3]
      exact use _ (by norm_num) (by ring) rfl
    | succ b =>
      have := ih b (c + u)
      rw [show c + u + u * min a b + (max a b - min a b) = c + u * min (a + 1) (b + 1) +
        (max (a + 1) (b + 1) - min (a + 1) (b + 1)) by
          rw [Nat.succ_min_succ, Nat.succ_max_succ, Nat.succ_sub_succ, Nat.mul_succ]; ring] at this
      exact head (use (2 ^ a * 3 ^ b * 5 ^ (c + u)) (by norm_num) (by ring) rfl) this

/-- Step 3, first list: `5/6` is used `a` times, and then no factor `2` is left. -/
lemma order_first (a d c : ℕ) : StopsAt (fracStep [(5, 6), (1, 2)])
    (2 ^ a * 3 ^ (d + a) * 5 ^ c) (3 ^ d * 5 ^ (c + a)) := by
  induction a generalizing c with
  | zero =>
    simp only [pow_zero, one_mul, add_zero]
    exact stop (by sk 2; sk 2; rfl)
  | succ a ih =>
    have := ih (c + 1)
    rw [show c + 1 + a = c + (a + 1) by ring] at this
    exact head (use (2 ^ a * 3 ^ (d + a) * 5 ^ (c + 1)) (by norm_num) (by ring) rfl) this

/-- Step 3, second list: `1/2` is used as long as there is a factor `2`, and then `5/6` cannot be
used either. -/
lemma order_second (a b : ℕ) : StopsAt (fracStep [(1, 2), (5, 6)]) (2 ^ a * 3 ^ b) (3 ^ b) := by
  induction a with
  | zero =>
    simp only [pow_zero, one_mul]
    exact stop (by sk 2; sk 2; rfl)
  | succ a ih => exact head (use (2 ^ a * 3 ^ b) (by norm_num) (by ring) rfl) ih

/-- **x.logic.machines.fraction-lists.solution.** From `2^a 3^b` the list `5/6, 5/2, 5/3` stops at
`5^(max a b)` and `1/6, 5/2, 5/3` at `5^|a-b|`. The list `5/6, 1/2` stops at `3^(b-a) 5^a` if
`a ≤ b`; the list `1/2, 5/6` always stops at `3^b`, so not at `3^(b-a) 5^a` if `0 < a ≤ b`. -/
theorem solution :
    (∀ a b, StopsAt (fracStep [(5, 6), (5, 2), (5, 3)]) (2 ^ a * 3 ^ b) (5 ^ max a b)) ∧
    (∀ a b : ℕ, StopsAt (fracStep [(1, 6), (5, 2), (5, 3)]) (2 ^ a * 3 ^ b)
      (5 ^ ((a : ℤ) - b).natAbs)) ∧
    (∀ a b, a ≤ b →
      StopsAt (fracStep [(5, 6), (1, 2)]) (2 ^ a * 3 ^ b) (3 ^ (b - a) * 5 ^ a)) ∧
    (∀ a b, StopsAt (fracStep [(1, 2), (5, 6)]) (2 ^ a * 3 ^ b) (3 ^ b)) ∧
    ∀ a b, 0 < a → a ≤ b →
      ¬ StopsAt (fracStep [(1, 2), (5, 6)]) (2 ^ a * 3 ^ b) (3 ^ (b - a) * 5 ^ a) := by
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b h => ?_, order_second, fun a b h0 _ h => ?_⟩
  · have := pairs_run 1 a b 0
    rw [show 0 + 1 * min a b + (max a b - min a b) = max a b by omega] at this
    simpa using this
  · have := pairs_run 0 a b 0
    rw [show 0 + 0 * min a b + (max a b - min a b) = ((a : ℤ) - b).natAbs by omega] at this
    simpa using this
  · have := order_first a (b - a) 0
    rw [Nat.sub_add_cancel h] at this
    simpa using this
  · have e := stopsAt_unique (order_second a b) h
    have : 5 ∣ 3 ^ b := e ▸ (dvd_pow_self 5 h0.ne').mul_left _
    have := Nat.prime_five.dvd_of_dvd_pow this
    omega

end Arche.Lessons.Next.N13Machines.FractionExamples
