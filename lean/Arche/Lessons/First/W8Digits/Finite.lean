import Arche.Lessons.First.W8Division.Euclid
import Mathlib.NumberTheory.Real.Irrational

/-!
Finite continued fractions, for the atoms `nt.digits.finite` and `nt.digits.euclid.proof`.

The digits `a₀; a₁, …, aₙ` are a first digit and the list of the others. `seg s i m` is the fraction
with the digits `s i; s (i+1), …, s (i+m)` of a sequence `s`.
-/

namespace Arche.Lessons.First.W8Digits.Finite

open Arche.Lessons.First.W8Division.Euclid

noncomputable section

/-- The finite continued fraction `[a; l]`, by the recursion of the definition. -/
def cf : ℝ → List ℝ → ℝ
  | a, [] => a
  | a, b :: l => a + 1 / cf b l

/-- The value for integer digits. -/
def value (a : ℤ) (l : List ℤ) : ℝ := cf a (l.map (↑))

/-- All digits after the first are at least `1`. -/
def Allowed (l : List ℤ) : Prop := ∀ d ∈ l, 1 ≤ d

@[simp] lemma value_nil (a : ℤ) : value a [] = a := rfl

lemma value_cons (a b : ℤ) (l : List ℤ) : value a (b :: l) = a + 1 / value b l := rfl

/-- If all digits are positive, the value is positive. -/
theorem cf_pos {a : ℝ} (ha : 0 < a) {l : List ℝ} (hl : ∀ d ∈ l, 0 < d) : 0 < cf a l := by
  induction l generalizing a with
  | nil => exact ha
  | cons b l ih =>
    have := ih (hl b (by simp)) fun d hd => hl d (by simp [hd])
    rw [cf]
    positivity

lemma value_pos {a : ℤ} (ha : 1 ≤ a) {l : List ℤ} (hl : Allowed l) : 0 < value a l := by
  refine cf_pos (by exact_mod_cast ha) fun d hd => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
  exact_mod_cast hl e he

/-- Sums and inverses of rational numbers are rational. -/
lemma value_rational (a : ℤ) (l : List ℤ) : ∃ x : ℚ, value a l = x := by
  induction l generalizing a with
  | nil => exact ⟨a, by simp⟩
  | cons b l ih =>
    obtain ⟨x, hx⟩ := ih b
    exact ⟨a + 1 / x, by rw [value_cons, hx]; push_cast; rfl⟩

/-- nt.digits.finite. The two rules, the divisor that is positive, the fraction for `n = 3`, the
rational value for integer digits, and the examples. -/
theorem finite :
    (∀ a : ℝ, cf a [] = a) ∧
    (∀ (a b : ℝ) (l : List ℝ), 0 < b → (∀ d ∈ l, 0 < d) →
      cf a (b :: l) = a + 1 / cf b l ∧ 0 < cf b l) ∧
    (∀ a b c d : ℝ, cf a [b, c, d] = a + 1 / (b + 1 / (c + 1 / d))) ∧
    (∀ (a : ℤ) (l : List ℤ), Allowed l → ∃ x : ℚ, value a l = x) ∧
    (value 2 [3, 7] = 2 + 1 / (3 + 1 / 7) ∧ value 2 [3, 7] = 2 + 7 / 22 ∧
      value 2 [3, 7] = 51 / 22 ∧ value 2 [3, 6, 1] = 51 / 22) ∧
    ((-1 / 3 : ℝ) = -1 + 2 / 3 ∧ value (-1) [1, 2] = -1 / 3) := by
  refine ⟨fun _ => rfl, fun a b l hb hl => ⟨rfl, cf_pos hb hl⟩, fun _ _ _ _ => rfl,
    fun a l _ => value_rational a l, ?_, ?_⟩ <;> norm_num [value, cf]

/-! ### The digits of a rational number -/

/-- The digits `s i; s (i+1), …, s (i+m)`. -/
def tail (s : ℕ → ℤ) (i m : ℕ) : List ℤ := (List.range' (i + 1) m).map s

/-- `[s i; s (i+1), …, s (i+m)]`. -/
def seg (s : ℕ → ℤ) (i m : ℕ) : ℝ := value (s i) (tail s i m)

lemma tail_succ (s : ℕ → ℤ) (i m : ℕ) : tail s i (m + 1) = s (i + 1) :: tail s (i + 1) m := rfl

lemma seg_zero (s : ℕ → ℤ) (i : ℕ) : seg s i 0 = s i := rfl

lemma seg_succ (s : ℕ → ℤ) (i m : ℕ) : seg s i (m + 1) = s i + 1 / seg s (i + 1) m := rfl

lemma mem_tail {s : ℕ → ℤ} {i m : ℕ} {d : ℤ} (h : d ∈ tail s i m) :
    ∃ j, i < j ∧ j ≤ i + m ∧ s j = d := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
  rw [List.mem_range'_1] at hj
  exact ⟨j, by omega, by omega, rfl⟩

section Step1
variable {a b : ℤ} {c r : ℕ → ℤ} {N : ℕ} (hb : 1 ≤ b) (h : Run a b c r) (hN : FirstZero r N)
include h hN

lemma division {i : ℕ} (hi : i < N) :
    r i = c (i + 1) * r (i + 1) + r (i + 2) ∧ 0 ≤ r (i + 2) ∧ r (i + 2) < r (i + 1) :=
  h.step i fun j hj => hN.2 j (by omega)

include hb

lemma rem_pos {i : ℕ} (hi : i < N) : 0 < r (i + 1) := by
  rcases i with _ | i
  · rw [zero_add, h.one]; omega
  · exact lt_of_le_of_ne (division h hN (by omega)).2.1 (hN.2 _ hi).symm

/-- Step 1: `c i ≥ 1` for `i ≥ 2`. -/
lemma quotient_pos {i : ℕ} (hi : i + 1 < N) : 1 ≤ c (i + 2) := by
  obtain ⟨e, -, hr⟩ := division h hN hi
  have lt := (division h hN (show i < N by omega)).2.2
  have p := rem_pos hb h hN hi
  by_contra hc
  have : c (i + 2) * r (i + 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) p.le
  change r (i + 1) = c (i + 2) * r (i + 2) + r (i + 3) at e
  change r (i + 3) < r (i + 2) at hr
  omega

/-- Step 1: if `N ≥ 2`, then `c N ≥ 2`, as the last division is `r (N-1) = c N * r N`. -/
lemma last_quotient {i : ℕ} (hi : i + 2 = N) : 2 ≤ c N := by
  subst hi
  have e := (division h hN (show i + 1 < i + 2 by omega)).1
  have lt := (division h hN (show i < i + 2 by omega)).2.2
  have p := rem_pos hb h hN (show i + 1 < i + 2 by omega)
  have z : r (i + 3) = 0 := hN.1
  change r (i + 1) = c (i + 2) * r (i + 2) + r (i + 3) at e
  have := quotient_pos hb h hN (show i + 1 < i + 2 by omega)
  by_contra hc
  rw [show c (i + 2) = 1 by omega, z] at e
  omega

/-- Step 1: going back from the last division, `r (i-1) / r i = [c i; c (i+1), …, c N]`. -/
lemma quotient_value (m : ℕ) : ∀ i, i + m + 1 = N → (r i / r (i + 1) : ℝ) = seg c (i + 1) m := by
  induction m with
  | zero =>
    intro i hi
    have e := (division h hN (show i < N by omega)).1
    have p : (0 : ℝ) < r (i + 1) := by exact_mod_cast rem_pos hb h hN (show i < N by omega)
    have z : r (i + 2) = 0 := by have := hN.1; rwa [← hi] at this
    rw [seg_zero, e, z]
    push_cast
    field_simp
    ring
  | succ m ih =>
    intro i hi
    have e := (division h hN (show i < N by omega)).1
    have p : (0 : ℝ) < r (i + 1) := by exact_mod_cast rem_pos hb h hN (show i < N by omega)
    have p' : (0 : ℝ) < r (i + 2) := by
      exact_mod_cast rem_pos hb h hN (show i + 1 < N by omega)
    rw [seg_succ, ← ih (i + 1) (by omega), e]
    push_cast
    field_simp

/-- Step 1, which is part (a). -/
theorem quotients (h1 : 1 ≤ N) : (a / b : ℝ) = value (c 1) (tail c 1 (N - 1)) ∧
    (∀ i, 2 ≤ i → i ≤ N → 1 ≤ c i) ∧ (2 ≤ N → 2 ≤ c N) := by
  refine ⟨?_, fun i h2 hi => ?_, fun h2 => last_quotient hb h hN (i := N - 2) (by omega)⟩
  · have := quotient_value hb h hN (N - 1) 0 (by omega)
    rwa [h.zero, zero_add, h.one] at this
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h2
    exact quotient_pos hb h hN (by omega)

end Step1

/-- The last digit `d` is replaced by the two digits `d - 1` and `1`. -/
def other : ℤ → List ℤ → ℤ × List ℤ
  | a, [] => (a - 1, [1])
  | a, d :: l => (a, (other d l).1 :: (other d l).2)

/-- `other` does what it says to the list of all digits. -/
lemma other_digits (a : ℤ) (l : List ℤ) : (other a l).1 :: (other a l).2 =
    (a :: l).dropLast ++ [(a :: l).getLast (by simp) - 1, 1] := by
  induction l generalizing a with
  | nil => rfl
  | cons d l ih =>
    change a :: ((other d l).1 :: (other d l).2) = _
    rw [ih d]
    simp

/-- *Reduced*: there is one digit only, or the last one is at least `2`. -/
def Reduced (l : List ℤ) : Prop := ∀ h : l ≠ [], 2 ≤ l.getLast h

lemma Reduced.tail {d : ℤ} {l : List ℤ} (h : Reduced (d :: l)) : Reduced l := fun hl => by
  have := h (by simp)
  rwa [List.getLast_cons hl] at this

lemma Allowed.tail {d : ℤ} {l : List ℤ} (h : Allowed (d :: l)) : Allowed l :=
  fun e he => h e (by simp [he])

/-- Step 2: the other fraction has the same value. -/
lemma other_value (a : ℤ) (l : List ℤ) : value (other a l).1 (other a l).2 = value a l := by
  induction l generalizing a with
  | nil => simp [other, value_cons]
  | cons d l ih => simp only [other, value_cons, ih]

/-- Step 2: its digits are allowed. -/
lemma other_allowed (a : ℤ) {l : List ℤ} (hl : Allowed l) (hr : Reduced l) :
    Allowed (other a l).2 := by
  induction l generalizing a with
  | nil => simp [other, Allowed]
  | cons d l ih =>
    have d1 := hl d (by simp)
    intro e he
    simp only [other, List.mem_cons] at he
    rcases he with rfl | he
    · rcases l with _ | ⟨f, l⟩
      · have : 2 ≤ d := hr (by simp)
        simp only [other]; omega
      · exact d1
    · exact ih d hl.tail hr.tail e he

/-- Step 2: it is another continued fraction, with one digit more. -/
lemma other_length (a : ℤ) (l : List ℤ) : (other a l).2.length = l.length + 1 := by
  induction l generalizing a with
  | nil => rfl
  | cons d l ih => simp [other, ih]

/-- Step 3: what remains after the first digit is larger than `1`. -/
lemma one_lt {d : ℤ} {l : List ℤ} (hl : Allowed (d :: l)) (hr : Reduced (d :: l)) :
    1 < value d l := by
  have d1 : (1 : ℝ) ≤ d := by exact_mod_cast hl d (by simp)
  rcases l with _ | ⟨e, l⟩
  · have : 2 ≤ d := hr (by simp)
    rw [value_nil]; exact_mod_cast (by omega : 1 < d)
  · have := value_pos (hl e (by simp)) hl.tail.tail
    rw [value_cons]
    have : 0 < 1 / value e l := one_div_pos.mpr this
    linarith

/-- Step 3: then the value is not an integer, and the first digit is its integer part. -/
lemma first_floor {a d : ℤ} {l : List ℤ} (hl : Allowed (d :: l)) (hr : Reduced (d :: l)) :
    (a : ℝ) < value a (d :: l) ∧ ⌊value a (d :: l)⌋ = a := by
  have y := one_lt hl hr
  have y0 : 0 < 1 / value d l := one_div_pos.mpr (by linarith)
  have y1 : 1 / value d l < 1 := (div_lt_one (by linarith)).mpr y
  rw [value_cons]
  exact ⟨by linarith, Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩⟩

/-- Step 3: two reduced continued fractions with the same value have the same digits. -/
theorem reduced_unique {a b : ℤ} {l m : List ℤ} (hl : Allowed l) (hm : Allowed m)
    (rl : Reduced l) (rm : Reduced m) (h : value a l = value b m) : a = b ∧ l = m := by
  induction l generalizing a b m with
  | nil =>
    rcases m with _ | ⟨e, m⟩
    · rw [value_nil, value_nil] at h; exact ⟨by exact_mod_cast h, rfl⟩
    · obtain ⟨lt, fl⟩ := first_floor (a := b) hm rm
      rw [← h, value_nil, Int.floor_intCast] at fl
      rw [← h, value_nil, fl] at lt
      exact absurd lt (lt_irrefl _)
  | cons d l ih =>
    obtain ⟨lt, fl⟩ := first_floor (a := a) hl rl
    rcases m with _ | ⟨e, m⟩
    · rw [h, value_nil, Int.floor_intCast] at fl
      rw [h, value_nil, fl] at lt
      exact absurd lt (lt_irrefl _)
    · have ab : a = b := by rw [← fl, h]; exact (first_floor hm rm).2
      subst ab
      rw [value_cons, value_cons, add_right_inj, one_div, one_div, inv_inj] at h
      obtain ⟨rfl, rfl⟩ := ih hl.tail hm.tail rl.tail rm.tail h
      exact ⟨rfl, rfl⟩

/-- Step 4: a continued fraction that is not reduced ends in `1`. Adding this `1` to the digit
before gives a reduced one with the same value, from which it arises as in Step 2. -/
lemma merge {a : ℤ} {l : List ℤ} (hl : Allowed l) (hr : ¬Reduced l) :
    ∃ (a' : ℤ) (l' : List ℤ), Allowed l' ∧ Reduced l' ∧ a ≤ a' ∧ other a' l' = (a, l) := by
  induction l generalizing a with
  | nil => exact absurd (fun h => absurd rfl h) hr
  | cons d l ih =>
    have d1 := hl d (by simp)
    rcases l with _ | ⟨e, l⟩
    · have : d = 1 := by
        by_contra hd
        exact hr fun _ => by simp only [List.getLast_singleton]; omega
      subst this
      exact ⟨a + 1, [], by simp [Allowed], fun h => absurd rfl h, by omega, by simp [other]⟩
    · have hr' : ¬Reduced (e :: l) := fun h' => hr fun _ => by
        rw [List.getLast_cons (by simp)]; exact h' _
      obtain ⟨d', l', al, rl, le, eq⟩ := ih (a := d) hl.tail hr'
      refine ⟨a, d' :: l', ?_, ?_, le_rfl, by simp [other, eq]⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · exact al x hx
      · intro _
        rcases l' with _ | ⟨f, l'⟩
        · -- then `d` was raised to `d + 1`
          have : d' - 1 = d := congrArg Prod.fst eq
          simp only [List.getLast_singleton]; omega
        · rw [List.getLast_cons (by simp)]; exact rl _

/-- The digits from (a) are allowed and reduced. -/
lemma run_reduced {a b : ℤ} {c r : ℕ → ℤ} {N : ℕ} (hb : 1 ≤ b) (h : Run a b c r)
    (hN : FirstZero r N) (h1 : 1 ≤ N) :
    Allowed (tail c 1 (N - 1)) ∧ Reduced (tail c 1 (N - 1)) := by
  obtain ⟨-, H, L⟩ := quotients hb h hN h1
  constructor
  · intro d hd
    obtain ⟨j, j1, j2, rfl⟩ := mem_tail hd
    exact H j (by omega) (by omega)
  · intro ne
    have h2 : 2 ≤ N := by
      by_contra hc
      exact ne (by rw [show N - 1 = 0 by omega]; rfl)
    have : (tail c 1 (N - 1)).getLast ne = c N := by
      simp only [tail, List.getLast_map, List.getLast_range']
      congr 1; omega
    rw [this]; exact L h2

/-- Step 4: there are exactly the two ways. -/
theorem two_ways {a b : ℤ} {c r : ℕ → ℤ} {N : ℕ} (hb : 1 ≤ b) (h : Run a b c r)
    (hN : FirstZero r N) (h1 : 1 ≤ N) :
    {D : ℤ × List ℤ | Allowed D.2 ∧ value D.1 D.2 = a / b} =
      {(c 1, tail c 1 (N - 1)), other (c 1) (tail c 1 (N - 1))} := by
  obtain ⟨al, rd⟩ := run_reduced hb h hN h1
  have v := (quotients hb h hN h1).1
  ext ⟨e, l⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hl, hv⟩
    by_cases hr : Reduced l
    · obtain ⟨rfl, rfl⟩ := reduced_unique hl al hr rd (hv.trans v)
      exact Or.inl rfl
    · obtain ⟨e', l', al', rd', -, eq⟩ := merge (a := e) hl hr
      have v' : value e' l' = value e l := by rw [← other_value e' l', eq]
      obtain ⟨rfl, rfl⟩ := reduced_unique al' al rd' rd (v'.trans (hv.trans v))
      exact Or.inr eq.symm
  · rintro (H | H)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj H
      exact ⟨al, v.symm⟩
    · have A := other_allowed (c 1) al rd
      have V := other_value (c 1) (tail c 1 (N - 1))
      rw [← H] at A V
      exact ⟨A, V.trans v.symm⟩

/-- nt.digits.euclid.proof. (a) For every run of Euclid's algorithm with the quotients `c 1, …, c N`.
(b) Every rational number has exactly two continued fractions with allowed digits; for `a / b` they
are the one from (a) and the one with `c N` replaced by `c N - 1` and `1`. (c) Irrational numbers.
Last, the two for an integer. -/
theorem euclid :
    (∀ (a b : ℤ) (c r : ℕ → ℤ) (N : ℕ), 1 ≤ b → Run a b c r → FirstZero r N → 1 ≤ N →
      ((a / b : ℝ) = value (c 1) (tail c 1 (N - 1)) ∧
        (∀ i, 2 ≤ i → i ≤ N → 1 ≤ c i) ∧ (2 ≤ N → 2 ≤ c N)) ∧
      ({D : ℤ × List ℤ | Allowed D.2 ∧ value D.1 D.2 = a / b} =
        {(c 1, tail c 1 (N - 1)), other (c 1) (tail c 1 (N - 1))})) ∧
    (∀ (a : ℤ) (l : List ℤ), (other a l).1 :: (other a l).2 =
      (a :: l).dropLast ++ [(a :: l).getLast (by simp) - 1, 1]) ∧
    (∀ x : ℚ, (∃ (a b : ℤ) (c r : ℕ → ℤ) (N : ℕ),
        1 ≤ b ∧ x = a / b ∧ Run a b c r ∧ FirstZero r N ∧ 1 ≤ N) ∧
      {D : ℤ × List ℤ | Allowed D.2 ∧ value D.1 D.2 = x}.ncard = 2) ∧
    (∀ x : ℝ, Irrational x → ∀ (a : ℤ) (l : List ℤ), value a l ≠ x) ∧
    (∀ c : ℤ, {D : ℤ × List ℤ | Allowed D.2 ∧ value D.1 D.2 = c} = {(c, []), (c - 1, [1])}) := by
  refine ⟨fun a b c r N hb h hN h1 => ⟨quotients hb h hN h1, two_ways hb h hN h1⟩, other_digits,
    fun x => ?_, fun x hx a l e => ?_, fun c => ?_⟩
  · have hb : 1 ≤ (x.den : ℤ) := by exact_mod_cast x.den_pos
    have e : x = (x.num : ℚ) / ((x.den : ℤ) : ℚ) := by exact_mod_cast (Rat.num_div_den x).symm
    obtain ⟨c, r, h⟩ := exists_run (a := x.num) hb
    obtain ⟨N, h1, -, hN⟩ := run_ends hb h
    refine ⟨⟨x.num, x.den, c, r, N, hb, e, h, hN, h1⟩, ?_⟩
    have e' : (x : ℝ) = (x.num : ℝ) / ((x.den : ℤ) : ℝ) := by exact_mod_cast congrArg (Rat.cast : ℚ → ℝ) e
    rw [e', two_ways hb h hN h1]
    refine Set.ncard_pair fun E => ?_
    have := congrArg (fun D : ℤ × List ℤ => D.2.length) E
    simp only [other_length] at this
    omega
  · obtain ⟨y, hy⟩ := value_rational a l
    exact hx ⟨y, by rw [← hy, e]⟩
  · obtain ⟨q, r, h⟩ := exists_run (a := c) (b := 1) le_rfl
    obtain ⟨N, h1, h2, hN⟩ := run_ends le_rfl h
    obtain rfl : N = 1 := by omega
    have E := two_ways le_rfl h hN le_rfl
    have q1 : q 1 = c := by
      have := (quotients le_rfl h hN le_rfl).1
      simp only [Nat.sub_self, tail, List.range'_zero, List.map_nil, value_nil] at this
      push_cast at this
      rw [div_one] at this
      exact_mod_cast this.symm
    simpa [tail, other, q1] using E

end
end Arche.Lessons.First.W8Digits.Finite
