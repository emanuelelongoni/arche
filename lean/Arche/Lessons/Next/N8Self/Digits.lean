import Mathlib.Analysis.Real.OfDigits
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

/-! A row that is the changed diagonal of a table of digits, and the diagonal of the rationals. -/

namespace Arche.Lessons.Next.N8Self.Digits

/-! ### Parts (a) and (b) -/

/-- `r` is a table of digits, and in the row `t₀` stands under each column the last digit of
`a * x + b`, where `x` is the digit of the diagonal in that column. -/
def IsRow {T : Type} (r : T → T → Fin 10) (t₀ : T) (a b : ℕ) : Prop :=
  ∀ t, (r t₀ t : ℕ) = (a * (r t t : ℕ) + b) % 10

/-- The digits that can stand at the crossing of such a row with the diagonal. -/
def Crossing (a b : ℕ) : Set (Fin 10) :=
  {x | ∃ (T : Type) (r : T → T → Fin 10) (t₀ : T), IsRow r t₀ a b ∧ r t₀ t₀ = x}

/-- Step 1. The equation `(a - 1) x ≡ -b` modulo `10`. -/
def Solves (a b : ℕ) (x : ℤ) : Prop := (10 : ℤ) ∣ ((a : ℤ) - 1) * x + b

/-- Step 1. The digits at the crossing are exactly the solutions: a solution `x` belongs to the
table with all entries `x`. -/
theorem crossing_iff (a b : ℕ) (x : Fin 10) : x ∈ Crossing a b ↔ Solves a b (x : ℕ) := by
  have key : (x : ℕ) = (a * (x : ℕ) + b) % 10 ↔ Solves a b (x : ℕ) := by
    have hx := x.isLt
    have e : ((a : ℤ) - 1) * ((x : ℕ) : ℤ) + b = ((a * (x : ℕ) + b : ℕ) : ℤ) - ((x : ℕ) : ℤ) := by
      push_cast; ring
    unfold Solves
    rw [e]
    generalize a * (x : ℕ) + b = n
    omega
  rw [← key]
  constructor
  · rintro ⟨T, r, t₀, h, rfl⟩
    exact h t₀
  · intro h
    exact ⟨Unit, fun _ _ => x, (), fun _ => h, rfl⟩

/-- Every whole number has the same remainder modulo `10` as a digit. -/
theorem exists_digit (z : ℤ) : ∃ x : Fin 10, (10 : ℤ) ∣ z - ((x : ℕ) : ℤ) :=
  ⟨⟨(z % 10).toNat, by omega⟩, by dsimp only; omega⟩

theorem solves_congr {a b : ℕ} {x y : ℤ} (h : (10 : ℤ) ∣ x - y) (hx : Solves a b x) :
    Solves a b y := by
  have := dvd_sub hx (h.mul_left ((a : ℤ) - 1))
  unfold Solves
  convert this using 1; ring

/-- Step 3. The multiples of `a - 1` are, modulo `10`, the multiples of the greatest common
divisor `d`. So there is a solution exactly if `d` divides `b`. -/
theorem solvable_iff (a b : ℕ) :
    (∃ x : Fin 10, Solves a b (x : ℕ)) ↔ (Int.gcd ((a : ℤ) - 1) 10 : ℤ) ∣ b := by
  constructor
  · rintro ⟨x, hx⟩
    have h1 : (Int.gcd ((a : ℤ) - 1) 10 : ℤ) ∣ ((a : ℤ) - 1) * ((x : ℕ) : ℤ) :=
      (Int.gcd_dvd_left _ _).mul_right _
    exact (dvd_add_right h1).mp ((Int.gcd_dvd_right _ _).trans hx)
  · rintro ⟨q, hq⟩
    -- Bézout: `d = (a - 1) u + 10 v`, so `x = -u q` is a solution.
    have bez := Int.gcd_eq_gcd_ab ((a : ℤ) - 1) 10
    obtain ⟨x, hx⟩ := exists_digit (-(Int.gcdA ((a : ℤ) - 1) 10 * q))
    refine ⟨x, solves_congr hx ⟨Int.gcdB ((a : ℤ) - 1) 10 * q, ?_⟩⟩
    rw [hq, bez]; ring

/-- Step 2. If `a - 1` and `10` have no common prime factor, two solutions are equal: their
difference `y` satisfies `(a - 1) y ≡ 0`. -/
theorem unique_of_coprime {a b : ℕ} (h : Int.gcd ((a : ℤ) - 1) 10 = 1) {x x' : Fin 10}
    (hx : Solves a b (x : ℕ)) (hx' : Solves a b (x' : ℕ)) : x = x' := by
  have hy : (10 : ℤ) ∣ ((a : ℤ) - 1) * (((x : ℕ) : ℤ) - ((x' : ℕ) : ℤ)) := by
    have := dvd_sub hx hx'
    convert this using 1; ring
  have := Int.dvd_of_dvd_mul_right_of_gcd_one hy (by rw [Int.gcd_comm]; exact h)
  apply Fin.ext
  omega

/-- Step 2. If they have a common factor, then `y = 10 / d` leads from each solution to another. -/
theorem coprime_of_unique {a b : ℕ} {x : Fin 10} (hx : Solves a b (x : ℕ))
    (uni : ∀ x' : Fin 10, Solves a b (x' : ℕ) → x' = x) : Int.gcd ((a : ℤ) - 1) 10 = 1 := by
  obtain ⟨p, hp⟩ := Int.gcd_dvd_left ((a : ℤ) - 1) 10
  obtain ⟨y, hy⟩ := Int.gcd_dvd_right ((a : ℤ) - 1) 10
  set d : ℤ := (Int.gcd ((a : ℤ) - 1) 10 : ℤ) with hd
  have zero : (10 : ℤ) ∣ ((a : ℤ) - 1) * y := ⟨p, by rw [hp]; linear_combination (-p) * hy⟩
  have next : Solves a b (((x : ℕ) : ℤ) + y) := by
    have := dvd_add hx zero
    unfold Solves
    convert this using 1; ring
  obtain ⟨x', hx'⟩ := exists_digit (((x : ℕ) : ℤ) + y)
  have e := uni x' (solves_congr hx' next)
  subst e
  have hy10 : (10 : ℤ) ∣ y := by simpa using hx'
  obtain ⟨z, hz⟩ := hy10
  have one : d * z = 1 := by rw [hz] at hy; linarith
  have d1 : d = 1 := Int.eq_one_of_mul_eq_one_right (by positivity) one
  exact Int.natCast_inj.mp (hd.symm.trans d1)

/-! ### Part (c) -/

/-- The change: write `2` for the digit `1`, and `1` for every other digit. -/
def change (x : Fin 10) : Fin 10 := if x = 1 then 2 else 1

theorem change_ne (x : Fin 10) : change x ≠ x := by
  unfold change; split
  · rename_i h; rw [h]; decide
  · rename_i h; exact Ne.symm h

/-- The first digit and the rest. -/
theorem first_digit (d : ℕ → Fin 10) : Real.ofDigits d =
    ((d 0 : ℕ) : ℝ) / 10 + Real.ofDigits (fun i => d (i + 1)) / 10 := by
  have h := Real.ofDigits_eq_sum_add_ofDigits d 1
  simp only [Finset.sum_range_one, Real.ofDigitsTerm] at h
  rw [h]
  norm_num
  ring

/-- A decimal with the digits `1` and `2` only lies strictly between `0` and `1`. -/
theorem between {d : ℕ → Fin 10} (hd : ∀ n, d n = 1 ∨ d n = 2) :
    0 < Real.ofDigits d ∧ Real.ofDigits d < 1 := by
  have h0 := Real.ofDigits_nonneg fun i => d (i + 1)
  have h1 := Real.ofDigits_le_one fun i => d (i + 1)
  rw [first_digit d]
  rcases hd 0 with h | h <;> rw [h] <;> constructor <;> norm_num <;> linarith

/-- Step 4. A number with the digits `1` and `2` only has only one expansion as a decimal. -/
theorem one_expansion {c d : ℕ → Fin 10} (hc : ∀ n, c n = 1 ∨ c n = 2)
    (h : Real.ofDigits c = Real.ofDigits d) : c = d := by
  -- The first digits agree, and then the numbers formed by the other digits.
  have start : ∀ c d : ℕ → Fin 10, (∀ n, c n = 1 ∨ c n = 2) → Real.ofDigits c = Real.ofDigits d →
      c 0 = d 0 ∧ Real.ofDigits (fun i => c (i + 1)) = Real.ofDigits fun i => d (i + 1) := by
    intro c d hc h
    rw [first_digit c, first_digit d] at h
    obtain ⟨u0, u1⟩ := between fun n => hc (n + 1)
    have w0 := Real.ofDigits_nonneg fun i => d (i + 1)
    have w1 := Real.ofDigits_le_one fun i => d (i + 1)
    have l1 : ((c 0 : ℕ) : ℝ) < ((d 0 : ℕ) : ℝ) + 1 := by linarith
    have l2 : ((d 0 : ℕ) : ℝ) < ((c 0 : ℕ) : ℝ) + 1 := by linarith
    have e : (c 0 : ℕ) = (d 0 : ℕ) := by
      have l1' : (c 0 : ℕ) < (d 0 : ℕ) + 1 := by exact_mod_cast l1
      have l2' : (d 0 : ℕ) < (c 0 : ℕ) + 1 := by exact_mod_cast l2
      omega
    refine ⟨Fin.ext e, ?_⟩
    rw [e] at h
    linarith
  have all : ∀ n, ∀ c d : ℕ → Fin 10, (∀ n, c n = 1 ∨ c n = 2) →
      Real.ofDigits c = Real.ofDigits d → c n = d n := by
    intro n
    induction n with
    | zero => exact fun c d hc h => (start c d hc h).1
    | succ n ih =>
      exact fun c d hc h => ih _ _ (fun n => hc (n + 1)) (start c d hc h).2
  exact funext fun n => all n c d hc h

/-- Step 4. The new number is not in the list, whatever the list is. -/
theorem not_in_list (q : ℕ → ℕ → Fin 10) (n : ℕ) :
    Real.ofDigits (fun k => change (q k k)) ≠ Real.ofDigits (q n) := by
  intro h
  have two : ∀ k, change (q k k) = 1 ∨ change (q k k) = 2 := by
    intro k; unfold change; split
    · exact Or.inr rfl
    · exact Or.inl rfl
  exact change_ne _ (congrFun (one_expansion two h) n)

/-- `q` is a list of all rational numbers from `0` to `1`, each written as an infinite decimal. -/
def ListsRationals (q : ℕ → ℕ → Fin 10) : Prop :=
  (∀ n, ∃ p : ℚ, 0 ≤ p ∧ p ≤ 1 ∧ Real.ofDigits (q n) = p) ∧
  ∀ p : ℚ, 0 ≤ p → p ≤ 1 → ∃ n, Real.ofDigits (q n) = p

/-- Step 4. The new number is irrational. -/
theorem new_irrational {q : ℕ → ℕ → Fin 10} (hq : ListsRationals q) :
    Irrational (Real.ofDigits fun k => change (q k k)) := by
  rintro ⟨p, hp⟩
  have h0 : (0 : ℝ) ≤ p := hp ▸ Real.ofDigits_nonneg _
  have h1 : (p : ℝ) ≤ 1 := hp ▸ Real.ofDigits_le_one _
  obtain ⟨n, hn⟩ := hq.2 p (by exact_mod_cast h0) (by exact_mod_cast h1)
  exact not_in_list q n (hp.symm.trans hn.symm)

/-- Such lists exist, so the argument cannot prove that there are none. -/
theorem exists_list : ∃ q, ListsRationals q := by
  have : Nonempty {p : ℚ // 0 ≤ p ∧ p ≤ 1} := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat {p : ℚ // 0 ≤ p ∧ p ≤ 1}
  have dec : ∀ n, ∃ d : ℕ → Fin 10, Real.ofDigits d = ((f n).1 : ℝ) := by
    intro n
    obtain ⟨d, -, hd⟩ := Real.ofDigits_SurjOn (b := 10) (by norm_num)
      (show ((f n).1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from
        ⟨by exact_mod_cast (f n).2.1, by exact_mod_cast (f n).2.2⟩)
    exact ⟨d, hd⟩
  choose q hq using dec
  refine ⟨q, fun n => ⟨(f n).1, (f n).2.1, (f n).2.2, hq n⟩, fun p h0 h1 => ?_⟩
  obtain ⟨n, hn⟩ := hf ⟨p, h0, h1⟩
  exact ⟨n, by rw [hq, hn]⟩

/-- x.logic.self.digits.solution. (a) The digit at the crossing can be named (exactly one digit is
possible) exactly for `a = 0, 2, 4, 8`. (b) There is no such table exactly in the three cases of
the answer. (c) For each list of the rational numbers from `0` to `1` the new number is not in the
list and is irrational; and there are such lists. -/
theorem digits :
    (∀ a b : ℕ, a < 10 → b < 10 →
      ((∃! x, x ∈ Crossing a b) ↔ a = 0 ∨ a = 2 ∨ a = 4 ∨ a = 8) ∧
      ((¬ ∃ (T : Type) (r : T → T → Fin 10) (t₀ : T), IsRow r t₀ a b) ↔
        (a = 1 ∧ b ≠ 0) ∨ ((a = 3 ∨ a = 5 ∨ a = 7 ∨ a = 9) ∧ Odd b) ∨ (a = 6 ∧ ¬ 5 ∣ b))) ∧
    (∀ q, ListsRationals q →
      (∀ n, Real.ofDigits (fun k => change (q k k)) ≠ Real.ofDigits (q n)) ∧
      Irrational (Real.ofDigits fun k => change (q k k))) ∧
    ∃ q, ListsRationals q := by
  refine ⟨fun a b ha hb => ⟨?_, ?_⟩, fun q hq => ⟨not_in_list q, new_irrational hq⟩, exists_list⟩
  · -- Step 2.
    have h : (∃! x, x ∈ Crossing a b) ↔ Int.gcd ((a : ℤ) - 1) 10 = 1 := by
      simp only [crossing_iff]
      constructor
      · rintro ⟨x, hx, uni⟩
        exact coprime_of_unique hx uni
      · intro h
        obtain ⟨x, hx⟩ := (solvable_iff a b).mpr (by rw [h]; exact one_dvd _)
        exact ⟨x, hx, fun x' hx' => unique_of_coprime h hx' hx⟩
    rw [h]
    clear h
    interval_cases a <;> decide
  · -- Step 3.
    have h : (∃ (T : Type) (r : T → T → Fin 10) (t₀ : T), IsRow r t₀ a b) ↔
        (Int.gcd ((a : ℤ) - 1) 10 : ℤ) ∣ b := by
      rw [← solvable_iff]
      constructor
      · rintro ⟨T, r, t₀, h⟩
        exact ⟨r t₀ t₀, (crossing_iff a b _).mp ⟨T, r, t₀, h, rfl⟩⟩
      · rintro ⟨x, hx⟩
        obtain ⟨T, r, t₀, h, -⟩ := (crossing_iff a b x).mpr hx
        exact ⟨T, r, t₀, h⟩
    rw [h, Int.natCast_dvd_natCast, Nat.odd_iff]
    clear h
    interval_cases a <;> interval_cases b <;> decide

end Arche.Lessons.Next.N8Self.Digits
