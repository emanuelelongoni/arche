import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.RecurrenceKnows.Claim1

/-!
Certificate for the claim `m1` of `dev.comb.genfun.solutions.recurrence-knows`, stated in the opening
and in the section "Good coordinates".

The Fibonacci numbers are `Nat.fib`; the first conjunct says that they are the numbers of the reading.
-/

/-- The root `φ = (1 + √5) / 2`. -/
noncomputable def phi : ℝ := (1 + √5) / 2

/-- The root `ψ = (1 - √5) / 2`. -/
noncomputable def psi : ℝ := (1 - √5) / 2

theorem sq_sqrt_five : √5 * √5 = (5 : ℝ) := Real.mul_self_sqrt (by norm_num)

theorem sqrt_five_bounds : (2.236067 : ℝ) < √5 ∧ √5 < 2.236068 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

theorem phi_sub_psi : phi - psi = √5 := by unfold phi psi; ring

/-- `F_n = (φ^n - ψ^n) / √5`. -/
theorem formula (n : ℕ) : (Nat.fib n : ℝ) = (phi ^ n - psi ^ n) / √5 := Real.coe_fib_eq n

/-- `ψ^n / √5` is smaller than `1/2` in absolute value. -/
theorem error_small (n : ℕ) : |psi ^ n / √5| < 1 / 2 := by
  obtain ⟨h1, h2⟩ := sqrt_five_bounds
  have hs : (0 : ℝ) < √5 := by linarith
  have hp : |psi| ≤ 1 := by
    rw [abs_le]; unfold psi; constructor <;> linarith
  rw [abs_div, abs_pow, abs_of_pos hs, div_lt_iff₀ hs]
  have := pow_le_one₀ (n := n) (abs_nonneg psi) hp
  linarith

/-- The square of a root is the root plus one, and there are no other such numbers. -/
theorem root_iff (x : ℝ) : x ^ 2 = x + 1 ↔ x = phi ∨ x = psi := by
  have h : x ^ 2 - (x + 1) = (x - phi) * (x - psi) := by
    unfold phi psi
    linear_combination (1 / 4 : ℝ) * sq_sqrt_five
  rw [← sub_eq_zero, h, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- The powers of `φ` are `F_{n+1} φ + F_n`. -/
theorem phi_pow (n : ℕ) : phi ^ (n + 1) = Nat.fib (n + 1) * phi + Nat.fib n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := (root_iff phi).2 (Or.inl rfl)
    rw [pow_succ, ih, Nat.fib_add_two]
    push_cast
    linear_combination (Nat.fib (n + 1) : ℝ) * h

/-- The claim `m1`. -/
theorem certificate :
    -- the Fibonacci numbers
    (Nat.fib 0 = 0 ∧ Nat.fib 1 = 1 ∧ ∀ n, 2 ≤ n → Nat.fib n = Nat.fib (n - 1) + Nat.fib (n - 2)) ∧
    -- the formula, and the distance from `φ^n / √5`
    (∀ n : ℕ, (Nat.fib n : ℝ) = (((1 + √5) / 2) ^ n - ((1 - √5) / 2) ^ n) / √5) ∧
    (∀ n : ℕ, |(Nat.fib n : ℝ) - ((1 + √5) / 2) ^ n / √5| < 1 / 2) ∧
    -- the three values
    (55.0036 < ((1 + √5) / 2) ^ 10 / √5 ∧ ((1 + √5) / 2) ^ 10 / √5 < 55.0037) ∧
    (33.994 < ((1 + √5) / 2) ^ 9 / √5 ∧ ((1 + √5) / 2) ^ 9 / √5 < 33.995) ∧
    (21.009 < ((1 + √5) / 2) ^ 8 / √5 ∧ ((1 + √5) / 2) ^ 8 / √5 < 21.010) ∧
    -- the geometric sequences that obey the rule
    (∀ l : ℝ, l ≠ 0 → ((∀ n, 2 ≤ n → l ^ n = l ^ (n - 1) + l ^ (n - 2)) ↔
      l = (1 + √5) / 2 ∨ l = (1 - √5) / 2)) ∧
    -- the two directions are coordinates of the plane
    (∀ a : ℝ × ℝ, ∃! w : ℝ × ℝ,
      a = w.1 • ((1 : ℝ), (1 + √5) / 2) + w.2 • ((1 : ℝ), (1 - √5) / 2)) := by
  obtain ⟨h1, h2⟩ := sqrt_five_bounds
  have hs : (0 : ℝ) < √5 := by linarith
  refine ⟨⟨rfl, rfl, fun n hn => ?_⟩, formula, fun n => ?_, ?_, ?_, ?_, fun l hl => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.fib_add_two, add_comm]; rfl
  · have : (Nat.fib n : ℝ) - ((1 + √5) / 2) ^ n / √5 = -(psi ^ n / √5) := by
      rw [formula n]; unfold phi; ring
    rw [this, abs_neg]
    exact error_small n
  · have := phi_pow 9
    norm_num [Nat.fib_add_two, phi] at this
    rw [this, lt_div_iff₀ hs, div_lt_iff₀ hs]
    constructor <;> linarith
  · have := phi_pow 8
    norm_num [Nat.fib_add_two, phi] at this
    rw [this, lt_div_iff₀ hs, div_lt_iff₀ hs]
    constructor <;> linarith
  · have := phi_pow 7
    norm_num [Nat.fib_add_two, phi] at this
    rw [this, lt_div_iff₀ hs, div_lt_iff₀ hs]
    constructor <;> linarith
  · refine Iff.trans ⟨fun h => by simpa using h 2 le_rfl, fun h n hn => ?_⟩ (root_iff l)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
    linear_combination l ^ k * h
  · rintro ⟨a, b⟩
    refine ⟨((b - psi * a) / √5, (phi * a - b) / √5), ?_, ?_⟩
    · ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        field_simp
        linear_combination -a * phi_sub_psi
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        change b = (b - psi * a) / √5 * phi + (phi * a - b) / √5 * psi
        field_simp
        linear_combination -b * phi_sub_psi
    · rintro ⟨u, v⟩ h
      have e0 : a = u * 1 + v * 1 := congrArg Prod.fst h
      have e1 : b = u * phi + v * psi := congrArg Prod.snd h
      ext
      · change u = (b - psi * a) / √5
        rw [eq_div_iff hs.ne', ← phi_sub_psi, e0, e1]; ring
      · change v = (phi * a - b) / √5
        rw [eq_div_iff hs.ne', ← phi_sub_psi, e0, e1]; ring

end Arche.Developments.RecurrenceKnows.Claim1
