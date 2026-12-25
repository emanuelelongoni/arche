import Arche.Lessons.Category.FunctionCategories
import Mathlib.NumberTheory.Padics.PadicVal.Basic

set_option autoImplicit false

namespace Arche.Developments.WhatDecides.Claim1

open Arche.Lessons.Category.FunctionCategories

/-!
Certificate for the claim `m1` of `dev.cat.cancel.iso-criteria.what-decides`, stated in the opening.

`PosRat` is the set of the positive rational numbers with multiplication, and `ℕ+` is the set of the
positive integers.
-/

/-- The rule of the game: `F(xy) = F(x) + F(y)` for all positive rational numbers `x` and `y`. -/
def Adds (F : PosRat → ℤ) : Prop := ∀ x y, F (x * y) = F x + F y

/-- The positive rational number `m/n`. -/
def frac (m n : ℕ+) : PosRat :=
  ⟨((m : ℕ) : ℚ) / ((n : ℕ) : ℚ), div_pos (Nat.cast_pos.2 m.pos) (Nat.cast_pos.2 n.pos)⟩

/-- The positive integer `m` among the positive rational numbers. -/
def whole (m : ℕ+) : PosRat := ⟨((m : ℕ) : ℚ), Nat.cast_pos.2 m.pos⟩

theorem frac_mul (m n : ℕ+) : frac m n * whole n = whole m :=
  Subtype.ext (div_mul_cancel₀ _ (Nat.cast_ne_zero.2 n.ne_zero))

theorem whole_mul (m n : ℕ+) : whole (m * n) = whole m * whole n :=
  Subtype.ext (by simp [whole])

/-- Every positive rational number is some `m/n`. -/
theorem exists_frac (x : PosRat) : ∃ m n, x = frac m n := by
  obtain ⟨q, hq⟩ := x
  have num : 0 < q.num.toNat := by
    have := Rat.num_pos.mpr hq
    omega
  refine ⟨⟨q.num.toNat, num⟩, ⟨q.den, q.den_pos⟩, Subtype.ext ?_⟩
  have cast : ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) := by
    have : ((q.num.toNat : ℕ) : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_pos.mpr hq).le
    exact_mod_cast this
  change q = ((q.num.toNat : ℕ) : ℚ) / (q.den : ℚ)
  rw [cast, Rat.num_div_den]

/-- `F(m/n) = F(m) - F(n)`, because `m/n · n = m`. -/
theorem Adds.frac {F : PosRat → ℤ} (h : Adds F) (m n : ℕ+) :
    F (frac m n) = F (whole m) - F (whole n) := by
  rw [← frac_mul m n, h]
  ring

/-- The function that counts the prime `p` with the weight `a` and the prime `q` with the weight `b`. -/
noncomputable def weigh (p q : ℕ) (a b : ℤ) (x : PosRat) : ℤ := a * padicValRat p x.1 + b * padicValRat q x.1

theorem weigh_adds (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (a b : ℤ) : Adds (weigh p q a b) := by
  intro x y
  have hx : x.1 ≠ 0 := x.2.ne'
  have hy : y.1 ≠ 0 := y.2.ne'
  change a * padicValRat p (x.1 * y.1) + b * padicValRat q (x.1 * y.1) = _
  rw [padicValRat.mul hx hy, padicValRat.mul hx hy, weigh, weigh]
  ring

/-- The weights are the values at the two primes. -/
theorem weigh_values (p q : ℕ+) [hp : Fact (p : ℕ).Prime] [hq : Fact (q : ℕ).Prime]
    (ne : (p : ℕ) ≠ q) (a b : ℤ) : weigh p q a b (whole p) = a ∧ weigh p q a b (whole q) = b := by
  constructor
  · change a * padicValRat p ((p : ℕ) : ℚ) + b * padicValRat q ((p : ℕ) : ℚ) = a
    rw [padicValRat.self hp.1.one_lt, padicValRat.of_nat, multiplicity_primes ne.symm]
    simp
  · change a * padicValRat p ((q : ℕ) : ℚ) + b * padicValRat q ((q : ℕ) : ℚ) = b
    rw [padicValRat.self hq.1.one_lt, padicValRat.of_nat, multiplicity_primes ne]
    simp

/-- The claim `m1`. -/
theorem certificate :
    -- the value at a fraction
    (∀ F : PosRat → ℤ, Adds F → ∀ m n : ℕ+, F (frac m n) = F (whole m) - F (whole n)) ∧
    -- the positive integers decide
    (∀ F G : PosRat → ℤ, Adds F → Adds G → (∀ n : ℕ+, F (whole n) = G (whole n)) → F = G) ∧
    -- the value at 3/4, with the steps of the text
    (∀ F : PosRat → ℤ, Adds F → F (whole 2) = 1 → F (whole 3) = 5 →
      F (whole 4) = 2 ∧ F (frac 3 4) + 2 = 5 ∧ F (frac 3 4) = 3) ∧
    -- there is such a function
    ∃ F : PosRat → ℤ, Adds F ∧ F (whole 2) = 1 ∧ F (whole 3) = 5 := by
  refine ⟨fun F h => h.frac, fun F G hF hG e => funext fun x => ?_, fun F h h2 h3 => ?_, ?_⟩
  · obtain ⟨m, n, rfl⟩ := exists_frac x
    rw [hF.frac, hG.frac, e, e]
  · have h4 : F (whole 4) = 2 := by
      rw [show (4 : ℕ+) = 2 * 2 from rfl, whole_mul, h, h2]
      rfl
    have := h.frac 3 4
    omega
  · have : Fact ((2 : ℕ+) : ℕ).Prime := ⟨Nat.prime_two⟩
    have : Fact ((3 : ℕ+) : ℕ).Prime := ⟨Nat.prime_three⟩
    exact ⟨_, weigh_adds (2 : ℕ+) (3 : ℕ+) 1 5, weigh_values 2 3 (by decide) 1 5⟩

end Arche.Developments.WhatDecides.Claim1
