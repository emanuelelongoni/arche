import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.HiddenSix

/-!
Certificates for the drills of `library/drills/dev.ring.content.descend.hidden-six.yaml`.

`f.coeff n` is the coefficient of the polynomial `f` at `X ^ n`; it is `0` where the power does not
occur. A statement about all coefficients is a statement about all `n`.
-/

open Polynomial

/-! ### Take out what is common -/

/-- The natural number `c` is the content of the integer polynomial `f`: it is the greatest whole
number that divides all coefficients of `f`. -/
def IsContent (f : ℤ[X]) (c : ℕ) : Prop := IsGreatest {d : ℕ | ∀ n, (d : ℤ) ∣ f.coeff n} c

/-- No prime number divides all coefficients of the integer polynomial `f`. -/
def Primitive (f : ℤ[X]) : Prop := ∀ p : ℕ, p.Prime → ¬ ∀ n, (p : ℤ) ∣ f.coeff n

/-- A number divides all coefficients of `a X² + b X + c` exactly when it divides `a`, `b` and `c`. -/
theorem dvd_quadratic {R : Type*} [CommRing R] (d a b c : R) :
    (∀ n, d ∣ (C a * X ^ 2 + C b * X + C c).coeff n) ↔ d ∣ a ∧ d ∣ b ∧ d ∣ c := by
  constructor
  · intro h
    exact ⟨by simpa [coeff_X, coeff_C] using h 2, by simpa [coeff_X, coeff_C] using h 1,
      by simpa using h 0⟩
  · rintro ⟨ha, hb, hc⟩
    rw [← C_dvd_iff_dvd_coeff]
    exact dvd_add (dvd_add ((map_dvd C ha).mul_right _) ((map_dvd C hb).mul_right _)) (map_dvd C hc)

/-- The content of `a X² + b X + c` is `m` if `m` divides the three coefficients and is a sum of
multiples of them. -/
theorem isContent_quadratic {a b c : ℤ} {m : ℕ} (hm : 0 < m) (h : (m : ℤ) ∣ a ∧ (m : ℤ) ∣ b ∧
    (m : ℤ) ∣ c) (u v w : ℤ) (e : (m : ℤ) = u * a + v * b + w * c) :
    IsContent (C a * X ^ 2 + C b * X + C c) m := by
  refine ⟨(dvd_quadratic _ _ _ _).2 h, fun d hd => ?_⟩
  obtain ⟨h1, h2, h3⟩ := (dvd_quadratic _ _ _ _).1 hd
  refine Nat.le_of_dvd hm (Int.natCast_dvd_natCast.1 ?_)
  rw [e]
  exact dvd_add (dvd_add (h1.mul_left _) (h2.mul_left _)) (h3.mul_left _)

/-- `find-content`: the contents of `12X² - 18X + 30`, `15X² + 10X + 6`, `-8X + 12` and `7` are `6`,
`1`, `4` and `7`. Any two of `15`, `10`, `6` have a common factor (`5`, `3` and `2`). The content of a
constant other than `0` is this constant up to the sign. A polynomial has at most one content. -/
theorem find_content :
    IsContent (12 * X ^ 2 - 18 * X + 30) 6 ∧ IsContent (15 * X ^ 2 + 10 * X + 6) 1 ∧
    IsContent (-8 * X + 12) 4 ∧ IsContent 7 7 ∧
    ((5 : ℤ) ∣ 15 ∧ (5 : ℤ) ∣ 10 ∧ (3 : ℤ) ∣ 15 ∧ (3 : ℤ) ∣ 6 ∧ (2 : ℤ) ∣ 10 ∧ (2 : ℤ) ∣ 6) ∧
    (∀ c : ℤ, c ≠ 0 → IsContent (C c) c.natAbs) ∧
    ∀ (f : ℤ[X]) (c c' : ℕ), IsContent f c → IsContent f c' → c = c' := by
  have const : ∀ c : ℤ, c ≠ 0 → IsContent (C c) c.natAbs := by
    intro c hc
    have h (d : ℕ) : (∀ n, (d : ℤ) ∣ (C c).coeff n) ↔ d ∣ c.natAbs := by
      rw [← C_dvd_iff_dvd_coeff, ← Int.natCast_dvd]
      exact ⟨fun h => by simpa using (C_dvd_iff_dvd_coeff _ _).1 h 0, fun h => map_dvd C h⟩
    exact ⟨(h _).2 dvd_rfl, fun d hd => Nat.le_of_dvd (Int.natAbs_pos.2 hc) ((h d).1 hd)⟩
  refine ⟨?_, ?_, ?_, ?_, by decide, const, fun f c c' h h' => h.unique h'⟩
  · rw [show (12 * X ^ 2 - 18 * X + 30 : ℤ[X]) = C 12 * X ^ 2 + C (-18) * X + C 30 by
      simp only [C_neg, map_ofNat]; ring]
    exact isContent_quadratic (by norm_num) (by decide) (-2) 0 1 (by norm_num)
  · rw [show (15 * X ^ 2 + 10 * X + 6 : ℤ[X]) = C 15 * X ^ 2 + C 10 * X + C 6 by
      simp only [map_ofNat]]
    exact isContent_quadratic (by norm_num) (by decide) 1 (-2) 1 (by norm_num)
  · rw [show (-8 * X + 12 : ℤ[X]) = C 0 * X ^ 2 + C (-8) * X + C 12 by
      simp only [C_neg, map_ofNat, C_0]; ring]
    exact isContent_quadratic (by norm_num) (by decide) 0 1 1 (by norm_num)
  · have h7 : IsContent (C 7) 7 := const 7 (by norm_num)
    simpa only [map_ofNat] using h7

/-- `a X² + b X + c` is primitive if some sum of multiples of `a`, `b`, `c` is `1`. -/
theorem primitive_quadratic {a b c : ℤ} (u v w : ℤ) (e : u * a + v * b + w * c = 1) :
    Primitive (C a * X ^ 2 + C b * X + C c) := by
  intro p hp h
  obtain ⟨h1, h2, h3⟩ := (dvd_quadratic _ _ _ _).1 h
  refine (Nat.prime_iff_prime_int.1 hp).not_isUnit (isUnit_of_dvd_one ?_)
  rw [← e]
  exact dvd_add (dvd_add (h1.mul_left _) (h2.mul_left _)) (h3.mul_left _)

/-- `which-are-primitive`: `6X² + 10X + 15`, `X² + 1` and `3X + 5` are primitive. `4X² + 6` and `2X`
are not, since `2` divides all their coefficients. -/
theorem which_are_primitive :
    Primitive (6 * X ^ 2 + 10 * X + 15) ∧
    (¬ Primitive (4 * X ^ 2 + 6) ∧ ∀ n, 2 ∣ (4 * X ^ 2 + 6 : ℤ[X]).coeff n) ∧
    Primitive (X ^ 2 + 1) ∧
    (¬ Primitive (2 * X) ∧ ∀ n, 2 ∣ (2 * X : ℤ[X]).coeff n) ∧
    Primitive (3 * X + 5) := by
  have h2 : ∀ n, 2 ∣ (4 * X ^ 2 + 6 : ℤ[X]).coeff n := by
    rw [show (4 * X ^ 2 + 6 : ℤ[X]) = C 4 * X ^ 2 + C 0 * X + C 6 by
      simp only [map_ofNat, C_0]; ring, dvd_quadratic]
    decide
  have h4 : ∀ n, 2 ∣ (2 * X : ℤ[X]).coeff n := by
    rw [show (2 * X : ℤ[X]) = C 0 * X ^ 2 + C 2 * X + C 0 by
      simp only [map_ofNat, C_0]; ring, dvd_quadratic]
    decide
  refine ⟨?_, ⟨fun h => h 2 Nat.prime_two h2, h2⟩, ?_, ⟨fun h => h 2 Nat.prime_two h4, h4⟩, ?_⟩
  · simpa only [map_ofNat] using primitive_quadratic (a := 6) (b := 10) (c := 15) 1 1 (-1) (by norm_num)
  · rw [show (X ^ 2 + 1 : ℤ[X]) = C 1 * X ^ 2 + C 0 * X + C 1 by simp]
    exact primitive_quadratic 1 0 0 (by norm_num)
  · rw [show (3 * X + 5 : ℤ[X]) = C 0 * X ^ 2 + C 3 * X + C 5 by
      simp only [map_ofNat, C_0]; ring]
    exact primitive_quadratic 0 2 (-1) (by norm_num)

/-- Two polynomials of degree at most `2` are equal exactly when their coefficients are. -/
theorem quadratic_ext {R : Type*} [CommRing R] (a b c a' b' c' : R) :
    C a * X ^ 2 + C b * X + C c = C a' * X ^ 2 + C b' * X + C c' ↔ a = a' ∧ b = b' ∧ c = c' := by
  constructor
  · intro h
    exact ⟨by simpa [coeff_X, coeff_C] using congrArg (fun f : R[X] => f.coeff 2) h,
      by simpa [coeff_X, coeff_C] using congrArg (fun f : R[X] => f.coeff 1) h,
      by simpa using congrArg (fun f : R[X] => f.coeff 0) h⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- `take-out-a-number`: among whole numbers with `n ≥ 1` such that no prime number divides all three
of `a`, `b` and `c`, the equation `2/3 X² - 1/2 X + 5/6 = 1/n (a X² + b X + c)` holds for `n = 6`,
`a = 4`, `b = -3`, `c = 5` and for no others. -/
theorem take_out_a_number (n a b c : ℤ) :
    (1 ≤ n ∧ (C (2 / 3) * X ^ 2 - C (1 / 2) * X + C (5 / 6) : ℚ[X]) =
        C (1 / (n : ℚ)) * (C (a : ℚ) * X ^ 2 + C (b : ℚ) * X + C (c : ℚ)) ∧
      ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ c)) ↔
    n = 6 ∧ a = 4 ∧ b = -3 ∧ c = 5 := by
  have e : (C (2 / 3) * X ^ 2 - C (1 / 2) * X + C (5 / 6) : ℚ[X]) =
        C (1 / (n : ℚ)) * (C (a : ℚ) * X ^ 2 + C (b : ℚ) * X + C (c : ℚ)) ↔
      2 / 3 = 1 / (n : ℚ) * a ∧ -(1 / 2) = 1 / (n : ℚ) * b ∧ 5 / 6 = 1 / (n : ℚ) * c := by
    rw [← quadratic_ext]
    simp only [C_mul, C_neg]
    constructor <;> intro h <;> linear_combination h
  rw [e]
  constructor
  · rintro ⟨hn, ⟨h1, h2, h3⟩, hp⟩
    have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp at h1 h2 h3
    have k1 : 2 * n = 3 * a := by exact_mod_cast (by linarith : (2 : ℚ) * n = 3 * a)
    have k2 : -n = 2 * b := by exact_mod_cast (by linarith : -(n : ℚ) = 2 * b)
    have k3 : 5 * n = 6 * c := by exact_mod_cast (by linarith : (5 : ℚ) * n = 6 * c)
    obtain ⟨t, rfl⟩ : (6 : ℤ) ∣ n := by omega
    have ht : t = 1 := by
      by_contra h
      obtain ⟨p, pp, hd⟩ := Nat.exists_prime_and_dvd (show t.natAbs ≠ 1 by omega)
      have hd' := Int.natCast_dvd.2 hd
      exact hp p pp ⟨by rw [show a = 4 * t by omega]; exact hd'.mul_left _,
        by rw [show b = -3 * t by omega]; exact hd'.mul_left _,
        by rw [show c = 5 * t by omega]; exact hd'.mul_left _⟩
    omega
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨by norm_num, by norm_num, fun p hp h => ?_⟩
    refine (Nat.prime_iff_prime_int.1 hp).not_isUnit (isUnit_of_dvd_one ?_)
    simpa using dvd_add h.1 h.2.1

/-! ### From fractions to whole numbers -/

/-- All coefficients of the rational polynomial `h` are whole numbers. -/
def Whole (h : ℚ[X]) : Prop := ∀ n, ∃ z : ℤ, h.coeff n = z

/-- A rational polynomial has whole coefficients exactly when it comes from an integer polynomial. -/
theorem whole_iff (h : ℚ[X]) : Whole h ↔ h ∈ lifts (algebraMap ℤ ℚ) := by
  rw [lifts_iff_coeff_lifts]
  exact forall_congr' fun n => ⟨fun ⟨z, e⟩ => ⟨z, e.symm⟩, fun ⟨z, e⟩ => ⟨z, e.symm⟩⟩

/-- A primitive factor hides no fractions. -/
theorem descend {g : ℤ[X]} (hg : g.IsPrimitive) {h : ℚ[X]}
    (w : Whole (g.map (algebraMap ℤ ℚ) * h)) : Whole h := by
  rw [whole_iff] at w ⊢
  exact hg.map_mul_mem_lifts_iff.1 w

/-- An integer polynomial is primitive exactly when no prime number divides all its coefficients. -/
theorem primitive_iff (f : ℤ[X]) :
    f.IsPrimitive ↔ ∀ p : ℕ, p.Prime → ¬ ∀ n, (p : ℤ) ∣ f.coeff n := by
  constructor
  · intro hf p hp h
    exact (Nat.prime_iff_prime_int.1 hp).not_isUnit (hf p ((C_dvd_iff_dvd_coeff _ _).2 h))
  · intro h r hr
    by_contra hu
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (fun e => hu (Int.isUnit_iff_natAbs_eq.2 e))
    exact h p hp fun n =>
      (Int.natCast_dvd.2 hd).trans ((C_dvd_iff_dvd_coeff _ _).1 hr n)

/-- `move-a-number`: the product of `3/2 X + 3` and `4X - 2/3` is `6X² + 11X - 2`, and for whole
numbers `a` and `b` this is `(X + a)(6X + b)` exactly when `a = 2` and `b = -1`. The number `3/2` moves
from the first factor to the second. -/
theorem move_a_number :
    ((C (3 / 2) * X + 3) * (4 * X - C (2 / 3)) : ℚ[X]) = 6 * X ^ 2 + 11 * X - 2 ∧
    (∀ a b : ℤ, (6 * X ^ 2 + 11 * X - 2 : ℤ[X]) = (X + C a) * (6 * X + C b) ↔ a = 2 ∧ b = -1) ∧
    (C (3 / 2) * X + 3 : ℚ[X]) = C (3 / 2) * (X + 2) ∧
    (C (3 / 2) * (4 * X - C (2 / 3)) : ℚ[X]) = 6 * X - 1 := by
  have c1 : (C (3 / 2) * 2 : ℚ[X]) = 3 := by
    rw [← map_ofNat C 2, ← C_mul, ← map_ofNat C 3]; norm_num
  have c2 : (C (3 / 2) * C (2 / 3) : ℚ[X]) = 1 := by rw [← C_mul, ← C_1]; norm_num
  have c3 : (3 * C (2 / 3) : ℚ[X]) = 2 := by
    rw [← map_ofNat C 2, ← map_ofNat C 3, ← C_mul]; norm_num
  refine ⟨by linear_combination 2 * X ^ 2 * c1 - X * c2 - c3, fun a b => ?_,
    by linear_combination -c1, by linear_combination 2 * X * c1 - c2⟩
  rw [show (6 * X ^ 2 + 11 * X - 2 : ℤ[X]) = C 6 * X ^ 2 + C 11 * X + C (-2) by
      simp only [map_ofNat, C_neg]; ring,
    show ((X + C a) * (6 * X + C b) : ℤ[X]) = C 6 * X ^ 2 + C (b + 6 * a) * X + C (a * b) by
      simp only [map_ofNat, C_add, C_mul]; ring, quadratic_ext]
  constructor
  · rintro ⟨-, h1, h2⟩
    obtain rfl : b = 11 - 6 * a := by omega
    have h3 : (a - 2) * (6 * a + 1) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 h3 with h | h <;> omega
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- The number `r` is a root of `X³ + a X² + b X + 6` for some whole numbers `a` and `b`. -/
def PossibleRoot (r : ℚ) : Prop :=
  ∃ a b : ℤ, (X ^ 3 + C (a : ℚ) * X ^ 2 + C (b : ℚ) * X + 6 : ℚ[X]).eval r = 0

theorem possibleRoot_iff (r : ℚ) :
    PossibleRoot r ↔ ∃ a b : ℤ, r ^ 3 + a * r ^ 2 + b * r + 6 = 0 := by simp [PossibleRoot]

/-- `possible-roots`: `-3` and `6` are roots of `X³ + a X² + b X + 6` for some whole numbers `a` and
`b`, for example for `a = 0` with `b = -7` and `b = -37`. The numbers `1/2`, `4` and `5/3` are not. The
reason: a rational root of any polynomial with whole coefficients and leading coefficient `1` is a
whole number and divides the constant coefficient. -/
theorem possible_roots :
    (¬ PossibleRoot (1 / 2) ∧ PossibleRoot (-3) ∧ ¬ PossibleRoot 4 ∧ PossibleRoot 6 ∧
      ¬ PossibleRoot (5 / 3)) ∧
    ((-3 : ℚ) ^ 3 + 0 * (-3) ^ 2 + (-7) * (-3) + 6 = 0 ∧
      (6 : ℚ) ^ 3 + 0 * 6 ^ 2 + (-37) * 6 + 6 = 0) ∧
    ∀ (f : ℤ[X]) (r : ℚ), f.Monic → (f.map (algebraMap ℤ ℚ)).eval r = 0 →
      ∃ z : ℤ, r = z ∧ z ∣ f.coeff 0 := by
  simp only [possibleRoot_iff]
  refine ⟨⟨?_, ⟨0, -7, by norm_num⟩, ?_, ⟨0, -37, by norm_num⟩, ?_⟩, by norm_num, ?_⟩
  · rintro ⟨a, b, h⟩
    have : 1 + 2 * a + 4 * b + 48 = 0 := by
      exact_mod_cast (by linarith : (1 : ℚ) + 2 * a + 4 * b + 48 = 0)
    omega
  · rintro ⟨a, b, h⟩
    have : 64 + 16 * a + 4 * b + 6 = 0 := by
      exact_mod_cast (by linarith : (64 : ℚ) + 16 * a + 4 * b + 6 = 0)
    omega
  · rintro ⟨a, b, h⟩
    have : 125 + 75 * a + 45 * b + 162 = 0 := by
      exact_mod_cast (by linarith : (125 : ℚ) + 75 * a + 45 * b + 162 = 0)
    omega
  · intro f r hf hr
    have hr' : aeval r f = 0 := by rwa [aeval_def, ← eval_map]
    obtain ⟨z, rfl⟩ := isInteger_of_is_root_of_monic hf hr'
    have hz : f.eval z = 0 := by
      rw [eval_map_algebraMap, aeval_algebraMap_apply] at hr
      exact (FaithfulSMul.algebraMap_injective ℤ ℚ) (by simpa using hr)
    refine ⟨z, rfl, ?_⟩
    have h := sub_dvd_eval_sub z 0 f
    rwa [hz, sub_zero, zero_sub, dvd_neg, ← coeff_zero_eq_eval_zero] at h

/-- For every rational polynomial `h`: if `g h` has whole coefficients, then `h` has. -/
def Sure (g : ℚ[X]) : Prop := ∀ h : ℚ[X], Whole (g * h) → Whole h

/-- `where-fractions-hide`: one can be sure for `3X + 2`, `X + 5`, `6X² + 10X + 15` and `1/2 X + 1`, and
not for `2X + 4` and `3`. One can be sure for every polynomial with whole coefficients that have no
common prime factor. For `2X + 4` take `h = 1/2`, and for `3` take `h = 1/3`. -/
theorem where_fractions_hide :
    (Sure (3 * X + 2) ∧ ¬ Sure (2 * X + 4) ∧ Sure (X + 5) ∧ Sure (6 * X ^ 2 + 10 * X + 15) ∧
      Sure (C (1 / 2) * X + 1) ∧ ¬ Sure 3) ∧
    (∀ g : ℤ[X], Primitive g → Sure (g.map (algebraMap ℤ ℚ))) ∧
    (C (1 / 2) * X + 1 : ℚ[X]) = C (1 / 2) * (X + 2) ∧
    (Whole ((2 * X + 4) * C (1 / 2)) ∧ ¬ Whole (C (1 / 2))) ∧
    (Whole (3 * C (1 / 3)) ∧ ¬ Whole (C (1 / 3))) := by
  have key : ∀ g : ℤ[X], Primitive g → Sure (g.map (algebraMap ℤ ℚ)) :=
    fun g hg h => descend ((primitive_iff g).2 hg)
  have quad (a b c u v w : ℤ) (e : u * a + v * b + w * c = 1) :
      Sure (C (a : ℚ) * X ^ 2 + C (b : ℚ) * X + C (c : ℚ)) := by
    simpa using key _ (primitive_quadratic u v w e)
  have half : (C (1 / 2) * 2 : ℚ[X]) = 1 := by rw [← map_ofNat C 2, ← C_mul, ← C_1]; norm_num
  have e5 : (C (1 / 2) * X + 1 : ℚ[X]) = C (1 / 2) * (X + 2) := by linear_combination -half
  have w1 : Whole ((2 * X + 4) * C (1 / 2)) := by
    rw [show ((2 * X + 4) * C (1 / 2) : ℚ[X]) = (X + C 2 : ℤ[X]).map (algebraMap ℤ ℚ) by
      simp only [Polynomial.map_add, map_X, map_ofNat, Polynomial.map_ofNat]
      linear_combination (X + 2) * half]
    exact (whole_iff _).2 ⟨_, rfl⟩
  have w2 : Whole (3 * C (1 / 3)) := by
    rw [show (3 * C (1 / 3) : ℚ[X]) = (1 : ℤ[X]).map (algebraMap ℤ ℚ) by
      rw [← map_ofNat C 3, ← C_mul, Polynomial.map_one, ← C_1]; norm_num]
    exact (whole_iff _).2 ⟨_, rfl⟩
  have n1 : ¬ Whole (C (1 / 2)) := by
    intro h
    obtain ⟨z, hz⟩ := h 0
    rw [coeff_C_zero] at hz
    have : 1 = 2 * z := by exact_mod_cast (by linarith : (1 : ℚ) = 2 * z)
    omega
  have n2 : ¬ Whole (C (1 / 3)) := by
    intro h
    obtain ⟨z, hz⟩ := h 0
    rw [coeff_C_zero] at hz
    have : 1 = 3 * z := by exact_mod_cast (by linarith : (1 : ℚ) = 3 * z)
    omega
  refine ⟨⟨?_, fun h => n1 (h _ w1), ?_, ?_, ?_, fun h => n2 (h _ w2)⟩, key, e5, ⟨w1, n1⟩,
    ⟨w2, n2⟩⟩
  · simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, map_ofNat, C_0, C_1, zero_mul, one_mul,
      zero_add] using quad 0 3 2 0 1 (-1) (by norm_num)
  · simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, map_ofNat, C_0, C_1, zero_mul, one_mul,
      zero_add] using quad 0 1 5 0 1 0 (by norm_num)
  · simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, map_ofNat, C_0, C_1, zero_mul, one_mul,
      zero_add] using quad 6 10 15 1 1 (-1) (by norm_num)
  · intro h hh n
    have s : Sure (X + 2) := by
      simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, map_ofNat, C_0, C_1, zero_mul, one_mul,
      zero_add] using quad 0 1 2 0 1 0 (by norm_num)
    rw [e5, mul_comm (C _), mul_assoc] at hh
    obtain ⟨z, hz⟩ := s _ hh n
    rw [coeff_C_mul] at hz
    exact ⟨2 * z, by push_cast; linarith⟩

/-! ### The ring of the numbers `a + b w` -/

/-- The ring `D` of the numbers `a + b w` with integers `a` and `b` and `w ^ 2 = -5`. The element
`a + b w` is `⟨a, b⟩`. -/
abbrev D := Zsqrtd (-5)

/-- The element `w` of `D`. -/
def w : D := ⟨0, 1⟩

/-- `D` is the ring of the complex numbers `a + b i √5` with integers `a` and `b`. -/
theorem embeds : ∃ φ : D →+* ℂ, Function.Injective φ ∧
    ∀ a b : ℤ, φ ⟨a, b⟩ = a + b * (Complex.I * (√5 : ℝ)) := by
  have h : (Complex.I * (√5 : ℝ)) * (Complex.I * (√5 : ℝ)) = ((-5 : ℤ) : ℂ) := by
    have h5 : ((√5 : ℝ) : ℂ) * (√5 : ℝ) = 5 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    push_cast
    linear_combination (Complex.I * Complex.I) * h5 + 5 * Complex.I_mul_I
  refine ⟨Zsqrtd.lift ⟨_, h⟩, Zsqrtd.lift_injective _ fun n hn => ?_, fun a b => ?_⟩
  · nlinarith [mul_self_nonneg n]
  · simp [Zsqrtd.lift]

/-- The size of `x = a + b w` is `a² + 5 b²`. -/
theorem size (x : D) : x.norm = x.re ^ 2 + 5 * x.im ^ 2 := by rw [Zsqrtd.norm_def]; ring

theorem size_nonneg (x : D) : 0 ≤ x.norm := by rw [size]; positivity

/-- Only `1` and `-1` have the size `1`. -/
theorem size_one {x : D} (h : x.norm = 1) : x = 1 ∨ x = -1 := by
  rw [size] at h
  have h1 : x.im = 0 := by
    by_contra h0
    have := Int.one_le_abs h0
    nlinarith [sq_abs x.im, sq_nonneg x.re]
  rw [h1] at h
  have h2 : x.re ^ 2 = 1 := by linarith
  rcases sq_eq_one_iff.1 h2 with h3 | h3
  · exact Or.inl (Zsqrtd.ext h3 h1)
  · exact Or.inr (Zsqrtd.ext h3 (by simpa using h1))

/-- No element has the size `2` or `3`. -/
theorem size_ne (x : D) : x.norm ≠ 2 ∧ x.norm ≠ 3 := by
  rw [size]
  have h : ∀ m : ℤ, 0 ≤ m → m < 5 → x.re ^ 2 + 5 * x.im ^ 2 = m → x.re ^ 2 = m := by
    intro m _ hm e
    have h1 : x.im = 0 := by
      by_contra h0
      have := Int.one_le_abs h0
      nlinarith [sq_abs x.im, sq_nonneg x.re]
    rw [h1] at e
    linarith
  have h2 : ∀ m : ℤ, 1 < m → m < 4 → x.re ^ 2 ≠ m := by
    intro m h1 h4 e
    have a1 : |x.re| < 2 := by nlinarith [sq_abs x.re, abs_nonneg x.re]
    have a2 : 1 < |x.re| := by nlinarith [sq_abs x.re, abs_nonneg x.re]
    omega
  exact ⟨fun e => h2 2 (by norm_num) (by norm_num) (h 2 (by norm_num) (by norm_num) e),
    fun e => h2 3 (by norm_num) (by norm_num) (h 3 (by norm_num) (by norm_num) e)⟩

/-- The elements with an inverse are `1` and `-1`. -/
theorem unit_iff (x : D) : IsUnit x ↔ x = 1 ∨ x = -1 := by
  constructor
  · intro h
    refine size_one ?_
    have := Zsqrtd.norm_eq_one_iff.2 h
    have := size_nonneg x
    omega
  · rintro (rfl | rfl)
    · exact isUnit_one
    · exact isUnit_one.neg

/-- The divisors of `3` are `1`, `-1`, `3` and `-3`. -/
theorem dvd_three (x : D) : x ∣ 3 ↔ x = 1 ∨ x = -1 ∨ x = 3 ∨ x = -3 := by
  constructor
  · rintro ⟨y, h⟩
    have e : x.norm * y.norm = 9 := by rw [← Zsqrtd.norm_mul, ← h]; decide
    have hx := size_nonneg x
    have nx := (size_ne x).2
    have h9 : x.norm ≤ 9 := Int.le_of_dvd (by norm_num) ⟨_, e.symm⟩
    by_cases h1 : x.norm = 1
    · rcases size_one h1 with r | r <;> simp [r]
    · have hy : y.norm = 1 := by
        generalize x.norm = N at *
        interval_cases N <;> omega
      rcases size_one hy with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl (by linear_combination -h)))
      · exact Or.inr (Or.inr (Or.inr (by linear_combination h)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact one_dvd _
    · exact ⟨-3, by ring⟩
    · exact dvd_rfl
    · exact ⟨-1, by ring⟩

/-- `three-fails-too`, for the ring `D` of the numbers `a + b w` with `w = i √5`. What the drill gives
is proved in the first two lines after the ring: only `1` and `-1` have an inverse, and the size
`a² + 5b²` of a product is the product of the sizes. The first statement is true: only `1`, `-1`, `3`
and `-3` divide `3`. The second is true: only `1` and `-1` divide all coefficients of `3X + 1 + w`. The
third is false: `3` divides neither `1 + w` nor `1 - w`. The fourth is false: `3` divides all
coefficients of the product, which is `9X² + 6X + 6`. The fifth is true: `(1 + w)(1 - w) = 6`. The
size `3` does not occur. -/
theorem three_fails_too :
    (w ^ 2 = -5 ∧ ∃ φ : D →+* ℂ, Function.Injective φ ∧
      ∀ a b : ℤ, φ ⟨a, b⟩ = a + b * (Complex.I * (√5 : ℝ))) ∧
    (∀ x : D, IsUnit x ↔ x = 1 ∨ x = -1) ∧
    (∀ x y : D, (x * y).re ^ 2 + 5 * (x * y).im ^ 2 =
      (x.re ^ 2 + 5 * x.im ^ 2) * (y.re ^ 2 + 5 * y.im ^ 2)) ∧
    (∀ x : D, x ∣ 3 ↔ x = 1 ∨ x = -1 ∨ x = 3 ∨ x = -3) ∧
    (∀ x : D, (∀ n, x ∣ (3 * X + C (1 + w)).coeff n) ↔ x = 1 ∨ x = -1) ∧
    ¬ ((3 : D) ∣ 1 + w ∨ (3 : D) ∣ 1 - w) ∧
    (¬ (∀ x : D, (∀ n, x ∣ ((3 * X + C (1 + w)) * (3 * X + C (1 - w))).coeff n) →
        x = 1 ∨ x = -1) ∧
      (∀ n, (3 : D) ∣ ((3 * X + C (1 + w)) * (3 * X + C (1 - w))).coeff n) ∧
      (3 * X + C (1 + w)) * (3 * X + C (1 - w)) = 9 * X ^ 2 + 6 * X + 6) ∧
    ((3 : D) ∣ (1 + w) * (1 - w) ∧ (1 + w) * (1 - w) = 6) ∧
    ∀ x : D, x.re ^ 2 + 5 * x.im ^ 2 ≠ 3 := by
  have hw : w ^ 2 = -5 := by decide
  have hC : (C w : D[X]) ^ 2 = -5 := by rw [← C_pow, hw, C_neg]; simp only [map_ofNat]
  have n1 : ¬ (3 : D) ∣ 1 + w := by
    rintro ⟨x, hx⟩
    have := congrArg Zsqrtd.re hx
    simp [w] at this
    omega
  have n2 : ¬ (3 : D) ∣ 1 - w := by
    rintro ⟨x, hx⟩
    have := congrArg Zsqrtd.re hx
    simp [w] at this
    omega
  have p : (3 * X + C (1 + w)) * (3 * X + C (1 - w)) = 9 * X ^ 2 + 6 * X + 6 := by
    simp only [C_add, C_sub, C_1]
    linear_combination -hC
  have d : ∀ n, (3 : D) ∣ ((3 * X + C (1 + w)) * (3 * X + C (1 - w))).coeff n := by
    rw [p, show (9 * X ^ 2 + 6 * X + 6 : D[X]) = C 9 * X ^ 2 + C 6 * X + C 6 by
      simp only [map_ofNat], dvd_quadratic]
    exact ⟨⟨3, by norm_num⟩, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩⟩
  have six : (1 + w) * (1 - w) = 6 := by linear_combination -hw
  refine ⟨⟨hw, embeds⟩, unit_iff, fun x y => ?_, dvd_three, fun x => ?_, fun h => h.elim n1 n2,
    ⟨fun h => ?_, d, p⟩, ⟨⟨2, by rw [six]; norm_num⟩, six⟩, fun x => ?_⟩
  · rw [← size, ← size, ← size, Zsqrtd.norm_mul]
  · rw [show (3 * X + C (1 + w) : D[X]) = C 0 * X ^ 2 + C 3 * X + C (1 + w) by
      simp only [map_ofNat, C_0]; ring, dvd_quadratic, dvd_three]
    constructor
    · rintro ⟨-, h | h | h | h, h'⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (h ▸ h') n1
      · exact absurd (neg_dvd.1 (h ▸ h')) n1
    · rintro (rfl | rfl)
      · exact ⟨dvd_zero _, by simp, one_dvd _⟩
      · exact ⟨dvd_zero _, by simp, neg_dvd.2 (one_dvd _)⟩
  · exact absurd (h 3 d) (by decide)
  · rw [← size]
    exact (size_ne x).2

end Arche.Drills.Items.HiddenSix
