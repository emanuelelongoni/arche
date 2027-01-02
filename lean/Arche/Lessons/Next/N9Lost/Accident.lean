import Arche.Lessons.Next.N9Lost.FlatEquations
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# Solutions that come from nowhere

Certificate for `mod.lost.eg-accident`: the equation `4x = 6y` modulo 12, and the equation
`y a = x b` in the ideal `(x, y)` of `K[x, y]`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Lost.Accident

universe u v
variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]

/-- The pair `(y₁, y₂)` in `M²` is a combination, with coefficients in `M`, of solutions in the
ring of the equation `a y₁ - b y₂ = 0`. -/
def FromRing (a b : R) (y₁ y₂ : M) : Prop :=
  ∃ (q : ℕ) (s t : Fin q → R) (z : Fin q → M),
    (∀ l, a * s l - b * t l = 0) ∧ y₁ = ∑ l, s l • z l ∧ y₂ = ∑ l, t l • z l

/-- If the solutions in the ring are the multiples of `(c, d)`, then the combinations are the pairs
`(c w, d w)` with `w ∈ M`. -/
theorem fromRing_iff {a b c d : R} (h : ∀ s t : R, a * s - b * t = 0 ↔ ∃ r, s = r * c ∧ t = r * d)
    (y₁ y₂ : M) : FromRing a b y₁ y₂ ↔ ∃ w : M, y₁ = c • w ∧ y₂ = d • w := by
  constructor
  · rintro ⟨q, s, t, z, hs, rfl, rfl⟩
    choose r hr using fun l => (h (s l) (t l)).mp (hs l)
    refine ⟨∑ l, r l • z l, ?_, ?_⟩
    · rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [(hr l).1, smul_smul, mul_comm]
    · rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [(hr l).2, smul_smul, mul_comm]
  · rintro ⟨w, rfl, rfl⟩
    exact ⟨1, fun _ => c, fun _ => d, fun _ => w,
      fun _ => (h c d).mpr ⟨1, by simp, by simp⟩, by simp, by simp⟩

/-- Over a flat module every solution comes from the ring (`mod.lost.flat-equations`). -/
theorem fromRing_of_flat [Module.Flat R M] {a b : R} {y₁ y₂ : M} (h : a • y₁ - b • y₂ = 0) :
    FromRing a b y₁ y₂ := by
  have hc := ((FlatEquations.flat_equations R M).out 1 3).mp ‹_›
  obtain ⟨q, s, z, hs, hz⟩ := hc 2 (by norm_num) ![a, -b] ![y₁, y₂]
    (by simpa [Fin.sum_univ_two, sub_eq_add_neg] using h)
  refine ⟨q, fun l => s l 0, fun l => s l 1, z, fun l => ?_, hz 0, hz 1⟩
  simpa [Fin.sum_univ_two, sub_eq_add_neg] using hs l

/-! ### Whole numbers modulo 12 -/

theorem integer_solutions (s t : ℤ) : 4 * s - 6 * t = 0 ↔ ∃ r, s = r * 3 ∧ t = r * 2 :=
  ⟨fun h => ⟨s / 3, by omega, by omega⟩, by rintro ⟨r, rfl, rfl⟩; ring⟩

theorem real_solutions (s t : ℝ) : 4 * s - 6 * t = 0 ↔ ∃ r, s = r * 3 ∧ t = r * 2 :=
  ⟨fun h => ⟨s / 3, by ring, by linarith⟩, by rintro ⟨r, rfl, rfl⟩; ring⟩

/-- If `3z = 0` modulo 12, then `z` is a multiple of `4`, and `2z` is `0`, `4` or `8`. -/
theorem modulo_twelve : ∀ z : ZMod 12, 3 * z = 0 →
    (∃ k, z = 4 * k) ∧ (2 * z = 0 ∨ 2 * z = 4 ∨ 2 * z = 8) ∧ 2 * z ≠ 6 := by decide

theorem pair_iff (y₁ y₂ : ZMod 12) :
    FromRing (4 : ℤ) 6 y₁ y₂ ↔ ∃ z : ZMod 12, y₁ = 3 * z ∧ y₂ = 2 * z := by
  rw [fromRing_iff integer_solutions]
  simp [zsmul_eq_mul]

theorem accident_twelve : ¬ FromRing (4 : ℤ) 6 (0 : ZMod 12) 6 := by
  rw [pair_iff]
  rintro ⟨z, h0, h6⟩
  exact (modulo_twelve z h0.symm).2.2 h6.symm

/-! ### An ideal without torsion -/

section Ideal

open MvPolynomial

variable (K : Type u) [Field K]

/-- The ideal `(x, y)` of `K[x, y]`, with `x = X 0` and `y = X 1`. -/
noncomputable def origin : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {X 0, X 1}

/-- It consists of the polynomials without a constant term. -/
theorem mem_origin (p : MvPolynomial (Fin 2) K) : p ∈ origin K ↔ constantCoeff p = 0 := by
  have hs : ({X 0, X 1} : Set (MvPolynomial (Fin 2) K)) = X '' Set.univ := by
    ext q
    simp [Fin.exists_fin_two, eq_comm]
  rw [origin, hs, mem_ideal_span_X_image, constantCoeff_eq]
  constructor
  · intro h
    by_contra h0
    obtain ⟨i, _, hi⟩ := h 0 (mem_support_iff.mpr h0)
    exact hi rfl
  · intro h m hm
    by_contra hc
    push Not at hc
    have : m = 0 := Finsupp.ext fun i => hc i (Set.mem_univ i)
    exact mem_support_iff.mp hm (this ▸ h)

theorem x_mem : (X 0 : MvPolynomial (Fin 2) K) ∈ origin K := (mem_origin K _).mpr (by simp)
theorem y_mem : (X 1 : MvPolynomial (Fin 2) K) ∈ origin K := (mem_origin K _).mpr (by simp)

/-- The solutions in `R` are the pairs `(s x, s y)`, as `x` divides `y a` only if it divides `a`. -/
theorem polynomial_solutions (a b : MvPolynomial (Fin 2) K) :
    X 1 * a - X 0 * b = 0 ↔ ∃ s, a = s * X 0 ∧ b = s * X 1 := by
  constructor
  · intro h
    have hdvd : (X 0 : MvPolynomial (Fin 2) K) ∣ X 1 * a := ⟨b, sub_eq_zero.mp h⟩
    obtain ⟨s, rfl⟩ : (X 0 : MvPolynomial (Fin 2) K) ∣ a :=
      ((prime_X (R := K) (i := (0 : Fin 2))).dvd_or_dvd hdvd).resolve_left
        fun h1 => absurd (X_dvd_X.mp h1) (by decide)
    refine ⟨s, mul_comm _ _, ?_⟩
    apply mul_left_cancel₀ (X_ne_zero (R := K) (0 : Fin 2))
    linear_combination -h
  · rintro ⟨s, rfl, rfl⟩
    ring

/-- For `(w x, w y) = (x, y)` one needs `w = 1`, which has a constant term. -/
theorem accident_ideal :
    ¬ FromRing (X 1 : MvPolynomial (Fin 2) K) (X 0) (⟨X 0, x_mem K⟩ : origin K) ⟨X 1, y_mem K⟩ := by
  rw [fromRing_iff (polynomial_solutions K)]
  rintro ⟨w, h, _⟩
  have h1 : (X 0 : MvPolynomial (Fin 2) K) * 1 = X 0 * (w : MvPolynomial (Fin 2) K) := by
    simpa using congrArg Subtype.val h
  have hw : (1 : MvPolynomial (Fin 2) K) = w := mul_left_cancel₀ (X_ne_zero _) h1
  have := (mem_origin K _).mp w.2
  rw [← hw] at this
  simp at this

end Ideal

open MvPolynomial in
/-- `mod.lost.eg-accident`.  First half: the solutions of `4x - 6y = 0` in the integers and in the
reals are the multiples of `(3, 2)`; `(0, 6)` is a solution modulo 12; the combinations of integer
solutions are the pairs `(3z, 2z)`; if `3z = 0`, then `z` is a multiple of 4 and `2z` is 0, 4 or 8
and not 6; so `(0, 6)` is no combination, and `ℤ/12` is not flat over `ℤ`.  Second half: the same
for `y a - x b = 0`, its solution `(x, y)` and the ideal `M = (x, y)` of `K[x, y]`, which has no
torsion and is not flat. -/
theorem accident (K : Type u) [Field K] :
    ((∀ s t : ℤ, 4 * s - 6 * t = 0 ↔ ∃ r, s = r * 3 ∧ t = r * 2) ∧
      (∀ s t : ℝ, 4 * s - 6 * t = 0 ↔ ∃ r, s = r * 3 ∧ t = r * 2) ∧
      (4 * 0 - 6 * 6 : ZMod 12) = 0 ∧
      (∀ y₁ y₂ : ZMod 12, FromRing (4 : ℤ) 6 y₁ y₂ ↔ ∃ z : ZMod 12, y₁ = 3 * z ∧ y₂ = 2 * z) ∧
      (∀ z : ZMod 12, 3 * z = 0 →
        (∃ k, z = 4 * k) ∧ (2 * z = 0 ∨ 2 * z = 4 ∨ 2 * z = 8) ∧ 2 * z ≠ 6) ∧
      ¬ FromRing (4 : ℤ) 6 (0 : ZMod 12) 6 ∧
      ¬ Module.Flat ℤ (ZMod 12)) ∧
    ((∀ p : MvPolynomial (Fin 2) K, p ∈ origin K ↔ constantCoeff p = 0) ∧
      (∀ a b : MvPolynomial (Fin 2) K,
        X 1 * a - X 0 * b = 0 ↔ ∃ s, a = s * X 0 ∧ b = s * X 1) ∧
      (∀ a b : origin K, FromRing (X 1 : MvPolynomial (Fin 2) K) (X 0) a b ↔
        ∃ w : origin K, a = (X 0 : MvPolynomial (Fin 2) K) • w ∧
          b = (X 1 : MvPolynomial (Fin 2) K) • w) ∧
      (X 1 : MvPolynomial (Fin 2) K) • (⟨X 0, x_mem K⟩ : origin K) -
        (X 0 : MvPolynomial (Fin 2) K) • (⟨X 1, y_mem K⟩ : origin K) = 0 ∧
      ¬ FromRing (X 1 : MvPolynomial (Fin 2) K) (X 0)
        (⟨X 0, x_mem K⟩ : origin K) ⟨X 1, y_mem K⟩ ∧
      ¬ Module.Flat (MvPolynomial (Fin 2) K) (origin K) ∧
      ∀ (r : MvPolynomial (Fin 2) K) (m : origin K), r • m = 0 → r = 0 ∨ m = 0) := by
  have hxy : (X 1 : MvPolynomial (Fin 2) K) • (⟨X 0, x_mem K⟩ : origin K) -
      (X 0 : MvPolynomial (Fin 2) K) • (⟨X 1, y_mem K⟩ : origin K) = 0 :=
    Subtype.ext (by simp [mul_comm])
  refine ⟨⟨integer_solutions, real_solutions, by decide, pair_iff, modulo_twelve, accident_twelve,
    fun _ => accident_twelve (fromRing_of_flat (by decide))⟩,
    mem_origin K, polynomial_solutions K, fromRing_iff (polynomial_solutions K), hxy,
    accident_ideal K, fun _ => accident_ideal K (fromRing_of_flat hxy), fun r m h => ?_⟩
  have := congrArg Subtype.val h
  simpa using this

end Arche.Lessons.Next.N9Lost.Accident
