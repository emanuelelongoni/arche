import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-! Chang's theorem on the characters with large coefficients. -/

noncomputable section
open Finset ComplexConjugate
open scoped Classical
namespace Arche.Lessons.Sumsets.Chang
variable {G : Type*} [AddCommGroup G] [Finite G]

/-- The exponents -1, 0, 1. -/
def signs : Finset ℤ := {-1, 0, 1}

/-- Dissociated families of characters. The product and the powers are those of functions. -/
def Dissociated {d : ℕ} (χ : Fin d → AddChar G ℂ) : Prop :=
  ∀ ε : Fin d → ℤ, (∀ j, ε j ∈ signs) → ∏ j, χ j ^ ε j = 1 → ∀ j, ε j = 0

/-- The coefficient of 1_A. -/
def coef (A : Finset G) (χ : AddChar G ℂ) : ℂ := ∑ x ∈ A, conj (χ x)

/-- The unimodular numbers γ. -/
lemma phase (z : ℂ) : ∃ γ : ℂ, ‖γ‖ = 1 ∧ γ * z = ‖z‖ := by
  by_cases h : z = 0
  · exact ⟨1, by simp, by simp [h]⟩
  have nz : (‖z‖ : ℂ) ≠ 0 := by simpa using h
  refine ⟨conj z / ‖z‖, by simp [h], ?_⟩
  rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_assoc, div_self nz, mul_one]

omit [Finite G] in
lemma prod_zpow_apply {d : ℕ} (χ : Fin d → AddChar G ℂ) (ε : Fin d → ℤ) (x : G) :
    (∏ j, χ j ^ ε j) x = ∏ j, χ j x ^ ε j := by
  rw [_root_.prod_apply]
  refine prod_congr rfl fun j _ => ?_
  rw [AddChar.zpow_apply]

/-- The coefficients of the expansion of cosh t + u sinh t. -/
def part (t : ℝ) (γ : ℂ) (e : ℤ) : ℂ :=
  if e = 0 then Real.cosh t else if e = 1 then γ * Real.sinh t / 2 else conj γ * Real.sinh t / 2

lemma expand (t : ℝ) (γ : ℂ) (χ : AddChar G ℂ) (x : G) :
    ((Real.cosh t + (γ * χ x).re * Real.sinh t : ℝ) : ℂ) =
      ∑ e ∈ signs, part t γ e * χ x ^ e := by
  have inv : (χ x)⁻¹ = conj (χ x) := by
    rw [← AddChar.map_neg_eq_conj, AddChar.map_neg_eq_inv]
  have re : (((γ * χ x).re : ℝ) : ℂ) = (γ * χ x + conj γ * conj (χ x)) / 2 := by
    rw [Complex.re_eq_add_conj, map_mul]
  have s : ∑ e ∈ signs, part t γ e * χ x ^ e =
      part t γ (-1) * χ x ^ (-1 : ℤ) + (part t γ 0 * χ x ^ (0 : ℤ) + part t γ 1 * χ x ^ (1 : ℤ)) := by
    unfold signs
    rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]
  rw [s, Complex.ofReal_add, Complex.ofReal_mul, re, zpow_neg, zpow_one, zpow_zero, inv]
  simp only [part]
  norm_num
  ring

omit [Finite G]
variable [Fintype G]

/-- Only the trivial term of the product has a mean different from 0. -/
lemma product_mean {d : ℕ} (χ : Fin d → AddChar G ℂ) (dis : Dissociated χ) (γ : Fin d → ℂ)
    (t : ℝ) : ∑ x : G, ∏ j, (Real.cosh t + (γ j * χ j x).re * Real.sinh t) =
      Fintype.card G * Real.cosh t ^ d := by
  apply Complex.ofReal_injective
  push_cast only [Complex.ofReal_sum, Complex.ofReal_prod]
  simp_rw [expand, prod_univ_sum, prod_mul_distrib, ← prod_zpow_apply]
  rw [sum_comm]
  simp_rw [← mul_sum, AddChar.sum_eq_ite]
  rw [sum_eq_single_of_mem (fun _ => 0) (by simp [signs])]
  · rw [ite_eq_left (by change ∏ j, χ j ^ (0 : ℤ) = 1; simp)]
    simp [part, mul_comm]
  · intro ε hε ne
    rw [ite_eq_right, mul_zero]
    intro h
    exact ne (funext (dis ε (fun j => Fintype.mem_piFinset.mp hε j) h))

/-- Step 1. The mean of e^{tf} over the group. -/
lemma group_mean {d : ℕ} (χ : Fin d → AddChar G ℂ) (dis : Dissociated χ) (γ : Fin d → ℂ)
    (hγ : ∀ j, ‖γ j‖ = 1) (t : ℝ) :
    ∑ x : G, Real.exp (t * ∑ j, (γ j * χ j x).re) ≤
      Fintype.card G * Real.exp (t ^ 2 * d / 2) := by
  have b (j : Fin d) (x : G) : |(γ j * χ j x).re| ≤ 1 := by
    refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, hγ, AddChar.norm_apply, one_mul]
  calc _ ≤ ∑ x : G, ∏ j, (Real.cosh t + (γ j * χ j x).re * Real.sinh t) := by
        refine sum_le_sum fun x _ => ?_
        rw [mul_sum, Real.exp_sum]
        refine prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun j _ => ?_
        rw [mul_comm t]
        exact Real.exp_mul_le_cosh_add_mul_sinh (b j x) t
    _ = Fintype.card G * Real.cosh t ^ d := product_mean χ dis γ t
    _ ≤ Fintype.card G * Real.exp (t ^ 2 / 2) ^ d := by
        gcongr
        exact Real.cosh_le_exp_half_sq t
    _ = _ := by rw [← Real.exp_natCast_mul]; congr 2; ring

omit [Fintype G] in
/-- Step 2. The sum of f over A. -/
lemma set_mean {d : ℕ} (A : Finset G) (χ : Fin d → AddChar G ℂ) (γ : Fin d → ℂ) (ϱ : ℝ)
    (h : ∀ j, ϱ * #A ≤ ‖coef A (χ j)‖)
    (hγ : ∀ j, γ j * ∑ x ∈ A, χ j x = ‖∑ x ∈ A, χ j x‖) :
    ϱ * d * #A ≤ ∑ x ∈ A, ∑ j, (γ j * χ j x).re := by
  rw [sum_comm]
  have e (j : Fin d) : ∑ x ∈ A, (γ j * χ j x).re = ‖coef A (χ j)‖ := by
    rw [← Complex.re_sum, ← mul_sum, hγ, Complex.ofReal_re, ← Complex.norm_conj, map_sum]; rfl
  simp_rw [e]
  calc ϱ * d * #A = ∑ _j : Fin d, ϱ * #A := by simp; ring
    _ ≤ _ := sum_le_sum fun j _ => h j

/-- Step 3. Part (a). -/
lemma bound (A : Finset G) (ne : A.Nonempty) (ϱ : ℝ) (pos : 0 < ϱ) {d : ℕ}
    (χ : Fin d → AddChar G ℂ) (h : ∀ j, ϱ * #A ≤ ‖coef A (χ j)‖) (dis : Dissociated χ) :
    (d : ℝ) ≤ 2 / ϱ ^ 2 * Real.log (1 / ((#A : ℝ) / Fintype.card G)) := by
  have pA : (0 : ℝ) < #A := by exact_mod_cast ne.card_pos
  have pG : (0 : ℝ) < Fintype.card G := by positivity
  choose γ γ1 γ2 using fun j => phase (∑ x ∈ A, χ j x)
  let f (x : G) := ∑ j, (γ j * χ j x).re
  have s1 := group_mean χ dis γ γ1 ϱ
  have s2 := set_mean A χ γ ϱ h γ2
  have jensen : Real.exp (∑ x ∈ A, (1 / (#A : ℝ)) • (ϱ * f x)) ≤
      ∑ x ∈ A, (1 / (#A : ℝ)) • Real.exp (ϱ * f x) :=
    convexOn_exp.map_sum_le (fun _ _ => by positivity)
      (by rw [sum_const, nsmul_eq_mul]; field_simp) fun _ _ => Set.mem_univ _
  simp only [smul_eq_mul, ← mul_sum] at jensen
  have low : ϱ ^ 2 * d ≤ 1 / (#A : ℝ) * (ϱ * ∑ x ∈ A, f x) := by
    calc ϱ ^ 2 * d = 1 / (#A : ℝ) * (ϱ * (ϱ * d * #A)) := by field_simp
      _ ≤ _ := by gcongr
  have all : ∑ x ∈ A, Real.exp (ϱ * f x) ≤ ∑ x, Real.exp (ϱ * f x) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ A) fun _ _ _ => (Real.exp_pos _).le
  have chain : Real.exp (ϱ ^ 2 * d) ≤
      1 / ((#A : ℝ) / Fintype.card G) * Real.exp (ϱ ^ 2 * d / 2) := by
    calc _ ≤ _ := Real.exp_le_exp.mpr low
      _ ≤ _ := jensen
      _ ≤ 1 / (#A : ℝ) * (Fintype.card G * Real.exp (ϱ ^ 2 * d / 2)) := by
          gcongr; exact all.trans s1
      _ = _ := by field_simp
  have lg := Real.log_le_log (Real.exp_pos _) chain
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at lg
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

lemma neg_signs {e : ℤ} (h : e ∈ signs) : -e ∈ signs := by
  simp only [signs, mem_insert, mem_singleton] at *; omega

omit [Fintype G] in
/-- Step 4. If one more character destroys the property, it is a product of the others. -/
lemma dependent {d : ℕ} (χ : Fin d → AddChar G ℂ) (dis : Dissociated χ) (ψ : AddChar G ℂ)
    (h : ¬ Dissociated (Fin.cons ψ χ : Fin (d + 1) → AddChar G ℂ)) :
    ∃ ε : Fin d → ℤ, (∀ j, ε j ∈ signs) ∧ ψ = ∏ j, χ j ^ ε j := by
  unfold Dissociated at h
  push Not at h
  obtain ⟨ε, hε, eq, i, hi⟩ := h
  rw [Fin.prod_univ_succ] at eq
  simp only [Fin.cons_zero, Fin.cons_succ] at eq
  have c := hε 0
  simp only [signs, mem_insert, mem_singleton] at c
  obtain c | c | c := c
  · refine ⟨fun j => ε j.succ, fun j => hε _, ?_⟩
    rw [c, zpow_neg, zpow_one] at eq
    exact inv_mul_eq_one.mp eq
  · rw [c, zpow_zero, one_mul] at eq
    have z := dis (fun j => ε j.succ) (fun j => hε _) eq
    exact absurd (Fin.cases c z i) hi
  · refine ⟨fun j => -ε j.succ, fun j => neg_signs (hε _), ?_⟩
    rw [c, zpow_one] at eq
    simp_rw [zpow_neg, prod_inv_distrib]
    exact eq_inv_of_mul_eq_one_left eq

/-- nt.sumsets.chang.proof -/
theorem chang (A : Finset G) (ne : A.Nonempty) (ϱ : ℝ) (pos : 0 < ϱ) (_le : ϱ ≤ 1) :
    (∀ (d : ℕ) (χ : Fin d → AddChar G ℂ), (∀ j, ϱ * #A ≤ ‖∑ x ∈ A, conj (χ j x)‖) →
      Dissociated χ → (d : ℝ) ≤ 2 / ϱ ^ 2 * Real.log (1 / ((#A : ℝ) / Fintype.card G))) ∧
    ∃ d : ℕ, (d : ℝ) ≤ 2 / ϱ ^ 2 * Real.log (1 / ((#A : ℝ) / Fintype.card G)) ∧
      ∃ χ : Fin d → AddChar G ℂ, (∀ j, ϱ * #A ≤ ‖∑ x ∈ A, conj (χ j x)‖) ∧
        ∀ ψ : AddChar G ℂ, ϱ * #A ≤ ‖∑ x ∈ A, conj (ψ x)‖ →
          ∃ ε : Fin d → ℤ, (∀ j, ε j ∈ ({-1, 0, 1} : Finset ℤ)) ∧ ψ = ∏ j, χ j ^ ε j := by
  have a (d : ℕ) (χ : Fin d → AddChar G ℂ) := bound A ne ϱ pos χ
  refine ⟨a, ?_⟩
  let P (d : ℕ) := ∃ χ : Fin d → AddChar G ℂ, (∀ j, ϱ * #A ≤ ‖coef A (χ j)‖) ∧ Dissociated χ
  have zero : P 0 := ⟨Fin.elim0, fun j => j.elim0, fun _ _ _ j => j.elim0⟩
  let M := ⌊2 / ϱ ^ 2 * Real.log (1 / ((#A : ℝ) / Fintype.card G))⌋₊
  have top (d : ℕ) (h : P d) : d ≤ M := by
    obtain ⟨χ, h1, h2⟩ := h
    exact Nat.le_floor (a d χ h1 h2)
  obtain ⟨χ, h1, h2⟩ : P (Nat.findGreatest P M) := Nat.findGreatest_spec (Nat.zero_le _) zero
  refine ⟨_, a _ χ h1 h2, χ, h1, fun ψ hψ => dependent χ h2 ψ fun h => ?_⟩
  have big : P (Nat.findGreatest P M + 1) :=
    ⟨Fin.cons ψ χ, fun j => by
      refine Fin.cases ?_ (fun i => ?_) j
      · exact hψ
      · exact h1 i, h⟩
  have := Nat.le_findGreatest (top _ big) big
  omega
end Arche.Lessons.Sumsets.Chang
