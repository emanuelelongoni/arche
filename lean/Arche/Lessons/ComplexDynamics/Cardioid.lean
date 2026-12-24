import Arche.Lessons.ComplexDynamics.Critical
import Arche.Lessons.ComplexDynamics.Dichotomy

open Filter Topology Set Metric Polynomial
namespace Arche.Lessons.ComplexDynamics.Cardioid
open Mandelbrot (f M)
open Dichotomy (quad)
open FatouJulia (iter iter_power filled)
open Critical (Attracting)

variable {c z μ : ℂ}

lemma derivative (c z : ℂ) : HasDerivAt (f c) (2 * z) z := by
  have h : HasDerivAt (f c) ((2 : ℕ) * z ^ (2 - 1)) z := (hasDerivAt_pow 2 z).add_const c
  simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using h

/-- Step 1. The multiplier `μ` of a fixed point determines `c`. -/
lemma fixed (c μ : ℂ) :
    (∃ z, f c z = z ∧ deriv (f c) z = μ) ↔ c = μ / 2 - μ ^ 2 / 4 := by
  constructor
  · rintro ⟨z, h, rfl⟩
    rw [(derivative c z).deriv]
    rw [f] at h
    linear_combination h
  · rintro rfl
    refine ⟨μ / 2, ?_, ?_⟩
    · rw [f]; ring
    · rw [(derivative _ _).deriv]; ring

/-- Step 2. The chain rule for the second iterate. -/
lemma second (c z : ℂ) : deriv (f c)^[2] z = 2 * f c z * (2 * z) :=
  ((derivative c (f c z)).comp z (derivative c z)).deriv

/-- Step 2. The sum and the product of the two elements of a cycle. -/
lemma two {z₁ z₂ : ℂ} (h₁ : f c z₁ = z₂) (h₂ : f c z₂ = z₁) (ne : z₁ ≠ z₂) :
    z₁ + z₂ = -1 ∧ z₁ * z₂ = c + 1 := by
  rw [f] at h₁ h₂
  have s : z₁ + z₂ = -1 := by
    refine mul_left_cancel₀ (sub_ne_zero.mpr ne) ?_
    linear_combination h₁ - h₂
  have r : z₁ ^ 2 + z₁ + c + 1 = 0 := by linear_combination h₁ + s
  exact ⟨s, by linear_combination z₁ * s - r⟩

/-- Step 2. -/
lemma pairs (c : ℂ) :
    (∃ z₁ z₂, z₁ ≠ z₂ ∧ f c z₁ = z₂ ∧ f c z₂ = z₁ ∧ ‖deriv (f c)^[2] z₁‖ < 1) ↔
      ‖c + 1‖ < 1 / 4 := by
  constructor
  · rintro ⟨z₁, z₂, ne, h₁, h₂, small⟩
    rw [second, h₁, show 2 * z₂ * (2 * z₁) = 4 * (z₁ * z₂) by ring, (two h₁ h₂ ne).2, norm_mul,
      Complex.norm_ofNat] at small
    linarith
  · intro h
    obtain ⟨d, hd⟩ := IsSquare.exists_sq _ (IsAlgClosed.isSquare (1 - 4 * (c + 1)))
    have d0 : d ≠ 0 := by
      rintro rfl
      have e : c + 1 = 1 / 4 := by linear_combination -hd / 4
      rw [e] at h
      norm_num at h
    have e₁ : f c ((-1 + d) / 2) = (-1 - d) / 2 := by rw [f]; linear_combination -hd / 4
    have e₂ : f c ((-1 - d) / 2) = (-1 + d) / 2 := by rw [f]; linear_combination -hd / 4
    refine ⟨(-1 + d) / 2, (-1 - d) / 2, fun k => d0 (by linear_combination k), e₁, e₂, ?_⟩
    rw [second, e₁, show 2 * ((-1 - d) / 2) * (2 * ((-1 + d) / 2)) = 4 * (c + 1) by
      linear_combination hd, norm_mul, Complex.norm_ofNat]
    linarith

lemma iter_eq (c : ℂ) (n : ℕ) : iter (quad c) n = (f c)^[n] := by
  have e : (fun w => (quad c).eval w) = f c := by funext w; simp [quad, f]
  rw [iter, e]

/-- Step 3. A parameter with an attracting cycle is in the Mandelbrot set, because the cycle
attracts the only zero `0` of the derivative. -/
lemma inside {k : ℕ} (A : Attracting (quad c) k z) : c ∈ M := by
  have hd : 2 ≤ (quad c).natDegree := by rw [quad, natDegree_X_pow_add_C]
  obtain ⟨q, zero, p, -, t⟩ := ((Critical.critical (quad c) hd).1 k z A).2.2
  have q0 : q = 0 := by simpa [quad] using zero
  subst q0
  have b : (0 : ℂ) ∈ filled (FatouJulia.power (quad c) k) := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (isBounded_range_of_tendsto _ t)
    exact ⟨C, fun n => by rw [iter_power]; exact hC _ (mem_range_self n)⟩
  rw [FatouJulia.filled_power A.pos] at b
  obtain ⟨C, hC⟩ := b
  exact Mandelbrot.bounded_iff.mpr ⟨C, fun n => by rw [← iter_eq]; exact hC n⟩

/-- x.ana.complex-dynamics.cardioid.solution. The answers to (a) and (b), with the value of the
multiplier in (a), and part (c). -/
theorem cardioid :
    (∀ c μ : ℂ, (∃ z, f c z = z ∧ deriv (f c) z = μ) ↔ c = μ / 2 - μ ^ 2 / 4) ∧
    {c : ℂ | ∃ z, f c z = z ∧ ‖deriv (f c) z‖ < 1} =
      {c | ∃ μ : ℂ, ‖μ‖ < 1 ∧ c = μ / 2 - μ ^ 2 / 4} ∧
    {c : ℂ | ∃ z₁ z₂, z₁ ≠ z₂ ∧ f c z₁ = z₂ ∧ f c z₂ = z₁ ∧ ‖deriv (f c)^[2] z₁‖ < 1} =
      {c | ‖c + 1‖ < 1 / 4} ∧
    {c : ℂ | ∃ z, f c z = z ∧ ‖deriv (f c) z‖ < 1} ⊆ M ∧
    {c : ℂ | ∃ z₁ z₂, z₁ ≠ z₂ ∧ f c z₁ = z₂ ∧ f c z₂ = z₁ ∧ ‖deriv (f c)^[2] z₁‖ < 1} ⊆ M := by
  refine ⟨fixed, ?_, Set.ext pairs, ?_, ?_⟩
  · ext c
    constructor
    · rintro ⟨z, h, s⟩
      exact ⟨_, s, (fixed c _).mp ⟨z, h, rfl⟩⟩
    · rintro ⟨μ, s, h⟩
      obtain ⟨z, h', rfl⟩ := (fixed c μ).mpr h
      exact ⟨z, h', s⟩
  · rintro c ⟨z, h, s⟩
    refine inside (k := 1) (z := z) ⟨le_rfl, ?_, by rw [iter_eq]; exact h, by rw [iter_eq]; exact s⟩
    intro i hi j hj _
    have hi : i < 1 := hi
    have hj : j < 1 := hj
    omega
  · rintro c ⟨z₁, z₂, ne, h₁, h₂, s⟩
    refine inside (k := 2) (z := z₁) ⟨by norm_num, ?_, ?_, by rw [iter_eq]; exact s⟩
    · intro i hi j hj e
      have hi : i < 2 := hi
      have hj : j < 2 := hj
      simp only [iter_eq] at e
      interval_cases i <;> interval_cases j
      · rfl
      · exact absurd (e.trans h₁) ne
      · exact absurd (h₁.symm.trans e).symm ne
      · rfl
    · rw [iter_eq]
      exact (congrArg (f c) h₁).trans h₂

end Arche.Lessons.ComplexDynamics.Cardioid
