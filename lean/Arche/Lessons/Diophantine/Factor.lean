import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! The ring `R a b` is `ℤ[t]` with `t² = a + b t`. The four pairs `(-1,-1)`, `(-1,0)`, `(-2,1)`,
`(-2,0)` give `ℤ[ω]`, `ℤ[i]`, `ℤ[(1+√-7)/2]` and `ℤ[√-2]`. -/

namespace Arche.Lessons.Diophantine.Factor
open QuadraticAlgebra

abbrev R (a b : ℤ) := QuadraticAlgebra ℤ a b

/-- The four rings, by the coefficients of the equation of the generator. -/
class Good (a b : ℤ) : Prop where
  mem : (a = -1 ∧ b = -1) ∨ (a = -1 ∧ b = 0) ∨ (a = -2 ∧ b = 1) ∨ (a = -2 ∧ b = 0)

instance eisenstein : Good (-1) (-1) := ⟨by simp⟩
instance gauss : Good (-1) 0 := ⟨by simp⟩
instance seven : Good (-2) 1 := ⟨by simp⟩
instance two : Good (-2) 0 := ⟨by simp⟩

section
variable {a b : ℤ} [G : Good a b]

omit G in
/-- Four times the norm as a sum of squares with positive coefficients. -/
lemma four_norm (z : R a b) :
    4 * z.norm = (2 * z.re + b * z.im) ^ 2 + (-(4 * a) - b ^ 2) * z.im ^ 2 := by
  rw [norm_def]; ring

omit G in
lemma disc [G : Good a b] : 3 ≤ -(4 * a) - b ^ 2 ∧ -(4 * a) - b ^ 2 ≤ 8 := by
  rcases G.mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num

lemma norm_nonneg (z : R a b) : 0 ≤ z.norm := by
  have := four_norm z
  have := disc (a := a) (b := b)
  nlinarith [sq_nonneg (2 * z.re + b * z.im), sq_nonneg z.im]

lemma norm_eq_zero {z : R a b} (h : z.norm = 0) : z = 0 := by
  have e := four_norm z
  have d := disc (a := a) (b := b)
  have i : z.im ^ 2 = 0 := by
    nlinarith [sq_nonneg (2 * z.re + b * z.im), sq_nonneg z.im]
  have i' : z.im = 0 := by simpa using i
  rw [h, i'] at e
  have r : z.re = 0 := by nlinarith
  ext <;> simp [i', r]

lemma norm_pos {z : R a b} (h : z ≠ 0) : 0 < z.norm :=
  lt_of_le_of_ne (norm_nonneg z) fun e => h (norm_eq_zero e.symm)

instance : IsDomain (R a b) :=
  have : NoZeroDivisors (R a b) := ⟨fun {x y} h => by
    have e : x.norm * y.norm = 0 := by rw [← map_mul, h, QuadraticAlgebra.norm_zero]
    exact (mul_eq_zero.mp e).imp norm_eq_zero norm_eq_zero⟩
  NoZeroDivisors.to_isDomain _

lemma nearest (x : ℤ) {n : ℤ} (hn : 0 < n) : ∃ q, |2 * (x - n * q)| ≤ n := by
  refine ⟨(2 * x + n) / (2 * n), ?_⟩
  have h1 := Int.emod_add_mul_ediv (2 * x + n) (2 * n)
  have h2 := Int.emod_nonneg (2 * x + n) (by omega : 2 * n ≠ 0)
  have h3 := Int.emod_lt_of_pos (2 * x + n) (by omega : 0 < 2 * n)
  rw [abs_le]; constructor <;> nlinarith

/-- Division with remainder: the remainder has a norm of at most three quarters. -/
lemma division (z w : R a b) (hw : w ≠ 0) : ∃ q, (z - w * q).norm < w.norm := by
  have hn := norm_pos hw
  set n := w.norm with hnd
  let c := z * star w
  obtain ⟨y, hy⟩ := nearest c.im hn
  obtain ⟨x, hx⟩ := nearest (2 * c.re + b * (c.im - n * y)) (by omega : 0 < 2 * n)
  refine ⟨⟨x, y⟩, ?_⟩
  let r : R a b := c - (n : R a b) * ⟨x, y⟩
  have hr : r = (z - w * ⟨x, y⟩) * star w := by
    have e : ((n : ℤ) : R a b) = w * star w := by
      rw [← algebraMap_norm_eq_mul_star]; rfl
    simp only [r, c, e]; ring
  have hN : r.norm = (z - w * ⟨x, y⟩).norm * n := by rw [hr, map_mul, QuadraticAlgebra.norm_star]
  have im : r.im = c.im - n * y := by simp [r]
  have re : r.re = c.re - n * x := by simp [r]
  have f := four_norm r
  have d := disc (a := a) (b := b)
  rw [im, re] at f
  have b1 : 4 * (c.im - n * y) ^ 2 ≤ n ^ 2 := by
    have := sq_le_sq' (abs_le.mp hy).1 (abs_le.mp hy).2; linarith
  have b2 : 4 * (2 * (c.re - n * x) + b * (c.im - n * y)) ^ 2 ≤ 4 * n ^ 2 := by
    have := sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2; nlinarith
  have b3 : (-(4 * a) - b ^ 2) * (c.im - n * y) ^ 2 ≤ 8 * (c.im - n * y) ^ 2 :=
    mul_le_mul_of_nonneg_right d.2 (sq_nonneg _)
  have : 4 * r.norm ≤ 3 * n ^ 2 := by linarith
  rw [hN] at this
  nlinarith

/-- Step 1: every ideal is principal. A nonzero element of smallest norm generates. -/
instance principal : IsPrincipalIdealRing (R a b) := ⟨fun I => by
  by_cases h : I = ⊥
  · exact ⟨0, by simp [h]⟩
  obtain ⟨w, hw, w0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  let P : ℕ → Prop := fun n => ∃ v ∈ I, v ≠ 0 ∧ v.norm.toNat = n
  classical
  have ex : ∃ n, P n := ⟨_, w, hw, w0, rfl⟩
  obtain ⟨v, hv, v0, hm⟩ := Nat.find_spec ex
  refine ⟨v, le_antisymm (fun z hz => ?_) (by simpa [Submodule.span_le] using hv)⟩
  obtain ⟨q, hq⟩ := division z v v0
  have mem : z - v * q ∈ I := I.sub_mem hz (I.mul_mem_right q hv)
  have : z - v * q = 0 := by
    by_contra ne
    have := Nat.find_min' ex ⟨_, mem, ne, rfl⟩
    have := norm_nonneg (z - v * q)
    omega
  exact Ideal.mem_span_singleton'.mpr ⟨q, by linear_combination -this⟩⟩

/-- Step 2: the exponent of an irreducible divisor of `u` in `u` is its exponent in `w ^ n`. -/
theorem powers {n : ℕ} {u v w : R a b} (h : u * v = w ^ n) (h0 : w ^ n ≠ 0)
    (cop : ∀ d, d ∣ u → d ∣ v → IsUnit d) : ∃ (e : (R a b)ˣ) (s : R a b), u = e * s ^ n := by
  classical
  let _ := UniqueFactorizationMonoid.strongNormalizationMonoid (α := R a b)
  have u0 : u ≠ 0 := by rintro rfl; exact h0 (by rw [← h, zero_mul])
  have v0 : v ≠ 0 := by rintro rfl; exact h0 (by rw [← h, mul_zero])
  open UniqueFactorizationMonoid in
  have count (p : R a b) : n ∣ (normalizedFactors u).count p := by
    by_cases hp : p ∈ normalizedFactors u
    · have np : p ∉ normalizedFactors v := fun hv =>
        (irreducible_of_normalized_factor p hp).not_isUnit
          (cop p (dvd_of_mem_normalizedFactors hp) (dvd_of_mem_normalizedFactors hv))
      have e := congrArg (Multiset.count p ∘ normalizedFactors) h
      simp only [Function.comp, normalizedFactors_mul u0 v0, normalizedFactors_pow,
        Multiset.count_add, Multiset.count_nsmul, Multiset.count_eq_zero_of_notMem np] at e
      exact ⟨_, e⟩
    · simp [Multiset.count_eq_zero_of_notMem hp]
  obtain ⟨t, ht⟩ := Multiset.exists_smul_of_dvd_count _ (fun p _ => count p)
  have as := UniqueFactorizationMonoid.prod_normalizedFactors u0
  rw [ht, Multiset.prod_nsmul] at as
  obtain ⟨e, he⟩ := as
  exact ⟨e, t.prod, by rw [← he, mul_comm]⟩

lemma unit_norm {z : R a b} : IsUnit z ↔ z.norm = 1 := by
  constructor
  · intro h
    have := h.map (QuadraticAlgebra.norm (R := ℤ) (a := a) (b := b))
    rcases Int.isUnit_iff.mp this with h | h
    · exact h
    · have := norm_nonneg z; omega
  · intro h
    have e := algebraMap_norm_eq_mul_star z
    rw [h, map_one] at e
    exact IsUnit.of_mul_eq_one _ e.symm
end

/-- Step 3 for `ℤ[ω]`: the solutions of `A² + 3B² = 4`. -/
lemma units_eisenstein (z : R (-1) (-1)) :
    IsUnit z ↔ z = 1 ∨ z = -1 ∨ z = ω ∨ z = -ω ∨ z = ω ^ 2 ∨ z = -ω ^ 2 := by
  rw [unit_norm]
  constructor
  · intro h
    have f := four_norm z
    rw [h] at f
    have i1 : z.im ≤ 1 := by nlinarith [sq_nonneg (2 * z.re + -1 * z.im)]
    have i2 : -1 ≤ z.im := by nlinarith [sq_nonneg (2 * z.re + -1 * z.im)]
    have r1 : z.re ≤ 1 := by nlinarith
    have r2 : -1 ≤ z.re := by nlinarith
    obtain ⟨x, y⟩ := z
    dsimp at *
    interval_cases x <;> interval_cases y <;> simp_all [QuadraticAlgebra.ext_iff, pow_two]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [norm_def, pow_two]

lemma units_gauss (z : R (-1) 0) : IsUnit z ↔ z = 1 ∨ z = -1 ∨ z = ω ∨ z = -ω := by
  rw [unit_norm]
  constructor
  · intro h
    rw [norm_def] at h
    have i1 : z.im ≤ 1 := by nlinarith [sq_nonneg z.re]
    have i2 : -1 ≤ z.im := by nlinarith [sq_nonneg z.re]
    have r1 : z.re ≤ 1 := by nlinarith
    have r2 : -1 ≤ z.re := by nlinarith
    obtain ⟨x, y⟩ := z
    dsimp at *
    interval_cases x <;> interval_cases y <;> simp_all [QuadraticAlgebra.ext_iff]
  · rintro (rfl | rfl | rfl | rfl) <;> simp [norm_def]

/-- For the last two rings the equation forces the second coordinate to be zero. -/
lemma units_small {a b : ℤ} [Good a b] (h7 : 7 ≤ -(4 * a) - b ^ 2) (z : R a b) :
    IsUnit z ↔ z = 1 ∨ z = -1 := by
  rw [unit_norm]
  constructor
  · intro h
    have f := four_norm z
    rw [h] at f
    have i : z.im = 0 := by
      by_contra ne
      have : 1 ≤ z.im ^ 2 := by have := sq_pos_of_ne_zero ne; omega
      nlinarith [sq_nonneg (2 * z.re + b * z.im)]
    rw [i] at f
    have : (z.re - 1) * (z.re + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with e | e
    · left; ext <;> simp [i]; omega
    · right; ext <;> simp [i]; omega
  · rintro (rfl | rfl) <;> simp [norm_def]

/-- The model `R a b` is the subring `ℤ[θ]` of the complex numbers, for `θ² = a + bθ`, `θ` not real. -/
theorem model {a b : ℤ} (θ : ℂ) (h : θ * θ = a • 1 + b • θ) (im : θ.im ≠ 0) :
    Function.Injective (lift ⟨θ, h⟩ : R a b →ₐ[ℤ] ℂ) ∧
      (lift ⟨θ, h⟩ : R a b →ₐ[ℤ] ℂ).range = Algebra.adjoin ℤ {θ} := by
  refine ⟨(lift_injective_iff h).mpr ?_, range_lift h⟩
  rw [LinearIndependent.pair_iff]
  intro s t e
  have e2 := congrArg Complex.im e
  have e1 := congrArg Complex.re e
  simp at e1 e2
  have t0 : t = 0 := by simpa [im] using e2
  subst t0
  exact ⟨by simpa using e1, rfl⟩

/-- The four generators satisfy the four equations. -/
theorem generators :
    (let θ : ℂ := ⟨-1 / 2, √3 / 2⟩; θ * θ = (-1 : ℤ) • 1 + (-1 : ℤ) • θ ∧ θ.im ≠ 0) ∧
    (Complex.I * Complex.I = (-1 : ℤ) • 1 + (0 : ℤ) • Complex.I ∧ Complex.I.im ≠ 0) ∧
    (let θ : ℂ := ⟨1 / 2, √7 / 2⟩; θ * θ = (-2 : ℤ) • 1 + (1 : ℤ) • θ ∧ θ.im ≠ 0) ∧
    (let θ : ℂ := ⟨0, √2⟩; θ * θ = (-2 : ℤ) • 1 + (0 : ℤ) • θ ∧ θ.im ≠ 0) := by
  have h3 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h7 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 7 by norm_num)
  have h2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  refine ⟨⟨?_, by simp⟩, ⟨by simp, by simp⟩, ⟨?_, by simp⟩, ⟨?_, by simp⟩⟩ <;>
    apply Complex.ext <;> simp <;> linarith

/-- nt.diophantine.factor.proof -/
theorem factor :
    (∀ a b : ℤ, Good a b → IsDomain (R a b) ∧ IsPrincipalIdealRing (R a b) ∧
      (∃ _ : IsDomain (R a b), UniqueFactorizationMonoid (R a b)) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ u v w : R a b, u * v = w ^ n → w ^ n ≠ 0 →
        (∀ d, d ∣ u → d ∣ v → IsUnit d) → ∃ (e : (R a b)ˣ) (s : R a b), u = e * s ^ n) ∧
    (∀ z : R (-1) (-1), IsUnit z ↔ z = 1 ∨ z = -1 ∨ z = ω ∨ z = -ω ∨ z = ω ^ 2 ∨ z = -ω ^ 2) ∧
    (∀ z : R (-1) 0, IsUnit z ↔ z = 1 ∨ z = -1 ∨ z = ω ∨ z = -ω) ∧
    (∀ z : R (-2) 1, IsUnit z ↔ z = 1 ∨ z = -1) ∧
    (∀ z : R (-2) 0, IsUnit z ↔ z = 1 ∨ z = -1) :=
  ⟨fun _ _ _ => ⟨inferInstance, inferInstance, ⟨inferInstance, inferInstance⟩,
      fun _ _ _ _ _ h h0 cop => powers h h0 cop⟩,
    units_eisenstein, units_gauss, units_small (by norm_num), units_small (by norm_num)⟩

end Arche.Lessons.Diophantine.Factor
