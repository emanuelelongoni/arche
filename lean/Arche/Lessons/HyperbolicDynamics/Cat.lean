import Mathlib.Tactic
import Arche.Lessons.HyperbolicDynamics.Toral
import Arche.Lessons.HyperbolicDynamics.Zeta

namespace Arche.Lessons.HyperbolicDynamics.Cat
open Function Set Matrix
open Zeta (σ σ_iter Shift)
open Toral (T tor lin R)
noncomputable section

def A : Matrix (Fin 2) (Fin 2) ℤ := !![2,1;1,1]

lemma A_det : A.det = 1 ∨ A.det = -1 := Or.inl (by simp [A, det_fin_two])

/-- The larger eigenvalue. -/
def μ : ℝ := (3 + √5)/2

lemma μ_eq : μ^2 - 3*μ + 1 = 0 := by
  have := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  unfold μ; nlinarith
lemma μ_gt : 1 < μ := by
  have := Real.sqrt_nonneg 5
  unfold μ; linarith
lemma μ_pos : 0 < μ := one_pos.trans μ_gt
lemma μ_sum : μ + μ⁻¹ = 3 := by
  have := μ_pos.ne'
  field_simp; linarith [μ_eq]

/-- Step 1: the eigenvalues are `μ` and `1/μ`. -/
lemma charpoly : (R A).charpoly = (Polynomial.X - Polynomial.C μ) * (Polynomial.X - Polynomial.C μ⁻¹) := by
  have h1 : Polynomial.C μ + Polynomial.C μ⁻¹ = (3 : Polynomial ℝ) := by
    rw [← Polynomial.C_add, μ_sum]; rfl
  have h2 : Polynomial.C μ * Polynomial.C μ⁻¹ = (1 : Polynomial ℝ) := by
    rw [← Polynomial.C_mul, mul_inv_cancel₀ μ_pos.ne']; rfl
  have t : (R A).trace = 3 := by simp [A, trace_fin_two]; norm_num
  have d : (R A).det = 1 := by simp [A, det_fin_two]; norm_num
  rw [charpoly_fin_two, t, d]
  have h3 : Polynomial.C (3:ℝ) = (3 : Polynomial ℝ) := rfl
  rw [h3, map_one]
  linear_combination Polynomial.X * h1 - h2

lemma hyp : Hyperbolic (lin A A_det) := by
  intro ν hν
  have c : ((lin A A_det : Toral.V 2 ≃L[ℝ] Toral.V 2) : Toral.V 2 →L[ℝ] Toral.V 2).toLinearMap =
    (R A).mulVecLin := rfl
  rw [c, Matrix.charpoly_mulVecLin, charpoly] at hν
  simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, mul_eq_zero,
    sub_eq_zero] at hν
  have g := μ_gt
  rcases hν with h|h <;> rw [h]
  · simp only [Complex.coe_algebraMap, Complex.norm_real, Real.norm_eq_abs, abs_of_pos μ_pos]
    exact g.ne'
  · simp only [Complex.coe_algebraMap, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr μ_pos)]
    exact (inv_lt_one_of_one_lt₀ g).ne

/-- Step 1: `det (A^k - I) = (μ^k - 1)(μ^(-k) - 1)`. -/
lemma det_eq (k : ℕ) : ((A^k-1).det : ℝ) = (μ^k - 1) * ((μ⁻¹)^k - 1) := by
  have sp : (R A).charpoly.Splits := by
    rw [charpoly]; exact (Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)
  have h := Matrix.det_aeval_eq_prod_roots_charpoly_of_splits sp (Polynomial.X^k - 1)
  have r : (R A).charpoly.roots = {μ, μ⁻¹} := by
    rw [charpoly, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  rw [r] at h
  have e : Polynomial.aeval (R A) (Polynomial.X^k - 1 : Polynomial ℝ) = R (A^k-1) := by
    rw [map_sub, map_pow, Polynomial.aeval_X, map_one, R, R, Matrix.map_sub _ (map_sub _),
      Matrix.map_pow, Matrix.map_one _ (map_zero _) (map_one _)]
  rw [e, Toral.R_det] at h
  simpa using h

/-- The number of points with `f^k x = x`. -/
def N (k : ℕ) : ℕ := {x : T 2 | (tor A)^[k] x = x}.ncard

lemma N_natAbs {k : ℕ} (hk : 1 ≤ k) : N k = (A^k-1).det.natAbs := by
  rw [N, ncard, Toral.count A_det hyp hk]; rfl

/-- Step 1: the numbers of periodic points. -/
theorem numbers {k : ℕ} (hk : 1 ≤ k) : (N k : ℝ) = μ^k + (μ⁻¹)^k - 2 := by
  have p : 1 < μ^k := one_lt_pow₀ μ_gt (by omega)
  have q : (μ⁻¹)^k < 1 := pow_lt_one₀ (inv_pos.mpr μ_pos).le (inv_lt_one_of_one_lt₀ μ_gt) (by omega)
  have m : μ^k * (μ⁻¹)^k = 1 := by rw [← mul_pow, mul_inv_cancel₀ μ_pos.ne', one_pow]
  have neg : ((A^k-1).det : ℝ) < 0 := by rw [det_eq]; nlinarith
  rw [N_natAbs hk, ← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs, abs_of_neg neg, det_eq]
  linear_combination -m

lemma N1 : N 1 = 1 := by rw [N_natAbs le_rfl]; decide +kernel
lemma N2 : N 2 = 5 := by rw [N_natAbs (by norm_num)]; decide +kernel
lemma N3 : N 3 = 16 := by rw [N_natAbs (by norm_num)]; decide +kernel

open PowerSeries in
/-- Step 2: the zeta function, cleared of denominators. -/
lemma cleared : (exp ℂ).subst (Zeta.series fun k => (N k : ℂ)) * (1 - 3*X + X^2) = (1-X)^2 := by
  let E (a : ℕ → ℂ) := (exp ℂ).subst (Zeta.series a)
  have add (a b : ℕ → ℂ) : E (fun k => a k + b k) = E a * E b := by
    have : Zeta.series (fun k => a k + b k) = Zeta.series a + Zeta.series b := by
      ext; simp [Zeta.series, mul_add]
    change (exp ℂ).subst _ = _
    rw [this, subst_exp_add (HasSubst.of_constantCoeff_zero' (Zeta.series_zero _))
      (HasSubst.of_constantCoeff_zero' (Zeta.series_zero _))]
  let m : ℂ := μ
  let m' : ℂ := (μ⁻¹ : ℝ)
  have split : E (fun k => (N k : ℂ) + ((1:ℂ)^k + 1^k)) = E (fun k => m^k + m'^k) := by
    change (exp ℂ).subst _ = (exp ℂ).subst _
    congr 1
    ext k
    rcases k with _|k
    · simp [Zeta.series]
    · have : (N (k+1) : ℂ) = m^(k+1) + m'^(k+1) - 2 := by
        have h := congrArg (fun x : ℝ => (x:ℂ)) (numbers (k := k+1) (by omega))
        simp only [m, m']
        push_cast at h ⊢
        exact h
      simp only [Zeta.series, coeff_mk, this]
      ring
  rw [add, add, add] at split
  have o := Zeta.one 1
  have a := Zeta.one m
  have b := Zeta.one m'
  have s : C m + C m' = (3 : PowerSeries ℂ) := by
    rw [← map_add, show m + m' = 3 by simp only [m, m']; exact_mod_cast μ_sum]
    exact map_ofNat (C (R := ℂ)) 3
  have p : C m * C m' = (1 : PowerSeries ℂ) := by
    rw [← map_mul, show m * m' = 1 by
      simp only [m, m']; exact_mod_cast mul_inv_cancel₀ μ_pos.ne', map_one]
  rw [map_one, one_mul] at o
  change E _ * _ = 1 at o a b
  change E (fun k => (N k : ℂ)) * _ = _
  have den : (1 - 3*X + X^2 : PowerSeries ℂ) = (1 - C m * X) * (1 - C m' * X) := by
    linear_combination X * s - X^2 * p
  rw [den]
  generalize E (fun k => (N k : ℂ)) = e at *
  generalize E (fun k => (1:ℂ)^k) = e1 at *
  generalize E (fun k => m^k) = e2 at *
  generalize E (fun k => m'^k) = e3 at *
  generalize (1 - C m * X : PowerSeries ℂ) = u at *
  generalize (1 - C m' * X : PowerSeries ℂ) = v at *
  generalize (1 - X : PowerSeries ℂ) = w at *
  calc e*(u*v) = (e*(e1*e1))*(u*v)*w^2 := by
        rw [show (e*(e1*e1))*(u*v)*w^2 = e*(u*v)*(e1*w)^2 by ring, o]; ring
    _ = (e2*u)*(e3*v)*w^2 := by rw [split]; ring
    _ = w^2 := by rw [a, b]; ring

open PowerSeries in
/-- Step 3: the zeta function of a shift of finite type is not this function. -/
lemma no_shift {r : ℕ} (M : Matrix (Fin r) (Fin r) ℕ) (hM : ∀ i j, M i j = 0 ∨ M i j = 1)
    (e : T 2 ≃ Shift M) (he : ∀ x, (e (tor A x) : ℤ → Fin r) = σ (e x)) : False := by
  have it (k : ℕ) (x : T 2) : (e ((tor A)^[k] x) : ℤ → Fin r) = σ^[k] (e x) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', he, ih, iterate_succ_apply']
  have same (k : ℕ) : N k = Zeta.N M k := by
    refine ncard_congr (fun x _ => (e x : ℤ → Fin r)) ?_ ?_ ?_
    · intro x hx
      exact ⟨(e x).2, by rw [← it, show (tor A)^[k] x = x from hx]⟩
    · intro x y _ _ h
      exact e.injective (Subtype.ext h)
    · rintro s ⟨hs,h⟩
      refine ⟨e.symm ⟨s,hs⟩, ?_, by simp⟩
      apply e.injective
      apply Subtype.ext
      rw [it]; simpa using h
  have z := (Zeta.zeta M hM).2
  simp_rw [← same] at z
  have c := cleared
  rw [z] at c
  let P : Polynomial ℂ := (1 - (Polynomial.X : Polynomial ℂ) • M.map fun m => (m : Polynomial ℂ)).det
  have hP : (P : PowerSeries ℂ) =
      Matrix.det (1 - (X : PowerSeries ℂ) • M.map fun m => (m : PowerSeries ℂ)) := by
    change Polynomial.coeToPowerSeries.ringHom (R := ℂ) P = _
    rw [RingHom.map_det]
    congr 1
    ext i j : 1
    have cast (m : ℕ) : (((m : Polynomial ℂ)) : PowerSeries ℂ) = m :=
      map_natCast (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) m
    by_cases h : i = j <;> simp [Matrix.map_apply, h, cast]
  rw [← hP] at c
  have P0 : constantCoeff (P : PowerSeries ℂ) ≠ 0 := by
    intro h
    have := congrArg constantCoeff c
    rw [map_mul, PowerSeries.constantCoeff_inv, h] at this
    simp at this
  have c' : (1 - 3*X + X^2 : PowerSeries ℂ) = (1-X)^2 * (P : PowerSeries ℂ) := by
    rw [← c, mul_comm _ (1 - 3*X + X^2 : PowerSeries ℂ), mul_assoc, PowerSeries.inv_mul_cancel _ P0,
      mul_one]
  have pol : (1 - Polynomial.C 3*Polynomial.X + Polynomial.X^2 : Polynomial ℂ) = (1-Polynomial.X)^2 * P := by
    apply Polynomial.coe_injective
    push_cast
    rw [← c']
    congr 3
  have := congrArg (Polynomial.eval 1) pol
  norm_num at this

/-- x.top.hyperbolic-dynamics.cat.solution. (a) The numbers of periodic points; (b) the zeta function
is `(1-z)²/(1-3z+z²)`; (c) `f` is not conjugate to any shift of finite type. -/
theorem solution :
    ((∀ k, 1 ≤ k → (N k : ℝ) = ((3+√5)/2)^k + (((3+√5)/2)⁻¹)^k - 2) ∧ N 1 = 1 ∧ N 2 = 5 ∧ N 3 = 16) ∧
    (PowerSeries.exp ℂ).subst (Zeta.series fun k => (N k : ℂ)) =
      (1 - PowerSeries.X)^2 * (1 - 3*PowerSeries.X + PowerSeries.X^2)⁻¹ ∧
    ¬ ∃ (r : ℕ) (M : Matrix (Fin r) (Fin r) ℕ), (∀ i j, M i j = 0 ∨ M i j = 1) ∧
      ∃ h : T 2 ≃ₜ Shift M, ∀ x, (h (tor A x) : ℤ → Fin r) = σ (h x) := by
  refine ⟨⟨fun k => numbers, N1, N2, N3⟩, ?_, ?_⟩
  · rw [← cleared, mul_assoc, PowerSeries.mul_inv_cancel, mul_one]
    simp
  · rintro ⟨r,M,hM,h,hh⟩
    exact no_shift M hM h.toEquiv hh

/-- top.hyperbolic-dynamics.toral, the example: `0` is the only fixed point, and four points have
the least period 2. -/
theorem example_two : {x : T 2 | tor A x = x} = {0} ∧
    {x : T 2 | minimalPeriod (tor A) x = 2}.ncard = 4 := by
  have f1 : {x : T 2 | tor A x = x} = {0} := by
    obtain ⟨a,ha⟩ := ncard_eq_one.mp N1
    have : (0 : T 2) ∈ {x : T 2 | (tor A)^[1] x = x} := map_zero (tor A)
    rw [ha] at this
    rw [mem_singleton_iff.mp this]
    exact ha
  refine ⟨f1, ?_⟩
  have e : {x : T 2 | minimalPeriod (tor A) x = 2} = {x : T 2 | (tor A)^[2] x = x} \ {0} := by
    ext x
    rw [mem_sdiff, ← f1]
    constructor
    · intro h
      refine ⟨by have := iterate_minimalPeriod (f := tor A) (x := x); rwa [h] at this, fun h1 => ?_⟩
      have := minimalPeriod_eq_one_iff_isFixedPt.mpr h1
      rw [show minimalPeriod (tor A) x = 2 from h] at this
      omega
    · rintro ⟨h,h1⟩
      exact minimalPeriod_eq_prime (p := 2) (hp := ⟨Nat.prime_two⟩) h h1
  have fin : {x : T 2 | (tor A)^[2] x = x}.Finite := finite_of_ncard_pos (by
    change 0 < N 2; rw [N2]; norm_num)
  rw [e, ncard_sdiff_singleton_of_mem (by
    change (tor A)^[2] 0 = 0
    exact iterate_fixed (map_zero _) 2)]
  change N 2 - 1 = 4
  rw [N2]

end
end Arche.Lessons.HyperbolicDynamics.Cat
