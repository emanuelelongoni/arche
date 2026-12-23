import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
Steps 2, 3 and 4 of `nt.finite-equations.stepanov.proof`: the polynomials
`f^ℓ ∑ (r_j + s_j h) X^{jp}` with `h = f^c`, their derivatives, and the linear equations for the
coefficients of the `r_j` and `s_j`.
-/

noncomputable section
open Finset Polynomial
open scoped Classical
namespace Arche.Lessons.FiniteEquations.StepanovFamily

variable {p : ℕ} [Fact p.Prime]

local notation "F" => ZMod p

/-- Step 2, modulo `X^p`: `r₀²f = s₀²f(0)`, if `∑ (r_j + s_j h) X^{jp} = 0`. -/
lemma firstTerm {f : F[X]} {c k J : ℕ} (hc : 2 * c + 1 = p) (hk : 2 * k + f.natDegree < p)
    {r s : ℕ → F[X]} (hr : (r 0).natDegree ≤ k) (hs : (s 0).natDegree ≤ k)
    (z : ∑ j ∈ range (J + 1), (r j + s j * f ^ c) * X ^ (j * p) = 0) :
    r 0 ^ 2 * f = s 0 ^ 2 * C (f.eval 0) := by
  have cut (u : ℕ → F[X]) : ∃ v, ∑ j ∈ range (J + 1), u j * X ^ (j * p) = u 0 + X ^ p * v :=
    ⟨∑ j ∈ range J, u (j + 1) * X ^ (j * p), by
      rw [sum_range_succ', zero_mul, pow_zero, mul_one, add_comm, mul_sum]
      congr 1
      exact sum_congr rfl fun j _ => by ring⟩
  obtain ⟨R, hR⟩ := cut r
  obtain ⟨T, hT⟩ := cut s
  -- `R = -Th` and `h²f = f^p = f(X^p)`
  have rel : r 0 + X ^ p * R = -((s 0 + X ^ p * T) * f ^ c) := by
    rw [← hR, ← hT, eq_neg_iff_add_eq_zero, sum_mul, ← sum_add_distrib, ← z]
    exact sum_congr rfl fun j _ => by ring
  have sq : (r 0 + X ^ p * R) ^ 2 * f = (s 0 + X ^ p * T) ^ 2 * f ^ p := by
    have fp : f ^ p = f ^ (2 * c + 1) := congrArg (f ^ ·) hc.symm
    rw [rel, fp]; ring
  obtain ⟨g, hg⟩ : ∃ g, f ^ p = C (f.eval 0) + X ^ p * g := by
    refine ⟨expand F p f.divX, ?_⟩
    rw [← ZMod.expand_card]
    conv_lhs => rw [← divX_mul_X_add f]
    rw [map_add, map_mul, expand_X, expand_C, ← coeff_zero_eq_eval_zero]
    ring
  have d : X ^ p ∣ r 0 ^ 2 * f - s 0 ^ 2 * C (f.eval 0) := by
    rw [hg] at sq
    refine ⟨(s 0) ^ 2 * g + (2 * s 0 * T + X ^ p * T ^ 2) * (C (f.eval 0) + X ^ p * g) -
      (2 * r 0 * R + X ^ p * R ^ 2) * f, ?_⟩
    linear_combination sq
  refine sub_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt d ?_)
  rw [natDegree_X_pow]
  refine lt_of_le_of_lt ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) hk
  · exact natDegree_mul_le.trans (add_le_add (natDegree_pow_le_of_le 2 hr) le_rfl)
  · exact (natDegree_mul_C_le _ _).trans ((natDegree_pow_le_of_le 2 hs).trans (Nat.le_add_right _ _))

/-- Step 2: `r₀²f` has odd degree or is `0`, and `s₀²f(0)` has even degree or is `0`. -/
lemma parity {f r s : F[X]} (odd : Odd f.natDegree) (h0 : f.eval 0 ≠ 0)
    (e : r ^ 2 * f = s ^ 2 * C (f.eval 0)) : r = 0 ∧ s = 0 := by
  have f0 : f ≠ 0 := by rintro rfl; simp at h0
  have r0 : r = 0 := by
    by_contra r0
    have s0 : s ≠ 0 := by
      rintro rfl
      rw [zero_pow two_ne_zero, zero_mul] at e
      exact mul_ne_zero (pow_ne_zero 2 r0) f0 e
    have := congrArg natDegree e
    rw [natDegree_mul (pow_ne_zero 2 r0) f0, natDegree_mul_C h0, natDegree_pow, natDegree_pow] at this
    obtain ⟨m, hm⟩ := odd
    omega
  refine ⟨r0, ?_⟩
  rw [r0, zero_pow two_ne_zero, zero_mul] at e
  exact pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp e.symm).resolve_right (C_ne_zero.mpr h0))

/-- Step 2. If the `r_j`, `s_j` have degree at most `k` and are not all `0`, then
`∑ (r_j + s_j h) X^{jp} ≠ 0`. The division by a power of `X^p` is an induction on `J`. -/
lemma independent {f : F[X]} {c k : ℕ} (odd : Odd f.natDegree) (h0 : f.eval 0 ≠ 0)
    (hc : 2 * c + 1 = p) (hk : 2 * k + f.natDegree < p) (J : ℕ) (r s : ℕ → F[X])
    (hr : ∀ j, (r j).natDegree ≤ k) (hs : ∀ j, (s j).natDegree ≤ k)
    (z : ∑ j ∈ range J, (r j + s j * f ^ c) * X ^ (j * p) = 0) : ∀ j < J, r j = 0 ∧ s j = 0 := by
  induction J generalizing r s with
  | zero => intro j hj; omega
  | succ J ih =>
    have first := parity odd h0 (firstTerm hc hk (hr 0) (hs 0) z)
    have rest : ∑ j ∈ range J, (r (j + 1) + s (j + 1) * f ^ c) * X ^ (j * p) = 0 := by
      rw [sum_range_succ', first.1, first.2, zero_mul, zero_add, zero_mul, add_zero] at z
      have : (X ^ p : F[X]) * ∑ j ∈ range J, (r (j + 1) + s (j + 1) * f ^ c) * X ^ (j * p) = 0 := by
        rw [mul_sum, ← z]
        exact sum_congr rfl fun j _ => by ring
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero p X_ne_zero)
    intro j hj
    cases j with
    | zero => exact first
    | succ j => exact ih _ _ (fun j => hr (j + 1)) (fun j => hs (j + 1)) rest j (by omega)

/-- `u ↦ mf'u + fu'`. -/
def step (f : F[X]) (m : ℕ) : F[X] →ₗ[F] F[X] :=
  LinearMap.mulLeft F ((m : F[X]) * derivative f) + LinearMap.mulLeft F f ∘ₗ derivative

lemma step_apply (f : F[X]) (m : ℕ) (u : F[X]) :
    step f m u = m * derivative f * u + f * derivative u := by simp [step, mul_assoc]

/-- The polynomials `r_{j,i}` (for `e = 0`) and `s_{j,i}` (for `e = c`) of step 3. They depend linearly
on `r_j` and `s_j`. -/
def iter (f : F[X]) (ℓ e : ℕ) : ℕ → (F[X] →ₗ[F] F[X])
  | 0 => LinearMap.id
  | i + 1 => step f (ℓ - i + e) ∘ₗ iter f ℓ e i

/-- Step 3: `(f^m u X^{jp})' = f^{m-1}(mf'u + fu')X^{jp}`. -/
lemma derivative_term (f u : F[X]) (m j : ℕ) :
    derivative (f ^ (m + 1) * u * X ^ (j * p)) = f ^ m * step f (m + 1) u * X ^ (j * p) := by
  have x : derivative (X ^ (j * p) : F[X]) = 0 := by
    rw [derivative_X_pow, Nat.cast_mul, CharP.cast_eq_zero F p, mul_zero, C_0, zero_mul]
  rw [derivative_mul, x, mul_zero, add_zero, derivative_mul, derivative_pow_succ, step_apply]
  push_cast
  rw [map_add, map_natCast, map_one]
  ring

/-- Step 3. The `i`-th derivative of `f^ℓ ∑ (r_j + s_j h) X^{jp}`. -/
lemma derivatives (f : F[X]) (ℓ c J : ℕ) (r s : ℕ → F[X]) {i : ℕ} (hi : i ≤ ℓ) :
    derivative^[i] (f ^ ℓ * ∑ j ∈ range J, (r j + s j * f ^ c) * X ^ (j * p)) =
      f ^ (ℓ - i) * ∑ j ∈ range J, (iter f ℓ 0 i (r j) + iter f ℓ c i (s j) * f ^ c) * X ^ (j * p) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨m, hm⟩ : ∃ m, ℓ - i = m + 1 := ⟨ℓ - i - 1, by omega⟩
    rw [Function.iterate_succ_apply', ih (by omega), hm, show ℓ - (i + 1) = m by omega, mul_sum, mul_sum,
      derivative_sum]
    refine sum_congr rfl fun j _ => ?_
    have split (u v : F[X]) : f ^ (m + 1) * ((u + v * f ^ c) * X ^ (j * p)) =
        f ^ (m + 1) * u * X ^ (j * p) + f ^ (m + c + 1) * v * X ^ (j * p) := by ring
    rw [split, derivative_add, derivative_term, derivative_term]
    simp only [iter, LinearMap.comp_apply, hm, add_zero, show m + 1 + c = m + c + 1 by omega]
    ring

/-- Step 3: the degree grows by at most `d - 1`. -/
lemma degree_step (f u : F[X]) (m : ℕ) :
    (step f m u).natDegree ≤ u.natDegree + (f.natDegree - 1) := by
  rw [step_apply]
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · have h₁ := natDegree_mul_le (p := (m : F[X]) * derivative f) (q := u)
    have h₂ := natDegree_mul_le (p := (m : F[X])) (q := derivative f)
    have h₃ := natDegree_derivative_le f
    rw [natDegree_natCast] at h₂
    omega
  · by_cases h : u.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero h, derivative_C, mul_zero, natDegree_zero]; exact Nat.zero_le _
    · have h₁ := natDegree_mul_le (p := f) (q := derivative u)
      have h₂ := natDegree_derivative_le u
      omega

lemma degree_iter (f u : F[X]) (ℓ e i : ℕ) :
    (iter f ℓ e i u).natDegree ≤ u.natDegree + i * (f.natDegree - 1) := by
  induction i with
  | zero => simp [iter]
  | succ i ih =>
    have h := degree_step f (iter f ℓ e i u) (ℓ - i + e)
    rw [iter, LinearMap.comp_apply, Nat.succ_mul]
    omega

/-- Step 4, the number of the equations: `∑ (k + i(d-1) + J) ≤ ℓ(k + J) + dℓ²/2`. -/
lemma equations (k d J ℓ : ℕ) :
    2 * ∑ i ∈ range ℓ, (k + i * (d - 1) + J) ≤ 2 * (ℓ * (k + J)) + d * ℓ ^ 2 := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [sum_range_succ, mul_add]
    have : ℓ * (d - 1) ≤ ℓ * d := Nat.mul_le_mul_left ℓ (Nat.sub_le d 1)
    have e : 2 * ((ℓ + 1) * (k + J)) + d * (ℓ + 1) ^ 2 =
        (2 * (ℓ * (k + J)) + d * ℓ ^ 2) + 2 * (k + J) + 2 * (ℓ * d) + d := by ring
    rw [e]
    linarith

/-- Step 4. There are more unknowns than equations: the `r_j`, `s_j` can be chosen, not all `0`, such
that `∑ (r_{j,i} + ηs_{j,i})X^j = 0` for all `i < ℓ`. The condition is `J(2k - ℓ) > ℓk + dℓ²/2`. -/
lemma choice (f : F[X]) (ℓ c k J : ℕ) (η : F)
    (hJ : 2 * (ℓ * k) + f.natDegree * ℓ ^ 2 + 2 * (J * ℓ) < 4 * (J * k)) :
    ∃ r s : ℕ → F[X], (∀ j, (r j).natDegree ≤ k) ∧ (∀ j, (s j).natDegree ≤ k) ∧
      (∃ j < J, ¬ (r j = 0 ∧ s j = 0)) ∧
      ∀ i < ℓ, ∑ j ∈ range J, (iter f ℓ 0 i (r j) + C η * iter f ℓ c i (s j)) * X ^ j = 0 := by
  have : Module.Finite F (degreeLT F (k + 1)) := Module.Finite.equiv (degreeLTEquiv F (k + 1)).symm
  let V := Fin J → degreeLT F (k + 1)
  let P (i : ℕ) : V × V →ₗ[F] F[X] := ∑ j : Fin J, LinearMap.mulRight F (X ^ (j : ℕ)) ∘ₗ
    (iter f ℓ 0 i ∘ₗ (degreeLT F (k + 1)).subtype ∘ₗ LinearMap.proj j ∘ₗ LinearMap.fst F V V +
      LinearMap.mulLeft F (C η) ∘ₗ iter f ℓ c i ∘ₗ (degreeLT F (k + 1)).subtype ∘ₗ LinearMap.proj j ∘ₗ
        LinearMap.snd F V V)
  have P_apply (i : ℕ) (v : V × V) : P i v = ∑ j : Fin J,
      (iter f ℓ 0 i (v.1 j) + C η * iter f ℓ c i (v.2 j)) * X ^ (j : ℕ) := by
    simp [P, LinearMap.sum_apply]; rfl
  let L : V × V →ₗ[F] ((i : Fin ℓ) → Fin (k + i * (f.natDegree - 1) + J) → F) :=
    LinearMap.pi fun i => LinearMap.pi fun n => lcoeff F n ∘ₗ P i
  have rank : Module.finrank F ((i : Fin ℓ) → Fin (k + i * (f.natDegree - 1) + J) → F) <
      Module.finrank F (V × V) := by
    have e : Module.finrank F (degreeLT F (k + 1)) = k + 1 := by
      rw [(degreeLTEquiv F (k + 1)).finrank_eq, Module.finrank_fin_fun]
    rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    simp only [Module.finrank_fin_fun, e, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have := equations k f.natDegree J ℓ
    rw [Finset.sum_range] at this
    nlinarith
  obtain ⟨v, hv, v0⟩ := (Submodule.ne_bot_iff _).mp (LinearMap.ker_ne_bot_of_finrank_lt (f := L) rank)
  have small (u : degreeLT F (k + 1)) : (u : F[X]).natDegree ≤ k := by
    by_cases h : (u : F[X]) = 0
    · rw [h, natDegree_zero]; exact Nat.zero_le _
    · exact Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt h).mpr (mem_degreeLT.mp u.2))
  let r (j : ℕ) : F[X] := if h : j < J then v.1 ⟨j, h⟩ else 0
  let s (j : ℕ) : F[X] := if h : j < J then v.2 ⟨j, h⟩ else 0
  have hr (j : Fin J) : r j = v.1 j := by simp [r]
  have hs (j : Fin J) : s j = v.2 j := by simp [s]
  have dr (j : ℕ) : (r j).natDegree ≤ k := by
    by_cases h : j < J
    · simpa [r, h] using small (v.1 ⟨j, h⟩)
    · simp [r, h]
  have ds (j : ℕ) : (s j).natDegree ≤ k := by
    by_cases h : j < J
    · simpa [s, h] using small (v.2 ⟨j, h⟩)
    · simp [s, h]
  refine ⟨r, s, dr, ds, ?_, fun i hi => ?_⟩
  · by_contra none
    push Not at none
    refine v0 (Prod.ext (funext fun j => Subtype.ext ?_) (funext fun j => Subtype.ext ?_))
    · rw [← hr j]; exact (none j j.2).1
    · rw [← hs j]; exact (none j j.2).2
  · have sum : ∑ j ∈ range J, (iter f ℓ 0 i (r j) + C η * iter f ℓ c i (s j)) * X ^ j = P i v := by
      rw [P_apply, Finset.sum_range]
      exact sum_congr rfl fun j _ => by rw [hr, hs]
    ext n
    rw [coeff_zero]
    by_cases hn : n < k + i * (f.natDegree - 1) + J
    · have := congrFun (congrFun (LinearMap.mem_ker.mp hv) ⟨i, hi⟩) ⟨n, hn⟩
      rw [sum]; exact this
    · refine coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le ?_ (not_lt.mp hn))
      by_cases J0 : J = 0
      · subst J0; simp at hJ
      refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := k + i * (f.natDegree - 1) + (J - 1))
        fun j hj => ?_) (by omega)
      have hj := mem_range.mp hj
      refine natDegree_mul_le.trans (add_le_add ?_ (by rw [natDegree_X_pow]; omega))
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (degree_iter _ _ _ _ _).trans (Nat.add_le_add_right (dr j) _)
      · exact (natDegree_C_mul_le _ _).trans ((degree_iter _ _ _ _ _).trans (Nat.add_le_add_right (ds j) _))

end Arche.Lessons.FiniteEquations.StepanovFamily
