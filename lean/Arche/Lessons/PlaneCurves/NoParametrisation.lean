import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic

namespace Arche.Lessons.PlaneCurves.NoParametrisation

open Polynomial Matrix

variable {k : Type*} [Field k]

/-- The gradient of `F` along the curve `γ`. -/
noncomputable def grad (F : MvPolynomial (Fin 3) k) (γ : Fin 3 → k[X]) : Fin 3 → k[X] :=
  fun i => MvPolynomial.aeval γ (MvPolynomial.pderiv i F)

/-- The derivative of the curve. -/
noncomputable def vel (γ : Fin 3 → k[X]) : Fin 3 → k[X] := fun i => derivative (γ i)

/-- Euler's formula along the curve. -/
lemma dot_grad {F : MvPolynomial (Fin 3) k} {d : ℕ} (hF : F.IsHomogeneous d)
    {γ : Fin 3 → k[X]} (h0 : MvPolynomial.aeval γ F = 0) : γ ⬝ᵥ grad F γ = 0 := by
  have h := congrArg (MvPolynomial.aeval γ) hF.sum_X_mul_pderiv
  simpa [h0, dotProduct, grad] using h

/-- The chain rule. -/
lemma chain (F : MvPolynomial (Fin 3) k) (γ : Fin 3 → k[X]) :
    derivative (MvPolynomial.aeval γ F) = vel γ ⬝ᵥ grad F γ := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [dotProduct, grad, vel, Polynomial.algebraMap_eq]
  | add p q hp hq =>
    simp only [map_add, hp, hq, dotProduct, grad, ← Finset.sum_add_distrib, mul_add]
  | mul_X p i hp =>
    rw [map_mul, derivative_mul, hp]
    simp only [dotProduct, grad, vel, Fin.sum_univ_three, Derivation.leibniz,
      MvPolynomial.pderiv_X, map_add, smul_eq_mul, map_mul, MvPolynomial.aeval_X]
    fin_cases i <;> simp <;> ring

lemma eval_grad (F : MvPolynomial (Fin 3) k) (γ : Fin 3 → k[X]) (t : k) (i : Fin 3) :
    (grad F γ i).eval t =
      MvPolynomial.eval (fun j => (γ j).eval t) (MvPolynomial.pderiv i F) := by
  have := MvPolynomial.map_aeval γ (evalRingHom t) (MvPolynomial.pderiv i F)
  simp only [coe_evalRingHom] at this
  rw [grad, this, MvPolynomial.eval]
  congr 1
  ext <;> simp

/-- Both vectors are perpendicular to the gradient, so their cross product is parallel to it. -/
lemma parallel {γ δ g : Fin 3 → k[X]} (h1 : γ ⬝ᵥ g = 0) (h2 : δ ⬝ᵥ g = 0) (i j : Fin 3) :
    (γ ⨯₃ δ) i * g j = (γ ⨯₃ δ) j * g i := by
  simp only [dotProduct, Fin.sum_univ_three] at h1 h2
  simp only [cross_apply]
  fin_cases i <;> fin_cases j <;> simp <;> first
    | linear_combination δ 0 * h1 - γ 0 * h2
    | linear_combination γ 0 * h2 - δ 0 * h1
    | linear_combination δ 1 * h1 - γ 1 * h2
    | linear_combination γ 1 * h2 - δ 1 * h1
    | linear_combination δ 2 * h1 - γ 2 * h2
    | linear_combination γ 2 * h2 - δ 2 * h1

/-- A quotient of polynomials in lowest terms. -/
lemma exists_reduced (a : k[X]) {b : k[X]} (hb : b ≠ 0) :
    ∃ p n m : k[X], IsCoprime n m ∧ a = p * n ∧ b = p * m := by
  classical
  obtain ⟨n, hn⟩ := EuclideanDomain.gcd_dvd_left a b
  obtain ⟨m, hm⟩ := EuclideanDomain.gcd_dvd_right a b
  refine ⟨_, n, m, ?_, hn, hm⟩
  have h0 : EuclideanDomain.gcd a b ≠ 0 := by intro h; rw [h, zero_mul] at hm; exact hb hm
  refine ⟨EuclideanDomain.gcdA a b, EuclideanDomain.gcdB a b, mul_left_cancel₀ h0 ?_⟩
  have := EuclideanDomain.gcd_eq_gcd_ab a b
  linear_combination -this - EuclideanDomain.gcdA a b * hn - EuclideanDomain.gcdB a b * hm

/-- Step 1. The quotient of the two parallel vectors has no pole, so it is a polynomial. -/
lemma exists_factor [IsAlgClosed k] {N g : Fin 3 → k[X]}
    (hp : ∀ i j, N i * g j = N j * g i) (hg : ∀ t, ∃ i, (g i).eval t ≠ 0) :
    ∃ h : k[X], ∀ i, N i = h * g i := by
  obtain ⟨j, hj⟩ := hg 0
  have hj0 : g j ≠ 0 := by rintro h; simp [h] at hj
  obtain ⟨p, n, m, hu, hn, hm⟩ := exists_reduced (N j) hj0
  have hp0 : p ≠ 0 := by rintro rfl; exact hj0 (by simpa using hm)
  have hng (i) : n * g i = m * N i := by
    apply mul_left_cancel₀ hp0
    linear_combination g i * hn.symm - N i * hm.symm + hp j i
  have hm1 (i) : m ∣ g i := hu.symm.dvd_of_dvd_mul_left ⟨N i, hng i⟩
  -- a zero of the denominator would be a common zero of the gradient
  have hdeg : m.degree = 0 := by
    by_contra hc
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root m hc
    obtain ⟨i, hi⟩ := hg t
    exact hi (ht.dvd (hm1 i))
  obtain ⟨c, hc⟩ : ∃ c, m = C c := ⟨_, eq_C_of_degree_eq_zero hdeg⟩
  have hc0 : c ≠ 0 := by rintro rfl; simp [hc] at hdeg
  refine ⟨C c⁻¹ * n, fun i => ?_⟩
  rw [mul_assoc, hng i, hc, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc0, C_1, one_mul]

/-- The coefficient of `t ^ (m e)` in a form of degree `m` along the curve is the value of the
form at the vector of the leading coefficients. -/
lemma coeff_form {G : MvPolynomial (Fin 3) k} {m e : ℕ} (hG : G.IsHomogeneous m)
    {γ : Fin 3 → k[X]} (he : ∀ i, (γ i).natDegree ≤ e) :
    (MvPolynomial.aeval γ G).coeff (m * e) = MvPolynomial.eval (fun i => (γ i).coeff e) G := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', MvPolynomial.eval_eq', ← lcoeff_apply, map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [lcoeff_apply]
  have hm : s 0 + s 1 + s 2 = m := by
    have := hG (MvPolynomial.mem_support_iff.1 hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using this
  have hp (i : Fin 3) : (γ i ^ s i).natDegree ≤ s i * e :=
    natDegree_pow_le.trans (Nat.mul_le_mul_left _ (he i))
  have hq (i : Fin 3) : (γ i ^ s i).coeff (s i * e) = (γ i).coeff e ^ s i :=
    coeff_pow_of_natDegree_le (he i)
  rw [Polynomial.algebraMap_eq, coeff_C_mul]
  simp only [Fin.prod_univ_three]
  rw [← hm, add_mul, add_mul, coeff_mul_add_eq_of_natDegree_le
    (natDegree_mul_le.trans (Nat.add_le_add (hp 0) (hp 1))) (hp 2),
    coeff_mul_add_eq_of_natDegree_le (hp 0) (hp 1), hq, hq, hq]

/-- The terms with `t ^ (2e-1)` cancel. -/
lemma cross_degree {u v : k[X]} {e : ℕ} (he : 1 ≤ e) (hu : u.natDegree ≤ e)
    (hv : v.natDegree ≤ e) :
    (u * derivative v - v * derivative u).natDegree ≤ 2 * e - 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, e = n + 1 := ⟨e - 1, by omega⟩
  have du : (derivative u).natDegree ≤ n := (natDegree_derivative_le u).trans (by omega)
  have dv : (derivative v).natDegree ≤ n := (natDegree_derivative_le v).trans (by omega)
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rcases eq_or_lt_of_le (show n + 1 + n ≤ N by omega) with h | h
  · rw [← h, coeff_sub, coeff_mul_add_eq_of_natDegree_le hu dv, coeff_mul_add_eq_of_natDegree_le hv du,
      coeff_derivative, coeff_derivative]
    ring
  · rw [coeff_sub, coeff_eq_zero_of_natDegree_lt, coeff_eq_zero_of_natDegree_lt, sub_zero]
    · exact (natDegree_mul_le.trans (Nat.add_le_add hv du)).trans_lt h
    · exact (natDegree_mul_le.trans (Nat.add_le_add hu dv)).trans_lt h

/-- Step 3. If `u v' - v u' = 0`, then `v / u` is constant. -/
lemma quotient_constant [CharZero k] {u v : k[X]} (hu : u ≠ 0)
    (h : u * derivative v - v * derivative u = 0) : ∃ c : k, v = C c * u := by
  obtain ⟨p, a, b, hc, ha, hb⟩ := exists_reduced v hu
  have hp0 : p ≠ 0 := by rintro rfl; exact hu (by simpa using hb)
  have hw : wronskian a b = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hp0)
    rw [ha, hb, derivative_mul, derivative_mul] at h
    rw [wronskian]
    linear_combination -h
  obtain ⟨ha', hb'⟩ := hc.wronskian_eq_zero_iff.1 hw
  obtain ⟨α, rfl⟩ : ∃ α, a = C α :=
    ⟨_, eq_C_of_natDegree_eq_zero (derivative_eq_zero.1 ha')⟩
  obtain ⟨β, rfl⟩ : ∃ β, b = C β :=
    ⟨_, eq_C_of_natDegree_eq_zero (derivative_eq_zero.1 hb')⟩
  have hβ : β ≠ 0 := by rintro rfl; exact hu (by simpa using hb)
  refine ⟨α / β, ?_⟩
  rw [ha, hb, mul_left_comm, ← C_mul, div_mul_cancel₀ _ hβ]

/-- geo.plane-curves.no-parametrisation.proof. A smooth form of degree at least three has no
solution in polynomials without a common zero, except constants. -/
theorem noParametrisation [IsAlgClosed k] [CharZero k] {F : MvPolynomial (Fin 3) k} {d : ℕ}
    (hd : 3 ≤ d) (hF : F.IsHomogeneous d)
    (hs : ∀ p : Fin 3 → k, (∀ i, MvPolynomial.eval p (MvPolynomial.pderiv i F) = 0) → p = 0)
    (u v w : k[X]) (hz : ¬ ∃ t, u.eval t = 0 ∧ v.eval t = 0 ∧ w.eval t = 0)
    (h0 : MvPolynomial.aeval ![u, v, w] F = 0) :
    (∃ a, u = C a) ∧ (∃ b, v = C b) ∧ ∃ c, w = C c := by
  set γ : Fin 3 → k[X] := ![u, v, w] with hγ
  have hz' : ∀ t, ∃ i, (γ i).eval t ≠ 0 := by
    intro t
    by_contra! hc
    exact hz ⟨t, hc 0, hc 1, hc 2⟩
  -- Step 1
  have hg : ∀ t, ∃ i, (grad F γ i).eval t ≠ 0 := by
    intro t
    by_contra! hc
    obtain ⟨i, hi⟩ := hz' t
    exact hi (congrFun (hs (fun j => (γ j).eval t) fun i => by rw [← eval_grad]; exact hc i) i)
  have hperp : vel γ ⬝ᵥ grad F γ = 0 := by rw [← chain, h0, derivative_zero]
  obtain ⟨h, hh⟩ := exists_factor (parallel (dot_grad hF h0) hperp) hg
  -- Step 2
  have hN (i j : Fin 3) (H : ∀ i, (γ ⨯₃ vel γ) i = 0) :
      γ i * derivative (γ j) - γ j * derivative (γ i) = 0 := by
    have H0 := H 0; have H1 := H 1; have H2 := H 2
    simp only [cross_apply, vel] at H0 H1 H2
    simp at H0 H1 H2
    fin_cases i <;> fin_cases j <;> simp <;> first
      | linear_combination H0
      | linear_combination H1
      | linear_combination H2
      | linear_combination -H0
      | linear_combination -H1
      | linear_combination -H2
  have hconst : ∀ i, ∃ c, γ i = C c := by
    set e := Finset.univ.sup fun i => (γ i).natDegree with he
    have hle (i) : (γ i).natDegree ≤ e := Finset.le_sup (f := fun i => (γ i).natDegree) (by simp)
    rcases Nat.eq_zero_or_pos e with e0 | e1
    · exact fun i => ⟨_, eq_C_of_natDegree_le_zero (e0 ▸ hle i)⟩
    have h00 : h = 0 := by
      by_contra hne
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨0, by simp⟩
        fun i => (γ i).natDegree
      have hinf : (fun i => (γ i).coeff e) ≠ 0 := by
        intro hc
        have := congrFun hc i
        rw [he, hi] at this
        have h1 : γ i = 0 := leadingCoeff_eq_zero.1 this
        rw [← he] at hi
        simp [h1] at hi
        omega
      obtain ⟨j, hj⟩ : ∃ j, MvPolynomial.eval (fun i => (γ i).coeff e)
          (MvPolynomial.pderiv j F) ≠ 0 := by
        by_contra! hc
        exact hinf (hs _ hc)
      have hdeg : (d - 1) * e ≤ (grad F γ j).natDegree := by
        apply le_natDegree_of_ne_zero
        rw [grad, coeff_form hF.pderiv hle]
        exact hj
      have hj0 : grad F γ j ≠ 0 := by
        intro hc
        rw [hc, natDegree_zero] at hdeg
        have : 1 ≤ (d - 1) * e := Nat.mul_pos (by omega) e1
        omega
      have hup : ((γ ⨯₃ vel γ) j).natDegree ≤ 2 * e - 2 := by
        simp only [cross_apply, vel]
        fin_cases j <;> exact cross_degree e1 (hle _) (hle _)
      rw [hh j, natDegree_mul hne hj0] at hup
      have : 2 * e ≤ (d - 1) * e := Nat.mul_le_mul_right _ (by omega)
      omega
    -- Step 3
    obtain ⟨i, hi⟩ := hz' 0
    have hi0 : γ i ≠ 0 := by intro hc; simp [hc] at hi
    have hall (j) : ∃ c, γ j = C c * γ i :=
      quotient_constant hi0 (hN i j fun l => by rw [hh l, h00, zero_mul])
    have hdi : (γ i).degree = 0 := by
      by_contra hc
      obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (γ i) hc
      obtain ⟨j, hj⟩ := hz' t
      obtain ⟨c, hc⟩ := hall j
      exact hj (by rw [hc, eval_mul, ht.eq_zero, mul_zero])
    intro j
    obtain ⟨c, hc⟩ := hall j
    rw [eq_C_of_degree_eq_zero hdi, ← C_mul] at hc
    exact ⟨_, hc⟩
  exact ⟨hconst 0, hconst 1, hconst 2⟩

end Arche.Lessons.PlaneCurves.NoParametrisation

