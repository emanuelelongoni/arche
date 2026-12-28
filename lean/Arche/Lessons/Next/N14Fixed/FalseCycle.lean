import Arche.Lessons.Next.N14Fixed.Eigenvalues
import Mathlib.Algebra.MvPolynomial.Eval

/-! # A cycle whose points look safe and that is not stable -/

namespace Arche.Lessons.Next.N14Fixed.FalseCycle

open Arche.Lessons.Next.N14Fixed.Shared Arche.Lessons.Next.N14Fixed.FittingNorm
open Arche.Lessons.Next.N14Fixed.Eigenvalues

/-- The two polynomials `1 - 3x² + 2x³ + 2(1 - x)y` and `2x²(x - 1)`. -/
noncomputable def P : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  ![1 - 3 * .X 0 ^ 2 + 2 * .X 0 ^ 3 + 2 * (1 - .X 0) * .X 1, 2 * .X 0 ^ 2 * (.X 0 - 1)]

/-- The map of the plane given by two polynomials. -/
noncomputable def polyMap (P : Fin 2 → MvPolynomial (Fin 2) ℝ) (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i => MvPolynomial.eval z (P i)

theorem polyMap_P (z : Fin 2 → ℝ) : polyMap P z =
    ![1 - 3 * z 0 ^ 2 + 2 * z 0 ^ 3 + 2 * (1 - z 0) * z 1, 2 * z 0 ^ 2 * (z 0 - 1)] := by
  ext i
  fin_cases i <;> simp [polyMap, P]

/-- A real matrix as a continuous linear map of the plane. -/
noncomputable abbrev lin (M : Matrix (Fin 2) (Fin 2) ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap M.mulVecLin

/-- The derivative at each point, as a matrix of partial derivatives. -/
theorem deriv_P (z : Fin 2 → ℝ) : HasFDerivAt (polyMap P)
    (lin !![-6 * z 0 + 6 * z 0 ^ 2 - 2 * z 1, 2 * (1 - z 0); 6 * z 0 ^ 2 - 4 * z 0, 0]) z := by
  rw [show polyMap P = _ from funext polyMap_P, hasFDerivAt_pi']
  have hx : HasFDerivAt (fun z : Fin 2 → ℝ => z 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) z :=
    hasFDerivAt_apply 0 z
  have hy : HasFDerivAt (fun z : Fin 2 → ℝ => z 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) z :=
    hasFDerivAt_apply 1 z
  intro i
  fin_cases i
  · refine ((((hx.pow 2).const_mul 3).const_sub 1).add ((hx.pow 3).const_mul 2) |>.add
      (((hx.const_sub 1).const_mul 2).mul hy)).congr_fderiv ?_
    ext v
    simp [dotProduct, Fin.sum_univ_two]
    ring
  · refine (((hx.pow 2).const_mul 2).mul (hx.sub_const 1)).congr_fderiv ?_
    ext v
    simp [dotProduct, Fin.sum_univ_two]
    ring

/-- The example with all its stated properties. -/
theorem the_example : polyMap P ![0, 0] = ![1, 0] ∧ polyMap P ![1, 0] = ![0, 0] ∧
    HasFDerivAt (polyMap P) (lin !![0, 2; 0, 0]) ![0, 0] ∧
    HasFDerivAt (polyMap P) (lin !![0, 0; 2, 0]) ![1, 0] ∧
    (∀ z, Eig (lin !![0, 2; 0, 0] : (Fin 2 → ℝ) →ₗ[ℝ] _) z ↔ z = 0) ∧
    (∀ z, Eig (lin !![0, 0; 2, 0] : (Fin 2 → ℝ) →ₗ[ℝ] _) z ↔ z = 0) ∧
    HasFDerivAt (polyMap P)^[2] (lin !![0, 0; 0, 4]) ![0, 0] ∧
    Eig (lin !![0, 0; 0, 4] : (Fin 2 → ℝ) →ₗ[ℝ] _) 4 ∧
    ¬ Stable (polyMap P)^[2] ![0, 0] := by
  have hp : polyMap P ![0, 0] = ![1, 0] := by rw [polyMap_P]; simp
  have hq : polyMap P ![1, 0] = ![0, 0] := by rw [polyMap_P]; norm_num
  have dp : HasFDerivAt (polyMap P) (lin !![0, 2; 0, 0]) ![0, 0] := by simpa using deriv_P ![0, 0]
  have dq : HasFDerivAt (polyMap P) (lin !![0, 0; 2, 0]) ![1, 0] := by
    refine (deriv_P ![1, 0]).congr_fderiv (congrArg lin ?_)
    norm_num
  -- the chain rule
  have d2 : HasFDerivAt (polyMap P)^[2] (lin !![0, 0; 0, 4]) ![0, 0] := by
    have h : HasFDerivAt (polyMap P) (lin !![0, 0; 2, 0]) (polyMap P ![0, 0]) := by rwa [hp]
    refine (h.comp _ dp).congr_fderiv ?_
    ext v i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have h4 : Eig (lin !![0, 0; 0, 4] : (Fin 2 → ℝ) →ₗ[ℝ] _) 4 := by
    refine (eig_two _ _).2 ?_
    simp [Matrix.trace_fin_two, Matrix.det_fin_two]
    norm_num
  refine ⟨hp, hq, dp, dq, fun z => (eig_two _ _).trans ?_, fun z => (eig_two _ _).trans ?_, d2, h4,
    ((eigenvalues ?_ d2).2.1 ⟨4, h4, by norm_num⟩).1⟩
  · simp [Matrix.trace_fin_two, Matrix.det_fin_two]
  · simp [Matrix.trace_fin_two, Matrix.det_fin_two]
  · change polyMap P (polyMap P _) = _
    rw [hp, hq]

/-- `top.fixed.false-cycle-eigenvalues.witness`: the claim is false. -/
theorem false_cycle : ¬ ∀ (P : Fin 2 → MvPolynomial (Fin 2) ℝ) (p q : Fin 2 → ℝ), p ≠ q →
    polyMap P p = q → polyMap P q = p →
    (∀ z, Eig (fderiv ℝ (polyMap P) p : (Fin 2 → ℝ) →ₗ[ℝ] _) z → ‖z‖ < 1) →
    (∀ z, Eig (fderiv ℝ (polyMap P) q : (Fin 2 → ℝ) →ₗ[ℝ] _) z → ‖z‖ < 1) →
    Stable (polyMap P)^[2] p := by
  intro h
  obtain ⟨hp, hq, dp, dq, ep, eq, -, -, hn⟩ := the_example
  refine hn (h P _ _ (fun h => by simpa using congrFun h 0) hp hq (fun z hz => ?_) fun z hz => ?_)
  · rw [dp.fderiv] at hz
    simp [(ep z).1 hz]
  · rw [dq.fderiv] at hz
    simp [(eq z).1 hz]

/-- The closing remark: if one norm shrinks by a factor `s < 1` under both derivatives, it does so
under their product, and `p` is stable (even asymptotically) for the round. -/
theorem what_is_true {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E} {p q : E}
    {A B : E →L[ℝ] E} (hpq : F p = q) (hqp : F q = p) (hA : HasFDerivAt F A p)
    (hB : HasFDerivAt F B q) (N : Seminorm ℝ E) {c C s : ℝ} (hc : 0 < c) (hC : 0 < C)
    (h1 : ∀ x, ‖x‖ ≤ c * N x) (h2 : ∀ x, N x ≤ C * ‖x‖) (hs0 : 0 ≤ s) (hs : s < 1)
    (hNA : ∀ x, N (A x) ≤ s * N x) (hNB : ∀ x, N (B x) ≤ s * N x) :
    (∀ x, N (B (A x)) ≤ s ^ 2 * N x) ∧ Stable F^[2] p := by
  have hBA (x) : N (B (A x)) ≤ s ^ 2 * N x := by
    calc _ ≤ s * (s * N x) := (hNB _).trans (mul_le_mul_of_nonneg_left (hNA x) hs0)
      _ = _ := by ring
  refine ⟨hBA, fun ε hε => ?_⟩
  let G : E → E := fun x => F^[2] (p + x) - p
  have hfix : F^[2] p = p := by change F (F p) = p; rw [hpq, hqp]
  have hG : HasFDerivAt G (B.comp A) 0 := by
    have hB' : HasFDerivAt F B (F p) := by rwa [hpq]
    have h3 : HasFDerivAt F^[2] (B.comp A) (p + 0) := by rw [add_zero]; exact hB'.comp p hA
    have h4 : HasFDerivAt (fun x : E => p + x) (ContinuousLinearMap.id ℝ E) 0 :=
      (hasFDerivAt_id 0).const_add p
    exact (h3.comp (0 : E) h4).sub_const p
  have hs2 : s ^ 2 < 1 := pow_lt_one₀ hs0 hs two_ne_zero
  obtain ⟨r, hr, hR⟩ := remainder hG (by simp only [G, add_zero, hfix, sub_self]) N hc hC h1 h2
    (sub_pos.2 hs2)
  have hstep (y : E) (hy : N (y - p) < r) : N (F^[2] y - p) ≤ N (y - p) := by
    have h5 := hR _ hy
    have h6 := hBA (y - p)
    have h7 := map_add_le_add N (B (A (y - p))) (G (y - p) - (B.comp A) (y - p))
    rw [ContinuousLinearMap.comp_apply, add_sub_cancel] at h7
    simp only [G, add_sub_cancel, ContinuousLinearMap.comp_apply] at h5 h7
    linarith
  refine ⟨min (r / C) (ε / (c * C)), by positivity, fun x hx n => ?_⟩
  rw [dist_eq_norm] at hx ⊢
  have hx1 : N (x - p) < r :=
    (h2 _).trans_lt (by rw [← lt_div_iff₀' hC]; exact hx.trans_le (min_le_left _ _))
  have hn : N ((F^[2])^[n] x - p) ≤ N (x - p) := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hstep _ (ih.trans_lt hx1)).trans ih
  have hx2 : c * C * ‖x - p‖ < ε := by
    rw [← lt_div_iff₀' (by positivity)]; exact hx.trans_le (min_le_right _ _)
  calc _ ≤ c * N (x - p) := (h1 _).trans (mul_le_mul_of_nonneg_left hn hc.le)
    _ ≤ c * (C * ‖x - p‖) := mul_le_mul_of_nonneg_left (h2 _) hc.le
    _ < ε := by rwa [← mul_assoc]

end Arche.Lessons.Next.N14Fixed.FalseCycle
