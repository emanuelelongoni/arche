import Mathlib
import Arche.Lessons.Positive.Powers
import Arche.Lessons.HyperbolicDynamics.Shared

/-! # Hyperbolic linear maps: the splitting and the adapted norm -/

namespace Arche.Lessons.HyperbolicDynamics.Splitting

open Filter Topology Polynomial
open Arche.Lessons.HyperbolicDynamics

/-! ## Step 1: the factors of the characteristic polynomial -/

/-- The complex zeros of the minimal polynomial of `μ` over the reals are `μ` and its conjugate, so
they have the same absolute value. -/
private theorem norm_eq_of_minpoly {μ ν : ℂ} (h : aeval ν (minpoly ℝ μ) = 0) : ‖ν‖ = ‖μ‖ := by
  have hi : IsIntegral ℝ μ := Algebra.IsIntegral.isIntegral μ
  have : IsAlgClosure ℝ ℂ := ⟨inferInstance, inferInstance⟩
  have : Normal ℝ ℂ := IsAlgClosure.normal ℝ ℂ
  obtain ⟨σ, hσ⟩ := isConjRoot_iff_exists_algEquiv.1 ((isConjRoot_iff_aeval_eq_zero hi).2 h)
  rcases Complex.real_algHom_eq_id_or_conj (σ : ℂ →ₐ[ℝ] ℂ) with h | h
  · have := DFunLike.congr_fun h ν
    simp at this
    rw [← hσ, this]
  · have := DFunLike.congr_fun h ν
    simp at this
    rw [← hσ, this]; simp

/-- A real polynomial without zeros on the unit circle is `p * q`, where `p` has the zeros inside
and `q` those outside. -/
theorem factor (P : ℝ[X]) (hP : P ≠ 0) (h : ∀ μ : ℂ, aeval μ P = 0 → ‖μ‖ ≠ 1) :
    ∃ p q : ℝ[X], P = p * q ∧ (∀ μ : ℂ, aeval μ p = 0 → ‖μ‖ < 1) ∧
      ∀ μ : ℂ, aeval μ q = 0 → 1 < ‖μ‖ := by
  induction hn : P.natDegree using Nat.strong_induction_on generalizing P with
  | _ n ih =>
  by_cases h0 : P.natDegree = 0
  · refine ⟨1, P, by simp, by simp, fun μ hμ => ?_⟩
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hμ hP
    simp at hμ hP
    exact absurd hμ hP
  · obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ P
      (fun h => h0 (Polynomial.natDegree_eq_of_degree_eq_some h))
    have hi : IsIntegral ℝ μ := Algebra.IsIntegral.isIntegral μ
    obtain ⟨Q, hQ⟩ := minpoly.dvd ℝ μ hμ
    have hQ0 : Q ≠ 0 := by rintro rfl; simp at hQ; exact hP hQ
    have hdeg : Q.natDegree < n := by
      rw [← hn, hQ, Polynomial.natDegree_mul (minpoly.ne_zero hi) hQ0]
      have := minpoly.natDegree_pos hi
      omega
    obtain ⟨p, q, hpq, hp, hq⟩ := ih _ hdeg Q hQ0
      (fun ν hν => h ν (by rw [hQ, map_mul, hν, mul_zero])) rfl
    rcases lt_or_gt_of_ne (h μ hμ) with hlt | hgt
    · refine ⟨minpoly ℝ μ * p, q, by rw [hQ, hpq, mul_assoc], fun ν hν => ?_, hq⟩
      rw [map_mul, mul_eq_zero] at hν
      exact hν.elim (fun h => (norm_eq_of_minpoly h).trans_lt hlt) (hp ν)
    · refine ⟨p, minpoly ℝ μ * q, by rw [hQ, hpq]; ring, hp, fun ν hν => ?_⟩
      rw [map_mul, mul_eq_zero] at hν
      exact hν.elim (fun h => hgt.trans_eq (norm_eq_of_minpoly h).symm) (hq ν)

/-! ## The powers tend to zero -/

section Powers
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The complex matrix of a real linear map in a fixed basis. -/
private noncomputable def cm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] :
    Module.End ℝ V →ₐ[ℝ] Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℂ :=
  (Algebra.ofId ℝ ℂ).mapMatrix.comp (LinearMap.toMatrixAlgEquiv (Module.finBasis ℝ V)).toAlgHom

private theorem decay (T : Module.End ℝ V) (h : ∀ z ∈ spectrum ℂ (cm V T), ‖z‖ < 1) (x : V) :
    Tendsto (fun k : ℕ => (T ^ k) x) atTop (𝓝 0) := by
  have h1 := (Arche.Lessons.Positive.Powers.nilpotentParts (cm V T)).2 h
  let b := Module.finBasis ℝ V
  have h2 (i j) : Tendsto (fun k : ℕ => LinearMap.toMatrixAlgEquiv b (T ^ k) i j) atTop (𝓝 0) := by
    have := (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h1 i) j)
    simp only [← map_pow] at this
    have := (Complex.continuous_re.tendsto _).comp this
    simpa [cm, Function.comp_def] using this
  have h3 (k : ℕ) : (T ^ k) x =
      ∑ i, (∑ j, LinearMap.toMatrixAlgEquiv b (T ^ k) i j * b.repr x j) • b i := by
    conv_lhs => rw [← b.sum_repr ((T ^ k) x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have := congrFun (LinearMap.toMatrix_mulVec_repr b b (T ^ k) x) i
    rw [← this]; rfl
  simp only [h3]
  have : Tendsto (fun k : ℕ => ∑ i, (∑ j, LinearMap.toMatrixAlgEquiv b (T ^ k) i j * b.repr x j) • b i)
      atTop (𝓝 (∑ i, (∑ j, 0 * b.repr x j) • b i)) :=
    tendsto_finsetSum _ fun i _ => (tendsto_finsetSum _ fun j _ =>
      (h2 i j).mul_const _).smul_const _
  simpa using this

private theorem root_of_spectrum (T : Module.End ℝ V) (p : ℝ[X]) (hp : aeval T p = 0) (z : ℂ)
    (hz : z ∈ spectrum ℂ (cm V T)) : aeval z p = 0 := by
  have h1 : aeval (cm V T) (p.map (algebraMap ℝ ℂ)) = 0 := by
    rw [aeval_map_algebraMap, aeval_algHom_apply, hp, map_zero]
  have h2 := spectrum.subset_polynomial_aeval (cm V T) (p.map (algebraMap ℝ ℂ)) ⟨z, hz, rfl⟩
  have : Nontrivial (Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℂ) := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    simp at hz
  rw [h1, spectrum.zero_eq] at h2
  simpa [eval_map_algebraMap] using h2

/-- If all zeros of a polynomial that annihilates `T` are inside the unit circle, the powers of `T`
tend to zero. -/
theorem decay_inside (T : Module.End ℝ V) (p : ℝ[X]) (hp : aeval T p = 0)
    (h : ∀ μ : ℂ, aeval μ p = 0 → ‖μ‖ < 1) (x : V) :
    Tendsto (fun k : ℕ => (T ^ k) x) atTop (𝓝 0) :=
  decay T (fun z hz => h z (root_of_spectrum T p hp z hz)) x

/-- If all zeros are outside, the powers of the inverse tend to zero. -/
theorem decay_outside (T S : Module.End ℝ V) (hTS : T * S = 1) (hST : S * T = 1) (p : ℝ[X])
    (hp : aeval T p = 0) (h : ∀ μ : ℂ, aeval μ p = 0 → 1 < ‖μ‖) (x : V) :
    Tendsto (fun k : ℕ => (S ^ k) x) atTop (𝓝 0) := by
  refine decay S (fun z hz => ?_) x
  let u : (Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℂ)ˣ :=
    ⟨cm V T, cm V S, by rw [← map_mul, hTS, map_one], by rw [← map_mul, hST, map_one]⟩
  have h1 : z⁻¹ ∈ spectrum ℂ (cm V T) := (spectrum.inv₀_mem_iff (a := u)).2 hz
  have h2 := h _ (root_of_spectrum T p hp _ h1)
  rw [norm_inv] at h2
  by_contra h3
  exact absurd (inv_le_one_of_one_le₀ (not_lt.1 h3)) (not_le.2 h2)

/-! ## Step 2: a norm for a contraction -/

/-- If the powers of `B` tend to zero, then `B` shrinks the norm `∑ lam⁻ᵏ ‖Bᵏ x‖`. -/
theorem contraction_norm (B : V →L[ℝ] V)
    (h : ∀ x, Tendsto (fun k : ℕ => (B ^ k) x) atTop (𝓝 0)) :
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ ∃ N : Seminorm ℝ V, Continuous N ∧ (∀ x, N x = 0 → x = 0) ∧
      ∀ x, N (B x) ≤ lam * N x := by
  have hB : Tendsto (fun k : ℕ => ‖B ^ k‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => B ^ k) atTop (𝓝 0) := by
      let e : (V →L[ℝ] V) ≃L[ℝ] Fin (Module.finrank ℝ V) → V :=
        ((ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm).arrowCongr
          (1 : V ≃L[ℝ] V)).trans (ContinuousLinearEquiv.piRing _)
      rw [e.toHomeomorph.isInducing.tendsto_nhds_iff, tendsto_pi_nhds]
      intro i
      have := h ((ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm).symm
        (Pi.single i 1))
      convert! this using 2
    simpa using h1.norm
  obtain ⟨n, hn, hn1⟩ : ∃ n : ℕ, ‖B ^ n‖ ≤ 1 / 2 ∧ 1 ≤ n := by
    exact ((hB.eventually_le_const (by norm_num)).and (eventually_ge_atTop 1)).exists
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  let lam : ℝ := (1 / 2) ^ (1 / n : ℝ)
  have hl0 : 0 < lam := by positivity
  have hl1 : lam < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hln : lam ^ n = 1 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div_mul_cancel hn0, Real.rpow_one]
  let N : Seminorm ℝ V := Seminorm.of (fun x => ∑ k ∈ Finset.range n, (lam ^ k)⁻¹ * ‖(B ^ k) x‖)
    (fun x y => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [map_add, ← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity))
    (fun c x => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, norm_smul]; ring)
  have hN (x) : N x = ∑ k ∈ Finset.range n, (lam ^ k)⁻¹ * ‖(B ^ k) x‖ := rfl
  refine ⟨lam, hl0, hl1, N, ?_, fun x hx => ?_, fun x => ?_⟩
  · rw [show (N : V → ℝ) = fun x => ∑ k ∈ Finset.range n, (lam ^ k)⁻¹ * ‖(B ^ k) x‖ from funext hN]
    fun_prop
  · rw [hN, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)] at hx
    simpa using hx 0 (Finset.mem_range.2 hn1)
  · have e1 : N (B x) = lam * ∑ k ∈ Finset.range n, (lam ^ (k + 1))⁻¹ * ‖(B ^ (k + 1)) x‖ := by
      rw [hN, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ B k, pow_succ lam k]
      change _ * ‖(B ^ k) (B x)‖ = _ * (_ * ‖(B ^ k) (B x)‖)
      field_simp
    rw [e1, hN]
    refine mul_le_mul_of_nonneg_left ?_ hl0.le
    have e2 := Finset.sum_range_succ (fun k => (lam ^ k)⁻¹ * ‖(B ^ k) x‖) n
    have e3 := Finset.sum_range_succ' (fun k => (lam ^ k)⁻¹ * ‖(B ^ k) x‖) n
    have e4 : (lam ^ n)⁻¹ * ‖(B ^ n) x‖ ≤ ‖x‖ := by
      rw [hln]
      have := (B ^ n).le_of_opNorm_le hn x
      linarith
    have e5 : (lam ^ 0)⁻¹ * ‖(B ^ 0) x‖ = ‖x‖ := by simp
    rw [e5] at e3
    linarith

end Powers

/-! ## Step 3: the adapted norm -/

section Main
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem aeval_restrict (T : Module.End ℝ E) (V : Submodule ℝ E) (h : ∀ x ∈ V, T x ∈ V)
    (p : ℝ[X]) (x : V) : ((aeval (T.restrict h) p x : V) : E) = aeval T p x := by
  have hk (k : ℕ) (x : V) : (((T.restrict h) ^ k) x : E) = (T ^ k) x := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih => rw [pow_succ, pow_succ, mul_apply_eq_comp, ih]; rfl
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp [aeval_monomial, hk]

omit [FiniteDimensional ℝ E] in
/-- The space on which `p(A)` vanishes is mapped into itself by `A` and by its inverse. -/
private theorem ker_inv (A : E ≃L[ℝ] E) (p : ℝ[X]) {x : E}
    (hx : x ∈ LinearMap.ker (aeval (A : E →L[ℝ] E).toLinearMap p)) :
    A x ∈ LinearMap.ker (aeval (A : E →L[ℝ] E).toLinearMap p) ∧
      A.symm x ∈ LinearMap.ker (aeval (A : E →L[ℝ] E).toLinearMap p) := by
  set T := (A : E →L[ℝ] E).toLinearMap
  have hc (y : E) : aeval T p (A y) = A (aeval T p y) := by
    have : aeval T p * T = T * aeval T p := by
      have h1 : aeval T (p * X) = aeval T p * T := by rw [map_mul, aeval_X]
      rw [← h1, mul_comm, map_mul, aeval_X]
    exact DFunLike.congr_fun this y
  rw [LinearMap.mem_ker] at *
  refine ⟨by rw [hc, hx, map_zero], A.injective ?_⟩
  rw [← hc, A.apply_symm_apply, hx, map_zero]

/-- The second step on an invariant subspace on which the powers tend to zero. -/
private theorem piece (A : E ≃L[ℝ] E) (V : Submodule ℝ E) (h : ∀ x ∈ V, A x ∈ V)
    (hV : V ≤ stable A) :
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ ∃ N : Seminorm ℝ V, Continuous N ∧ (∀ x, N x = 0 → x = 0) ∧
      ∀ x : V, N ⟨A x, h x x.2⟩ ≤ lam * N x := by
  let B : V →L[ℝ] V := LinearMap.toContinuousLinearMap ((A : E →L[ℝ] E).toLinearMap.restrict h)
  have hk (k : ℕ) (x : V) : ((B ^ k) x : E) = A^[k] x := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih => rw [pow_succ, mul_apply_eq_comp, ih]; rfl
  exact contraction_norm B fun x => by
    rw [tendsto_subtype_rng]
    simpa only [hk] using! hV x.2

/-- A vector of the expanded space whose forward images tend to zero is zero. -/
private theorem inter (A : E ≃L[ℝ] E) (V : Submodule ℝ E) (h : ∀ x ∈ V, A x ∈ V)
    (h' : ∀ x ∈ V, A.symm x ∈ V) (hV : V ≤ stable A.symm) {x : E} (hx : x ∈ V)
    (hs : x ∈ stable A) : x = 0 := by
  obtain ⟨lam, h0, h1, N, hN, hN0, hNl⟩ := piece A.symm V h' hV
  have hk (k : ℕ) : A^[k] x ∈ V := by
    induction k with
    | zero => exact hx
    | succ k ih => rw [Function.iterate_succ_apply']; exact h _ ih
  have hle (k : ℕ) : N ⟨x, hx⟩ ≤ N ⟨A^[k] x, hk k⟩ := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have := hNl ⟨A^[k + 1] x, hk (k + 1)⟩
      simp only [Function.iterate_succ_apply', A.symm_apply_apply] at this ⊢
      nlinarith [apply_nonneg N ⟨A (A^[k] x), h _ (hk k)⟩]
  have ht : Tendsto (fun k : ℕ => N ⟨A^[k] x, hk k⟩) atTop (𝓝 0) := by
    have h2 : Tendsto (fun k : ℕ => (⟨A^[k] x, hk k⟩ : V)) atTop (𝓝 0) := by
      rw [tendsto_subtype_rng]; exact hs
    simpa [Function.comp_def] using (hN.tendsto 0).comp h2
  have := hN0 ⟨x, hx⟩ (le_antisymm (ge_of_tendsto' ht hle) (apply_nonneg _ _))
  exact congrArg Subtype.val this

omit [FiniteDimensional ℝ E] in
private theorem stable_eq (A : E ≃L[ℝ] E) (V V' : Submodule ℝ E) (hsup : V ⊔ V' = ⊤)
    (hV : V ≤ stable A) (h' : ∀ x ∈ V', x ∈ stable A → x = 0) : stable A = V := by
  refine le_antisymm (fun x hx => ?_) hV
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (hsup ▸ Submodule.mem_top (x := x))
  have : z = 0 := h' z hz (by simpa using (stable A).sub_mem hx (hV hy))
  simpa [this] using hy

/-- `top.hyperbolic-dynamics.splitting.proof`: for a hyperbolic linear map the space is the direct
sum of the stable and the unstable space, both are mapped onto themselves, and there are
`0 < lam < 1` and an adapted norm `N`. -/
theorem splitting (A : E ≃L[ℝ] E) (hA : Hyperbolic A) :
    IsCompl (stable A) (unstable A) ∧
    A '' stable A = stable A ∧ A '' unstable A = unstable A ∧
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ ∃ N : Seminorm ℝ E, (∀ x, N x = 0 → x = 0) ∧
      (∀ x ∈ stable A, ∀ y ∈ unstable A, N (x + y) = max (N x) (N y)) ∧
      (∀ x ∈ stable A, N (A x) ≤ lam * N x) ∧
      ∀ y ∈ unstable A, N (A.symm y) ≤ lam * N y := by
  set T := (A : E →L[ℝ] E).toLinearMap with hT
  -- Step 1
  obtain ⟨p, q, hpq, hp, hq⟩ := factor T.charpoly (LinearMap.charpoly_monic T).ne_zero hA
  have hco : IsCoprime p q := by
    rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℝ ℂ]
    intro μ
    by_contra hcon
    push Not at hcon
    exact absurd (hp μ hcon.1) (hq μ hcon.2).le.not_gt
  let V := LinearMap.ker (aeval T p)
  let V' := LinearMap.ker (aeval T q)
  have hdis : Disjoint V V' := disjoint_ker_aeval_of_isCoprime T hco
  have hsup : V ⊔ V' = ⊤ := by
    rw [sup_ker_aeval_eq_ker_aeval_mul_of_coprime T hco, ← hpq, LinearMap.aeval_self_charpoly,
      LinearMap.ker_zero]
  have hVA : ∀ x ∈ V, A x ∈ V := fun x hx => (ker_inv A p hx).1
  have hVA' : ∀ x ∈ V, A.symm x ∈ V := fun x hx => (ker_inv A p hx).2
  have hV'A : ∀ x ∈ V', A x ∈ V' := fun x hx => (ker_inv A q hx).1
  have hV'A' : ∀ x ∈ V', A.symm x ∈ V' := fun x hx => (ker_inv A q hx).2
  -- the powers tend to zero
  have hk (B : E ≃L[ℝ] E) (W : Submodule ℝ E) (h : ∀ x ∈ W, B x ∈ W) (k : ℕ) (x : W) :
      ((((B : E →L[ℝ] E).toLinearMap.restrict h) ^ k) x : E) = B^[k] x := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih => rw [pow_succ, mul_apply_eq_comp, ih]; rfl
  have hVs : V ≤ stable A := fun x hx => by
    have h0 : aeval (T.restrict hVA) p = 0 := by
      ext y; exact (aeval_restrict T _ _ _ y).trans y.2
    have := decay_inside (T.restrict hVA) p h0 hp ⟨x, hx⟩
    rw [tendsto_subtype_rng] at this
    exact this.congr fun k => hk A V hVA k ⟨x, hx⟩
  have hV's : V' ≤ stable A.symm := fun x hx => by
    have h0 : aeval (T.restrict hV'A) q = 0 := by
      ext y; exact (aeval_restrict T _ _ _ y).trans y.2
    have := decay_outside (T.restrict hV'A) ((A.symm : E →L[ℝ] E).toLinearMap.restrict hV'A')
      (by ext y; exact A.apply_symm_apply y) (by ext y; exact A.symm_apply_apply y) q h0 hq ⟨x, hx⟩
    rw [tendsto_subtype_rng] at this
    exact this.congr fun k => hk A.symm V' hV'A' k ⟨x, hx⟩
  -- Step 3
  have es : stable A = V :=
    stable_eq A V V' hsup hVs fun x hx hs => inter A V' hV'A hV'A' hV's hx hs
  have eu : unstable A = V' :=
    stable_eq A.symm V' V (by rw [sup_comm, hsup]) hV's
      fun x hx hs => inter A.symm V hVA' hVA hVs hx hs
  have hc : IsCompl V V' := ⟨hdis, codisjoint_iff.2 hsup⟩
  refine ⟨by rw [es, eu]; exact hc, ?_, ?_, ?_⟩
  · exact Set.Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact map_mem_stable hx)
      fun x hx => ⟨A.symm x, symm_mem_stable hx, A.apply_symm_apply x⟩
  · exact Set.Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact map_mem_unstable hx)
      fun x hx => ⟨A.symm x, symm_mem_unstable hx, A.apply_symm_apply x⟩
  obtain ⟨l, l0, l1, N, -, hN0, hNl⟩ := piece A V hVA hVs
  obtain ⟨l', l0', l1', N', -, hN0', hNl'⟩ := piece A.symm V' hV'A' hV's
  let M : Seminorm ℝ E :=
    N.comp (Submodule.projectionOnto V V' hc) ⊔ N'.comp (Submodule.projectionOnto V' V hc.symm)
  have hM (x : E) : M x = max (N (Submodule.projectionOnto V V' hc x))
    (N' (Submodule.projectionOnto V' V hc.symm x)) := rfl
  have hMs (x : V) : M x = N x := by
    rw [hM, Submodule.projectionOnto_apply_left,
      (Submodule.projectionOnto_apply_eq_zero_iff hc.symm).2 x.2, map_zero]
    exact max_eq_left (apply_nonneg _ _)
  have hMu (x : V') : M x = N' x := by
    rw [hM, Submodule.projectionOnto_apply_left,
      (Submodule.projectionOnto_apply_eq_zero_iff hc).2 x.2, map_zero]
    exact max_eq_right (apply_nonneg _ _)
  rw [es, eu]
  refine ⟨max l l', lt_max_of_lt_left l0, max_lt l1 l1', M, fun x hx => ?_, fun x hx y hy => ?_,
    fun x hx => ?_, fun y hy => ?_⟩
  · rw [hM] at hx
    have h1 := hN0 _ (le_antisymm ((le_max_left _ _).trans hx.le) (apply_nonneg _ _))
    have h2 := hN0' _ (le_antisymm ((le_max_right _ _).trans hx.le) (apply_nonneg _ _))
    exact (Submodule.disjoint_def.1 hdis) x
      ((Submodule.projectionOnto_apply_eq_zero_iff hc.symm).1 h2)
      ((Submodule.projectionOnto_apply_eq_zero_iff hc).1 h1)
  · rw [hMs ⟨x, hx⟩, hMu ⟨y, hy⟩, hM, (Submodule.projectionOnto V V' hc).map_add,
      (Submodule.projectionOnto V' V hc.symm).map_add,
      (Submodule.projectionOnto_apply_eq_zero_iff hc).2 hy,
      (Submodule.projectionOnto_apply_eq_zero_iff hc.symm).2 hx, add_zero, zero_add,
      Submodule.projectionOnto_apply_of_mem_left hc hx,
      Submodule.projectionOnto_apply_of_mem_left hc.symm hy]
  · rw [hMs ⟨x, hx⟩, hMs ⟨A x, hVA x hx⟩]
    exact (hNl ⟨x, hx⟩).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (apply_nonneg _ _))
  · rw [hMu ⟨y, hy⟩, hMu ⟨A.symm y, hV'A' y hy⟩]
    exact (hNl' ⟨y, hy⟩).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (apply_nonneg _ _))

end Main

/-! ## Matrices -/

/-- The linear map of `ℝⁿ` given by an invertible matrix. -/
noncomputable def ofMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det) :
    (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
  (Matrix.toLinearEquiv' A (A.invertibleOfIsUnitDet hA)).toContinuousLinearEquiv

@[simp] theorem ofMatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det)
    (x : Fin n → ℝ) : ofMatrix A hA x = A.mulVec x := rfl

@[simp] theorem ofMatrix_symm_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det)
    (x : Fin n → ℝ) : (ofMatrix A hA).symm x = A⁻¹.mulVec x := by
  rw [ContinuousLinearEquiv.symm_apply_eq, ofMatrix_apply, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hA, Matrix.one_mulVec]

private theorem charpoly_toLin' {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    A.toLin'.charpoly = A.charpoly := Matrix.charpoly_mulVecLin A

/-- For a matrix, hyperbolic means that no complex eigenvalue has absolute value one. -/
theorem hyperbolic_ofMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det) :
    Hyperbolic (ofMatrix A hA) ↔
      ∀ μ : ℂ, Module.End.HasEigenvalue (A.map ((↑) : ℝ → ℂ)).toLin' μ → ‖μ‖ ≠ 1 := by
  have h1 : (ofMatrix A hA : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).toLinearMap = A.toLin' := by
    ext; simp
  refine forall_congr' fun μ => imp_congr_left ?_
  rw [h1, charpoly_toLin', Module.End.hasEigenvalue_iff_isRoot_charpoly,
    charpoly_toLin', show A.map ((↑) : ℝ → ℂ) = A.map (algebraMap ℝ ℂ) from rfl,
    Matrix.charpoly_map, IsRoot, eval_map_algebraMap]

/-- The theorem for a matrix: `top.hyperbolic-dynamics.splitting` as it is stated. -/
theorem splitting_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hdet : IsUnit A.det)
    (hA : ∀ μ : ℂ, Module.End.HasEigenvalue (A.map ((↑) : ℝ → ℂ)).toLin' μ → ‖μ‖ ≠ 1) :
    ∃ Es Eu : Submodule ℝ (Fin n → ℝ),
    (∀ x, x ∈ Es ↔ Tendsto (fun k : ℕ => (A ^ k).mulVec x) atTop (𝓝 0)) ∧
    (∀ x, x ∈ Eu ↔ Tendsto (fun k : ℕ => (A⁻¹ ^ k).mulVec x) atTop (𝓝 0)) ∧
    IsCompl Es Eu ∧ A.mulVec '' Es = Es ∧ A.mulVec '' Eu = Eu ∧
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ ∃ N : Seminorm ℝ (Fin n → ℝ), (∀ x, N x = 0 → x = 0) ∧
      (∀ x ∈ Es, ∀ y ∈ Eu, N (x + y) = max (N x) (N y)) ∧
      (∀ x ∈ Es, N (A.mulVec x) ≤ lam * N x) ∧
      ∀ y ∈ Eu, N (A⁻¹.mulVec y) ≤ lam * N y := by
  have hk (B : Matrix (Fin n) (Fin n) ℝ) (f : (Fin n → ℝ) → Fin n → ℝ) (hf : ∀ x, f x = B.mulVec x)
      (k : ℕ) (x : Fin n → ℝ) : f^[k] x = (B ^ k).mulVec x := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih, hf, pow_succ', Matrix.mulVec_mulVec]
  obtain ⟨h1, h2, h3, l, l0, l1, N, h4, h5, h6, h7⟩ :=
    splitting (ofMatrix A hdet) ((hyperbolic_ofMatrix A hdet).2 hA)
  refine ⟨_, _, fun x => ?_, fun x => ?_, h1, h2, h3, l, l0, l1, N, h4, h5, h6, ?_⟩
  · rw [mem_stable]; simp only [hk A _ (ofMatrix_apply A hdet)]
  · rw [mem_unstable]; simp only [hk A⁻¹ _ (ofMatrix_symm_apply A hdet)]
  · simpa using h7

/-! ## A copy of the space whose norm is adapted -/

section Copy
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The space `E`, to be given the norm `N`. -/
private def Copy (_N : Seminorm ℝ E) : Type u := E

omit [FiniteDimensional ℝ E] in
private theorem exists_normed (N : Seminorm ℝ E) (h0 : ∀ x, N x = 0 → x = 0) :
    ∃ (F : Type u) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (e : E ≃ₗ[ℝ] F),
      ∀ x, ‖e x‖ = N x := by
  let i0 : AddCommGroup (Copy N) := inferInstanceAs (AddCommGroup E)
  let j0 : Module ℝ (Copy N) := inferInstanceAs (Module ℝ E)
  let N' : Seminorm ℝ (Copy N) := N
  let i1 : NormedAddCommGroup (Copy N) := AddGroupNorm.toNormedAddCommGroup
    { toFun := N', map_zero' := map_zero N', add_le' := map_add_le_add N'
      neg' := map_neg_eq_map N', eq_zero_of_map_eq_zero' := h0 }
  let i2 : NormedSpace ℝ (Copy N) := { j0 with norm_smul_le := fun c x => (map_smul_eq_mul N' c x).le }
  exact ⟨Copy N, i1, i2, LinearEquiv.refl ℝ E, fun x => rfl⟩

/-- The norm `N` on `E` is adapted to `A` with the factor `lam`. -/
structure AdaptedNorm (A : E ≃L[ℝ] E) (lam : ℝ) (N : Seminorm ℝ E) : Prop where
  pos : 0 < lam
  lt_one : lam < 1
  compl : IsCompl (stable A) (unstable A)
  definite : ∀ x, N x = 0 → x = 0
  norm_add : ∀ x ∈ stable A, ∀ y ∈ unstable A, N (x + y) = max (N x) (N y)
  contr : ∀ x ∈ stable A, N (A x) ≤ lam * N x
  expand : ∀ y ∈ unstable A, N (A.symm y) ≤ lam * N y

/-- A copy `F` of the space `E` whose norm is the adapted norm `N`. -/
theorem AdaptedNorm.exists_copy {A : E ≃L[ℝ] E} {lam : ℝ} {N : Seminorm ℝ E}
    (h : AdaptedNorm A lam N) :
    ∃ (F : Type u) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (_ : FiniteDimensional ℝ F)
      (e : E ≃L[ℝ] F), Adapted ((e.symm.trans A).trans e) lam ∧ ∀ x, ‖e x‖ = N x := by
  obtain ⟨l0, l1, hc, h0, hmax, hs, hu⟩ := h
  obtain ⟨F, i1, i2, e', he'⟩ := exists_normed N h0
  have i3 : FiniteDimensional ℝ F := e'.finiteDimensional
  let e : E ≃L[ℝ] F := e'.toContinuousLinearEquiv
  have he (x) : ‖e x‖ = N x := he' x
  have hk (B : E ≃L[ℝ] E) (k : ℕ) (y : F) :
      ((e.symm.trans B).trans e)^[k] y = e (B^[k] (e.symm y)) := by
    induction k with
    | zero => simp
    | succ k ih => simp only [Function.iterate_succ_apply', ih]; simp
  have hst (B : E ≃L[ℝ] E) (y : F) :
      y ∈ stable ((e.symm.trans B).trans e) ↔ e.symm y ∈ stable B := by
    rw [mem_stable, mem_stable]
    simp only [hk]
    constructor <;> intro h
    · simpa [Function.comp_def] using (e.symm.continuous.tendsto 0).comp h
    · simpa [Function.comp_def] using (e.continuous.tendsto 0).comp h
  have hs' (y : F) : y ∈ stable ((e.symm.trans A).trans e) ↔ e.symm y ∈ stable A := hst A y
  have hu' (y : F) : y ∈ unstable ((e.symm.trans A).trans e) ↔ e.symm y ∈ unstable A :=
    hst A.symm y
  refine ⟨F, i1, i2, i3, e, ⟨l0, l1, ⟨?_, ?_⟩, fun x hx y hy => ?_, fun x hx => ?_,
    fun y hy => ?_⟩, he⟩
  · rw [Submodule.disjoint_def]
    intro x hx hy
    have := Submodule.disjoint_def.1 hc.disjoint _ ((hs' x).1 hx) ((hu' x).1 hy)
    simpa using this
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro x
    obtain ⟨y, hy, z, hz, h⟩ := Submodule.mem_sup.1
      ((codisjoint_iff.1 hc.codisjoint) ▸ Submodule.mem_top (x := e.symm x))
    refine Submodule.mem_sup.2 ⟨e y, (hs' _).2 (by simpa using hy), e z,
      (hu' _).2 (by simpa using hz), ?_⟩
    rw [← map_add, h, e.apply_symm_apply]
  · have := hmax _ ((hs' x).1 hx) _ ((hu' y).1 hy)
    rw [← map_add] at this
    simpa only [← he, e.apply_symm_apply] using this
  · have := hs _ ((hs' x).1 hx)
    rw [← he, ← he, e.apply_symm_apply] at this
    exact this
  · have := hu _ ((hu' y).1 hy)
    rw [← he, ← he, e.apply_symm_apply] at this
    exact this

/-- Every hyperbolic map is conjugate, by a linear isomorphism, to a map of a normed space whose
norm is adapted. -/
theorem exists_adapted (A : E ≃L[ℝ] E) (hA : Hyperbolic A) :
    ∃ (F : Type u) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (_ : FiniteDimensional ℝ F)
      (e : E ≃L[ℝ] F) (lam : ℝ), Adapted ((e.symm.trans A).trans e) lam := by
  obtain ⟨hc, -, -, lam, l0, l1, N, h0, hmax, hs, hu⟩ := splitting A hA
  obtain ⟨F, i1, i2, i3, e, h, -⟩ :=
    AdaptedNorm.exists_copy (N := N) ⟨l0, l1, hc, h0, hmax, hs, hu⟩
  exact ⟨F, i1, i2, i3, e, lam, h⟩

end Copy
end Arche.Lessons.HyperbolicDynamics.Splitting
