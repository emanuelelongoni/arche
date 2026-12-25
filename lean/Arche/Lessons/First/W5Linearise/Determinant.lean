import Arche.Lessons.First.L2Volume.Scaling
import Arche.Lessons.First.W5Near.FiniteDimension
import Arche.Lessons.First.W5Operators.Exponential
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic

set_option autoImplicit false

/-!
# The determinant changes at the rate of the trace

Certificate for `ana.linearise.determinant.proof`. The determinant and the trace are the numbers by
which a linear map multiplies volumes (`Scales`, `Adds`), as in the certified `lin.volume.scaling` and
`lin.volume.trace`; they are shown to be Mathlib's `LinearMap.det` and `LinearMap.trace`. The
exponential is the sum of the series, from the certified `ana.operators.exponential`.
Mathlib's derivative of the determinant and its formula for `det (exp A)` are not used.
-/

namespace Arche.Lessons.First.W5Linearise.Determinant

open Module Filter Topology Finset Asymptotics
open Arche.Lessons.First.L2Volume.Scaling
open Arche.Lessons.First.W5Operators

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V] {n : ℕ}

/-! ### The two numbers -/

/-- The determinant of a bounded linear map. -/
noncomputable def det (T : V →L[𝕜] V) : 𝕜 := LinearMap.det (T : V →ₗ[𝕜] V)

/-- The trace of a bounded linear map. -/
noncomputable def tr (T : V →L[𝕜] V) : 𝕜 := LinearMap.trace 𝕜 V (T : V →ₗ[𝕜] V)

/-- `det T` is the factor by which `T` multiplies every volume. -/
theorem scales_det (b : Basis (Fin n) 𝕜 V) (T : V →L[𝕜] V) :
    Scales n (T : V →ₗ[𝕜] V) (det T) := by
  have h := scales_omega b (T : V →ₗ[𝕜] V)
  rwa [← scales_matrix h b, LinearMap.det_toMatrix] at h

/-- `tr T` is the factor that appears if `T` is applied to one argument after another. -/
theorem adds_tr (b : Basis (Fin n) 𝕜 V) (T : V →L[𝕜] V) :
    Adds n (T : V →ₗ[𝕜] V) (tr T) := by
  have h := adds_diagonal b (T : V →ₗ[𝕜] V)
  have e : diagonal b (T : V →ₗ[𝕜] V) = tr T := by
    rw [tr, LinearMap.trace_eq_matrix_trace 𝕜 b]
    rfl
  rwa [e] at h

/-! ### Step 1. At the identity -/

/-- A volume is bounded by a multiple of the product of the lengths: it is a sum of products of `n`
coordinates, and the coordinates are bounded by the length. -/
theorem volume_bound (b : Basis (Fin n) 𝕜 V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Fin n → V, ‖omega b v‖ ≤ C * ∏ i, ‖v i‖ := by
  obtain ⟨c, hc, h⟩ := (W5Near.FiniteDimension.byCompactness b (fun v => ‖v‖)
    ⟨norm_nonneg, fun _ => norm_eq_zero.1, norm_smul, norm_add_le⟩).1
  have coord (v : V) (i : Fin n) : ‖b.repr v i‖ ≤ c⁻¹ * ‖v‖ := by
    rw [le_inv_mul_iff₀ hc]
    have := h (b.repr v)
    rw [b.sum_repr] at this
    exact (mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun i => ‖b.repr v i‖) (fun _ _ => norm_nonneg _) (mem_univ i))
      hc.le).trans this
  refine ⟨(univ : Finset (Equiv.Perm (Fin n))).card * c⁻¹ ^ n, by positivity, fun v => ?_⟩
  rw [omega_apply, Matrix.det_apply', mul_assoc, ← nsmul_eq_mul]
  refine (norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _ fun σ _ => ?_)
  have sign : ‖((Equiv.Perm.sign σ : ℤ) : 𝕜)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [norm_mul, sign, one_mul, norm_prod]
  calc ∏ i, ‖b.toMatrix v (σ i) i‖ ≤ ∏ i, c⁻¹ * ‖v i‖ :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => coord (v i) (σ i)
    _ = _ := by rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

/-- The `2ⁿ` terms of `det(1+H)`: in the term for `s` the edges `b_i` with `i ∈ s` are replaced by
`H b_i`. -/
theorem expand (b : Basis (Fin n) 𝕜 V) (H : V →L[𝕜] V) :
    det (1 + H) = ∑ s : Finset (Fin n), omega b (s.piecewise (fun i => H (b i)) b) := by
  have h := scales_det b (1 + H) (omega b) b
  rw [omega_basis, mul_one] at h
  rw [← h, ← AlternatingMap.map_add_univ]
  exact congrArg _ (funext fun i => add_comm (b i) (H (b i)))

/-- The terms with exactly one replacement add up to the trace. -/
theorem one_replaced (b : Basis (Fin n) 𝕜 V) (H : V →L[𝕜] V) :
    ∑ s : Finset (Fin n) with s.card = 1, omega b (s.piecewise (fun i => H (b i)) b) = tr H := by
  have h := adds_tr b H (omega b) b
  rw [omega_basis, mul_one] at h
  rw [← h]
  symm
  refine sum_bij (fun i _ => {i}) (fun i _ => by simp) (fun i _ j _ e => singleton_injective e)
    (fun s hs => ?_) (fun i _ => ?_)
  · obtain ⟨i, rfl⟩ := card_eq_one.1 (mem_filter.1 hs).2
    exact ⟨i, mem_univ i, rfl⟩
  · rw [piecewise_singleton]
    rfl

/-- `det(1+H) - 1 - tr H` consists of the terms with at least two replacements. -/
theorem remainder (b : Basis (Fin n) 𝕜 V) (H : V →L[𝕜] V) :
    det (1 + H) - 1 - tr H =
      ∑ s : Finset (Fin n) with 2 ≤ s.card, omega b (s.piecewise (fun i => H (b i)) b) := by
  have none : ∑ s : Finset (Fin n) with s.card = 0,
      omega b (s.piecewise (fun i => H (b i)) b) = 1 := by
    simp only [card_eq_zero, filter_eq', mem_univ, ite_true, sum_singleton, piecewise_empty]
    exact omega_basis b
  have split : ∀ g : Finset (Fin n) → 𝕜, ∑ s, g s =
      ∑ s with s.card = 0, g s + (∑ s with s.card = 1, g s + ∑ s with 2 ≤ s.card, g s) := by
    intro g
    simp only [sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    rcases h : s.card with _ | _ | k <;> simp
  rw [expand b H, split, none, one_replaced b H]
  ring

/-- A term with `m ≥ 2` replacements is at most a constant times `‖H‖²`, if `‖H‖ ≤ 1`. -/
theorem second_order (b : Basis (Fin n) 𝕜 V) :
    ∃ C : ℝ, ∀ H : V →L[𝕜] V, ‖H‖ ≤ 1 → ‖det (1 + H) - 1 - tr H‖ ≤ C * ‖H‖ ^ 2 := by
  obtain ⟨C, hC, bound⟩ := volume_bound b
  refine ⟨(univ.filter fun s : Finset (Fin n) => 2 ≤ s.card).card * (C * ∏ i, ‖b i‖),
    fun H hH => ?_⟩
  rw [remainder b H, mul_assoc, ← nsmul_eq_mul]
  refine (norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _ fun s hs => ?_)
  have edge (i : Fin n) : ‖s.piecewise (fun i => H (b i)) b i‖ ≤
      (if i ∈ s then ‖H‖ else 1) * ‖b i‖ := by
    by_cases hi : i ∈ s
    · simpa [hi] using H.le_opNorm (b i)
    · simp [hi]
  calc _ ≤ C * ∏ i, ‖s.piecewise (fun i => H (b i)) b i‖ := bound _
    _ ≤ C * ∏ i, (if i ∈ s then ‖H‖ else 1) * ‖b i‖ :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => edge i) hC
    _ = C * (∏ i, ‖b i‖) * ‖H‖ ^ s.card := by
        rw [prod_mul_distrib, prod_ite_mem, univ_inter, prod_const]
        ring
    _ ≤ C * (∏ i, ‖b i‖) * ‖H‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (norm_nonneg H) hH (mem_filter.1 hs).2) (by positivity)

variable [FiniteDimensional 𝕜 V]

variable (𝕜 V) in
/-- The trace is linear, and bounded because `L(V)` has finite dimension. -/
noncomputable def trL : (V →L[𝕜] V) →L[𝕜] 𝕜 :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.trace 𝕜 V).comp (ContinuousLinearMap.coeLM 𝕜 : (V →L[𝕜] V) →ₗ[𝕜] V →ₗ[𝕜] V))

theorem trL_apply (H : V →L[𝕜] V) : trL 𝕜 V H = tr H := rfl

/-- Part (a). -/
theorem at_identity : HasFDerivAt (det : (V →L[𝕜] V) → 𝕜) (trL 𝕜 V) 1 := by
  obtain ⟨C, h⟩ := second_order (finBasis 𝕜 V)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have one : det (1 : V →L[𝕜] V) = 1 := LinearMap.det_id
  have big : (fun H : V →L[𝕜] V => det (1 + H) - det (1 : V →L[𝕜] V) - trL 𝕜 V H) =O[𝓝 0]
      fun H => ‖H‖ ^ 2 := by
    refine .of_bound C ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : V →L[𝕜] V) one_pos] with H hH
    rw [one, trL_apply, norm_pow, norm_norm]
    exact h H (by simpa using hH)
  exact big.trans_isLittleO (isLittleO_norm_pow_id one_lt_two)

/-! ### Step 2. At an invertible map -/

omit [FiniteDimensional 𝕜 V] in
/-- The determinant is multiplicative, because factors of volumes are multiplied. -/
theorem det_mul (b : Basis (Fin n) 𝕜 V) (S T : V →L[𝕜] V) : det (S * T) = det S * det T :=
  (scales_unique b (scales_det b (S * T))).trans
    (scales_unique b (scales_comp (scales_det b S) (scales_det b T))).symm

/-- Part (b), where `B` is the inverse of `A`. -/
theorem at_invertible {A B : V →L[𝕜] V} (hAB : A * B = 1) (hBA : B * A = 1) :
    HasFDerivAt (det : (V →L[𝕜] V) → 𝕜)
      (det A • (trL 𝕜 V).comp (ContinuousLinearMap.mul 𝕜 (V →L[𝕜] V) B)) A := by
  -- `det X = det(A) det(A⁻¹X)`
  have factor : (det : (V →L[𝕜] V) → 𝕜) = fun X => det A * det (B * X) := by
    funext X
    rw [← det_mul (finBasis 𝕜 V), ← mul_assoc, hAB, one_mul]
  have inner : HasFDerivAt (fun X : V →L[𝕜] V => B * X)
      (ContinuousLinearMap.mul 𝕜 (V →L[𝕜] V) B) A :=
    (ContinuousLinearMap.mul 𝕜 (V →L[𝕜] V) B).hasFDerivAt
  have outer : HasFDerivAt (det : (V →L[𝕜] V) → 𝕜) (trL 𝕜 V) (B * A) := by
    rw [hBA]
    exact at_identity
  exact ((outer.comp A inner).const_mul (det A)).congr_of_eventuallyEq
    (.of_forall fun X => congrFun factor X)

/-! ### Step 3. Along the exponential -/

/-- `u(t) = det(exp(tA))` has the derivative `u(t) tr A`. -/
theorem derivative_along [CompleteSpace V] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V]
    (A : V →L[𝕜] V) (t : ℝ) :
    HasDerivAt (fun s : ℝ => det (Exponential.exp ((s : 𝕜) • A)))
      (det (Exponential.exp ((t : 𝕜) • A)) * tr A) t := by
  set E := Exponential.exp ((t : 𝕜) • A)
  set E' := Exponential.exp (-((t : 𝕜) • A))
  have hE : E * E' = 1 := Exponential.exp_mul_exp_neg _
  have hE' : E' * E = 1 := Exponential.exp_neg_mul_exp _
  have inner : HasDerivAt (fun s : ℝ => Exponential.exp ((s : 𝕜) • A)) (E * A) t := by
    have h := (Exponential.exponential A).2.2.1 t
    rw [← h.2]
    exact h.1
  have h := ((at_invertible hE hE').restrictScalars ℝ).comp_hasDerivAt t inner
  have value : det E * tr (E' * (E * A)) = det E * tr A := by rw [← mul_assoc, hE', one_mul]
  rw [← value]
  exact h

/-- Part (c). -/
theorem det_exp (A : V →L[𝕜] V) : det (Exponential.exp A) = NormedSpace.exp (tr A) := by
  have : CompleteSpace V := FiniteDimensional.completeSpace 𝕜 V
  let _ : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ 𝕜 V
  have : IsScalarTower ℝ 𝕜 V := .of_algebraMap_smul fun _ _ => rfl
  -- `u(t) e^{-t tr A}` has the derivative `0`
  have zero (t : ℝ) : HasDerivAt (fun s : ℝ => det (Exponential.exp ((s : 𝕜) • A)) *
      NormedSpace.exp (s • (-tr A))) 0 t := by
    convert (derivative_along A t).mul (hasDerivAt_exp_smul_const (-tr A) t) using 1
    ring
  have const := is_const_of_deriv_eq_zero (fun t => (zero t).differentiableAt)
    (fun t => (zero t).deriv) 1 0
  have start : det (1 : V →L[𝕜] V) = 1 := LinearMap.det_id
  simp only [RCLike.ofReal_one, RCLike.ofReal_zero, one_smul, zero_smul, Exponential.exp_zero,
    NormedSpace.exp_zero, start, mul_one] at const
  -- take `t = 1`
  calc _ = det (Exponential.exp A) * (NormedSpace.exp (-tr A) * NormedSpace.exp (tr A)) := by
        rw [← NormedSpace.exp_add_of_commute ((Commute.refl (tr A)).neg_left), neg_add_cancel,
          NormedSpace.exp_zero, mul_one]
    _ = _ := by rw [← mul_assoc, const, one_mul]

/-- `ana.linearise.determinant.proof`. First what `det` and `tr` are: the unique factors of
`lin.volume.scaling` and `lin.volume.trace`. Then parts (a), (b) and (c); `B` is the inverse of `A`,
and `NormedSpace.exp` is the exponential function of the numbers. -/
theorem determinant (𝕜 V : Type*) [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [FiniteDimensional 𝕜 V] :
    (∀ T : V →L[𝕜] V,
      (∀ δ, Scales (finrank 𝕜 V) (T : V →ₗ[𝕜] V) δ ↔ δ = det T) ∧
      (∀ τ, Adds (finrank 𝕜 V) (T : V →ₗ[𝕜] V) τ ↔ τ = tr T)) ∧
    (∃ L : (V →L[𝕜] V) →L[𝕜] 𝕜, HasFDerivAt det L (1 : V →L[𝕜] V) ∧ ∀ H, L H = tr H) ∧
    (∀ A B : V →L[𝕜] V, A * B = 1 → B * A = 1 →
      ∃ L : (V →L[𝕜] V) →L[𝕜] 𝕜, HasFDerivAt det L A ∧ ∀ H, L H = det A * tr (B * H)) ∧
    ∀ A : V →L[𝕜] V, det (Exponential.exp A) = NormedSpace.exp (tr A) := by
  let b := finBasis 𝕜 V
  refine ⟨fun T => ⟨fun δ => ⟨fun h => ?_, fun h => h ▸ scales_det b T⟩,
      fun τ => ⟨fun h => ?_, fun h => h ▸ adds_tr b T⟩⟩,
    ⟨trL 𝕜 V, at_identity, trL_apply⟩, fun A B hAB hBA => ⟨_, at_invertible hAB hBA, fun H => rfl⟩,
    det_exp⟩
  · exact (scales_unique b h).trans (scales_unique b (scales_det b T)).symm
  · exact (adds_unique b h).trans (adds_unique b (adds_tr b T)).symm

/-- The exponential on the right of (c) is the usual one, for real and for complex numbers. -/
example : (NormedSpace.exp : ℝ → ℝ) = Real.exp ∧ (NormedSpace.exp : ℂ → ℂ) = Complex.exp :=
  ⟨Real.exp_eq_exp_ℝ.symm, Complex.exp_eq_exp_ℂ.symm⟩

end Arche.Lessons.First.W5Linearise.Determinant
