import Arche.Lessons.Contractions.InverseFunction

set_option autoImplicit false

/-!
# Squaring a matrix

Certificate for `ana.linearise.eg-square`. The space `M_n` with any norm is a real normed space `E`
with a linear bijection `e` onto the `n` by `n` matrices: every norm on the matrices arises in this
way, and nothing is assumed about products. The map `f` is the square, read in `E`.
-/

namespace Arche.Lessons.First.W5Linearise.Squares

open Filter Topology Asymptotics Matrix

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The square of a matrix. -/
def f (e : E ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) (A : E) : E := e.symm (e A * e A)

/-! ### The derivative -/

section Derivative
variable [FiniteDimensional ℝ E] (e : E ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)

/-- The product of two matrices, bounded because the dimension is finite. -/
noncomputable def P : E →L[ℝ] E →L[ℝ] E :=
  LinearMap.toContinuousBilinearMap
    (((LinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).compl₁₂ e.toLinearMap e.toLinearMap).compr₂
      e.symm.toLinearMap)

theorem P_apply (A B : E) : e (P e A B) = e A * e B := e.apply_symm_apply _

/-- The linear map `H ↦ AH + HA`. -/
noncomputable def D (A : E) : E →L[ℝ] E := P e A + (P e).flip A

theorem D_apply (A H : E) : e (D e A H) = e A * e H + e H * e A := by
  change e (P e A H + P e H A) = _
  rw [map_add, P_apply, P_apply]

/-- `(A+H)² = A² + AH + HA + H²`, so the error is `H²`. -/
theorem square (A H : E) : f e (A + H) - f e A - D e A H = P e H H := by
  apply e.injective
  rw [map_sub, map_sub, D_apply, P_apply, f, f, e.apply_symm_apply, e.apply_symm_apply, map_add]
  noncomm_ring

/-- `H²` is of second order. -/
theorem hasFDerivAt_f (A : E) : HasFDerivAt (f e) (D e A) A := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [square]
  have big : (fun H : E => P e H H) =O[𝓝 0] fun H => ‖H‖ ^ 2 :=
    .of_bound ‖P e‖ (.of_forall fun H => by
      rw [norm_pow, norm_norm, pow_two, ← mul_assoc]
      exact (P e).le_opNorm₂ H H)
  exact big.trans_isLittleO (isLittleO_norm_pow_id one_lt_two)

/-! ### At the identity -/

theorem contDiff_f : ContDiff ℝ 1 (f e) :=
  (P e).isBoundedBilinearMap.contDiff.comp (contDiff_id.prodMk contDiff_id)

theorem D_one (H : E) : D e (e.symm 1) H = (2 : ℝ) • H := by
  apply e.injective
  rw [D_apply, e.apply_symm_apply, one_mul, mul_one, map_smul, two_smul]

/-- `H ↦ 2H` can be inverted. -/
theorem D_one_invertible : (D e (e.symm 1)).IsInvertible := by
  refine ⟨ContinuousLinearEquiv.ofContinuousLinearMap (D e (e.symm 1))
    ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ E) (ContinuousLinearMap.ext fun H => ?_)
    (ContinuousLinearMap.ext fun H => ?_), rfl⟩
  · rw [ContinuousLinearMap.comp_apply, D_one]
    simp
  · rw [ContinuousLinearMap.comp_apply, D_one]
    simp

/-- One square root near `1`, by the inverse function theorem. -/
theorem root [NeZero n] : ∃ W V : Set E, IsOpen W ∧ IsOpen V ∧ e.symm 1 ∈ W ∧ e.symm 1 ∈ V ∧
    ∀ B ∈ V, ∃! X, X ∈ W ∧ e X * e X = e B := by
  have : Nontrivial E := e.toEquiv.nontrivial
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨W, V, hW, hV, -, h1, h1', hb, -⟩ :=
    Contractions.InverseFunction.localInverse isOpen_univ (contDiff_f e).contDiffOn
      (Set.mem_univ (e.symm 1)) (by
        rw [(hasFDerivAt_f e _).fderiv]
        exact D_one_invertible e)
  have one : f e (e.symm 1) = e.symm 1 := by simp [f]
  have iff (X B : E) : f e X = B ↔ e X * e X = e B := e.toEquiv.symm_apply_eq
  refine ⟨W, V, hW, hV, h1, one ▸ h1', fun B hB => ?_⟩
  obtain ⟨X, hX, h⟩ := hb.surjOn hB
  exact ⟨X, ⟨hX, (iff X B).1 h⟩, fun Y hY => hb.injOn hY.1 hX (((iff Y B).2 hY.2).trans h.symm)⟩

end Derivative

/-! ### No matrix `2A` -/

/-- If `AH + HA` is `CH` for all `H`, or `HC` for all `H`, then `C = 2A`; and `2A` describes the map
in one of these ways if and only if `A` commutes with every `H`. -/
theorem no_matrix (A : Matrix (Fin n) (Fin n) ℝ) :
    (∀ C : Matrix (Fin n) (Fin n) ℝ,
      ((∀ H, A * H + H * A = C * H) ∨ ∀ H, A * H + H * A = H * C) → C = (2 : ℝ) • A) ∧
    ((∀ H, A * H + H * A = ((2 : ℝ) • A) * H) ↔ ∀ H, A * H = H * A) ∧
    ((∀ H, A * H + H * A = H * ((2 : ℝ) • A)) ↔ ∀ H, A * H = H * A) := by
  refine ⟨?_, forall_congr' fun H => ?_, forall_congr' fun H => ?_⟩
  · rintro C (h | h) <;> simpa [two_smul] using (h 1).symm
  · rw [smul_mul_assoc, two_smul, add_right_inj, eq_comm]
  · rw [mul_smul_comm, two_smul, add_left_inj]

/-! ### At a reflection -/

/-- The reflection. -/
def S : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

theorem anticommutes (b c : ℝ) : S * !![0, b; c, 0] + !![0, b; c, 0] * S = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [S]

theorem roots (b : ℝ) : !![1, b; 0, -1] * !![1, b; 0, -1] = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- In every neighbourhood of `S` there are infinitely many matrices `(1, b; 0, -1)`. -/
theorem infinitely_many (e : E ≃ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) {U : Set E}
    (hU : U ∈ 𝓝 (e.symm S)) : {b : ℝ | e.symm !![1, b; 0, -1] ∈ U}.Infinite := by
  have line (b : ℝ) : e.symm !![1, b; 0, -1] = e.symm S + b • e.symm !![0, 1; 0, 0] := by
    rw [← map_smul, ← map_add]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S]
  have cont : Continuous fun b : ℝ => e.symm !![1, b; 0, -1] := by
    simp only [line]
    fun_prop
  refine infinite_of_mem_nhds (0 : ℝ) (cont.continuousAt.preimage_mem_nhds ?_)
  simpa [line] using hU

/-- `ana.linearise.eg-square`, for `n ≥ 1`. In this order: the derivative at every `A`; no matrix
describes it unless `A` commutes with every `H`; the case `n = 1`; the identity; the reflection. -/
theorem squares :
    (∀ (n : ℕ) [NeZero n] (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (e : E ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ),
      (∀ A : E, ∃ L : E →L[ℝ] E, HasFDerivAt (fun X => e.symm (e X * e X)) L A ∧
        ∀ H, e (L H) = e A * e H + e H * e A) ∧
      (∃ L : E ≃L[ℝ] E, HasFDerivAt (fun X => e.symm (e X * e X)) (L : E →L[ℝ] E) (e.symm 1) ∧
        ∀ H, L H = (2 : ℝ) • H) ∧
      ∃ W V : Set E, IsOpen W ∧ IsOpen V ∧ e.symm 1 ∈ W ∧ e.symm 1 ∈ V ∧
        ∀ B ∈ V, ∃! X, X ∈ W ∧ e X * e X = e B) ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
      (∀ C : Matrix (Fin n) (Fin n) ℝ,
        ((∀ H, A * H + H * A = C * H) ∨ ∀ H, A * H + H * A = H * C) → C = (2 : ℝ) • A) ∧
      ((∀ H, A * H + H * A = ((2 : ℝ) • A) * H) ↔ ∀ H, A * H = H * A) ∧
      ((∀ H, A * H + H * A = H * ((2 : ℝ) • A)) ↔ ∀ H, A * H = H * A)) ∧
    (∀ A H : Matrix (Fin 1) (Fin 1) ℝ, A * H + H * A = ((2 : ℝ) • A) * H) ∧
    ((∀ b c : ℝ, S * !![0, b; c, 0] + !![0, b; c, 0] * S = 0) ∧ IsUnit S ∧ S * S = 1 ∧
      (∀ b : ℝ, !![1, b; 0, -1] * !![1, b; 0, -1] = (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
        (e : E ≃ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ),
        (∀ L : E →L[ℝ] E, HasFDerivAt (fun X => e.symm (e X * e X)) L (e.symm S) →
          ¬ Function.Injective L) ∧
        ∀ U ∈ 𝓝 (e.symm S), {b : ℝ | e.symm !![1, b; 0, -1] ∈ U}.Infinite ∧
          {X ∈ U | e X * e X = 1}.Infinite) := by
  have SS : S * S = 1 := roots 0
  refine ⟨fun n _ E _ _ e => ?_, fun n => no_matrix, fun A H => ?_, anticommutes,
    ⟨⟨S, S, SS, SS⟩, rfl⟩, SS, roots, fun E _ _ e => ⟨fun L hL inj => ?_, fun U hU =>
      ⟨infinitely_many e hU, ?_⟩⟩⟩
  · have : FiniteDimensional ℝ E := Module.Finite.equiv e.symm
    obtain ⟨L, hL⟩ := D_one_invertible e
    exact ⟨fun A => ⟨D e A, hasFDerivAt_f e A, D_apply e A⟩,
      ⟨L, hL ▸ hasFDerivAt_f e _, fun H => (DFunLike.congr_fun hL H).trans (D_one e H)⟩, root e⟩
  · refine (no_matrix A).2.1.2 (fun H => ?_) H
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, mul_comm]
  · -- the matrix with `b = 1` and `c = 0` is sent to `0`
    have : FiniteDimensional ℝ E := Module.Finite.equiv e.symm
    have zero : L (e.symm !![0, 1; 0, 0]) = L 0 := by
      apply e.injective
      rw [hL.unique (hasFDerivAt_f e _), D_apply, e.apply_symm_apply, e.apply_symm_apply,
        anticommutes, map_zero, map_zero]
    have := e.symm.injective ((inj zero).trans (map_zero e.symm).symm)
    simpa using congrFun (congrFun this 0) 1
  · refine ((infinitely_many e hU).image (f := fun b : ℝ => e.symm !![1, b; 0, -1])
      fun b _ c _ h => ?_).mono ?_
    · simpa using congrFun (congrFun (e.symm.injective h) 0) 1
    · rintro _ ⟨b, hb, rfl⟩
      exact ⟨hb, by simpa only [e.apply_symm_apply] using roots b⟩

end Arche.Lessons.First.W5Linearise.Squares
