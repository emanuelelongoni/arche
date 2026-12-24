import Arche.Lessons.FredholmDeterminant.Determinant
import Arche.Lessons.FredholmOperators.Alternative

noncomputable section
open Filter Topology
open scoped InnerProductSpace

namespace Arche.Lessons.FredholmDeterminant.Zero
open FredholmOperators FredholmOperators.HilbertSchmidt FredholmOperators.Trace
open Determinant

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local postfix:max "⋆" => ContinuousLinearMap.adjoint

/-! ### Step 1 -/

/-- `det 1 = 1`. -/
theorem det_zero : det (0 : H →L[ℂ] H) = 1 := by
  have h0 : FiniteRank (0 : H →L[ℂ] H) := .of_le ⊥ fun x => by simp
  rw [det_finite h0, detFin_eq 0 ⊥ fun x => by simp]
  exact LinearMap.det_eq_one_of_subsingleton _

/-- `(1+T)⁻¹ = 1 - T(1+T)⁻¹`, and `det(1+T) det((1+T)⁻¹) = 1`. -/
theorem inverse {T R : H →L[ℂ] H} (hT : TraceClass T) (h : (1 + T) * R = 1) :
    TraceClass (R - 1) ∧ det T * det (R - 1) = 1 := by
  have e : R - 1 = (-1 : ℂ) • (T * R) := by
    have : R + T * R = 1 := by rw [← h]; noncomm_ring
    rw [← this]; module
  have t : TraceClass (R - 1) := e ▸ (hT.mul_right R).smul (-1)
  refine ⟨t, ?_⟩
  rw [← (multiplicative hT t).2, add_sub_cancel, h, sub_self, det_zero]

/-! ### Step 2 -/

/-- If `1+T` is not invertible, it kills a unit vector: otherwise the kernel of `1+T*` would be
`0` too, and `1+T` would be bijective. -/
theorem kernel {T : H →L[ℂ] H} (hT : TraceClass T) (h : ¬ IsUnit (1 + T)) :
    ∃ x, ‖x‖ = 1 ∧ (1 + T) x = 0 := by
  by_contra! no
  refine h (isUnit_of_bijective ?_)
  have inj (x) (hx : (1 + T) x = 0) : x = 0 := by
    by_contra ne
    have n := norm_ne_zero_iff.mpr ne
    refine no ((‖x‖⁻¹ : ℂ) • x) ?_ (by rw [map_smul, hx, smul_zero])
    rw [norm_smul]; simp [n]
  have hK : Compact (-T) := hT.isCompact.neg
  obtain ⟨⟨_, fd, eq⟩, solve⟩ := Alternative.alternative (-T) hK
  have k : (1 - -T).ker = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun x hx => inj x ?_
    rw [← sub_neg_eq_add]; exact hx
  rw [k, finrank_bot] at eq
  have k' : (1 - (-T)⋆).ker = ⊥ := Submodule.finrank_eq_zero.mp eq.symm
  refine ⟨(injective_iff_map_eq_zero (1 + T)).mpr inj, fun y => ?_⟩
  obtain ⟨x, hx⟩ := (solve y).mpr fun z hz => by
    have : z ∈ (1 - (-T)⋆).ker := hz
    rw [k'] at this
    rw [(Submodule.mem_bot ℂ).mp this, inner_zero_right]
  exact ⟨x, by rw [← hx]; simp⟩

/-- `(1+T)(1-P) = 1+T` for the projection `P` to `ℂx`, and `det(1-P) = 0`. -/
theorem vanishes {T : H →L[ℂ] H} (hT : TraceClass T) (h : ¬ IsUnit (1 + T)) : det T = 0 := by
  obtain ⟨x, hx, kx⟩ := kernel hT h
  let W := Submodule.span ℂ {x}
  let P : H →L[ℂ] H := W.starProjection
  have hP (y) : (-P) y ∈ W := W.neg_mem (W.starProjection_apply_mem y)
  have fP : FiniteRank (-P) := .of_le W hP
  have kP : (1 + T) * P = 0 := by
    refine ContinuousLinearMap.ext fun y => ?_
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (W.starProjection_apply_mem y)
    change (1 + T) (W.starProjection y) = 0
    rw [← hc, map_smul, kx, smul_zero]
  have eq : (1 + T) * (1 + -P) - 1 = T := by
    rw [mul_add, mul_neg, kP]; simp
  have zero : det (-P) = 0 := by
    rw [det_finite fP, detFin_eq (-P) W hP]
    have : LinearMap.id + onSpace (-P) W hP = 0 := by
      refine LinearMap.ext fun w => Subtype.ext ?_
      change (w : H) + -(W.starProjection w) = 0
      rw [Submodule.starProjection_eq_self_iff.mpr w.2, add_neg_cancel]
    have one : Module.finrank ℂ W = 1 :=
      finrank_span_singleton (norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero))
    rw [this, LinearMap.det_zero, one, pow_one]
  have m := (multiplicative hT (.of_finiteRank fP)).2
  rwa [eq, zero, mul_zero] at m

/-- Part (a). -/
theorem unit_iff {T : H →L[ℂ] H} (hT : TraceClass T) : IsUnit (1 + T) ↔ det T ≠ 0 := by
  refine ⟨?_, fun h => by_contra fun k => h (vanishes hT k)⟩
  rintro ⟨u, hu⟩ h0
  have := (inverse hT (R := (↑u⁻¹ : H →L[ℂ] H)) (by rw [← hu]; exact u.mul_inv)).2
  rw [h0, zero_mul] at this
  exact zero_ne_one this

/-! ### Step 3 -/

omit [CompleteSpace H] in
/-- For `A` of finite rank let `U = AH` and `V = BU`, and restrict `B : U → V`, `A : V → U`. -/
theorem exchange_finite {A : H →L[ℂ] H} (hA : FiniteRank A) (B : H →L[ℂ] H) :
    detFin (A * B) = detFin (B * A) := by
  have : FiniteDimensional ℂ A.range := hA
  let U := A.range
  let V := U.map B.toLinearMap
  let β : U →ₗ[ℂ] V := B.toLinearMap.restrict fun x hx => ⟨x, hx, rfl⟩
  let α : V →ₗ[ℂ] U := A.toLinearMap.restrict fun x _ => ⟨x, rfl⟩
  rw [detFin_eq (A * B) U fun x => ⟨B x, rfl⟩, detFin_eq (B * A) V fun x => ⟨A x, ⟨x, rfl⟩, rfl⟩]
  change LinearMap.det (LinearMap.id + α ∘ₗ β) = LinearMap.det (LinearMap.id + β ∘ₗ α)
  let u := Module.finBasis ℂ U
  let v := Module.finBasis ℂ V
  rw [← LinearMap.det_toMatrix u, ← LinearMap.det_toMatrix v, map_add, map_add,
    LinearMap.toMatrix_id, LinearMap.toMatrix_id, LinearMap.toMatrix_comp u v u,
    LinearMap.toMatrix_comp v u v, Matrix.det_one_add_mul_comm]

/-- If operators `Aₙ` of finite rank satisfy `‖AₙB - AB‖₁ → 0` and `‖BAₙ - BA‖₁ → 0`, the limits
of `det(1 + AₙB) = det(1 + BAₙ)` agree. -/
theorem exchange_limit {α : Type*} {l : Filter α} [l.NeBot] {F : α → H →L[ℂ] H}
    {A B : H →L[ℂ] H} (hF : ∀ a, FiniteRank (F a)) (h1 : TraceClass (A * B))
    (h2 : TraceClass (B * A)) (l1 : Tendsto (fun a => traceNorm (F a * B - A * B)) l (𝓝 0))
    (l2 : Tendsto (fun a => traceNorm (B * F a - B * A)) l (𝓝 0)) :
    det (A * B) = det (B * A) := by
  have t := det_tendsto h1 (fun a => (hF a).mul_right B) l1
  simp only [exchange_finite (hF _) B] at t
  exact tendsto_nhds_unique t (det_tendsto h2 (fun a => (hF a).mul_left B) l2)

/-- Part (b) for a trace class operator `A`, with `Aₙ = Pₙ A Pₙ`. -/
theorem exchange_trace {A : H →L[ℂ] H} (hA : TraceClass A) (B : H →L[ℂ] H) :
    det (A * B) = det (B * A) := by
  let e := std H
  have c := TraceNorm.compress e hA
  have d (s) : TraceClass (proj e s * A * proj e s - A) :=
    ((hA.mul_left _).mul_right _).sub hA
  refine exchange_limit (l := atTop) (F := fun s => proj e s * A * proj e s)
    (fun s => by rw [mul_assoc]; exact TraceNorm.finiteRank_proj_mul _ _ _)
    (hA.mul_right B) (hA.mul_left B)
    (squeeze_zero (fun _ => TraceNorm.nonneg _) (fun s => ?_)
      (by simpa using c.mul_const ‖B‖))
    (squeeze_zero (fun _ => TraceNorm.nonneg _) (fun s => ?_)
      (by simpa using c.const_mul ‖B‖))
  · rw [← sub_mul]; exact TraceNorm.mul_right (d s) B
  · rw [← mul_sub]; exact TraceNorm.mul_left (d s) B

/-- Part (b) for Hilbert–Schmidt operators, with `Aₙ = Pₙ A`. -/
theorem exchange_hs {A B : H →L[ℂ] H} (hA : IsHS A) (hB : IsHS B) :
    det (A * B) = det (B * A) := by
  let e := std H
  have c := TraceNorm.left_tendsto e hA
  have d (s) : IsHS (proj e s * A - A) := TraceNorm.hs_sub (hA.comp_left _).1 hA
  refine exchange_limit (l := atTop) (F := fun s => proj e s * A)
    (fun s => TraceNorm.finiteRank_proj_mul _ _ _) (.product hA hB) (.product hB hA)
    (squeeze_zero (fun _ => TraceNorm.nonneg _) (fun s => ?_)
      (by simpa using c.mul_const (hsNorm B)))
    (squeeze_zero (fun _ => TraceNorm.nonneg _) (fun s => ?_)
      (by simpa using c.const_mul (hsNorm B)))
  · rw [← sub_mul]; exact TraceNorm.product (d s) hB
  · rw [← mul_sub]; exact TraceNorm.product hB (d s)

/-- ana.fredholm.determinant-zero.proof, all parts. `det T` stands for the `det(1+T)` of the
text, so `det((1+T)⁻¹)` is `det (R - 1)` for the inverse `R`. -/
theorem determinantZero :
    (∀ T ∈ Trace.space H, (IsUnit (1 + T) ↔ det T ≠ 0) ∧
      ∀ R : H →L[ℂ] H, (1 + T) * R = 1 → R * (1 + T) = 1 →
        R - 1 ∈ Trace.space H ∧ det (R - 1) = (det T)⁻¹) ∧
    (∀ A ∈ Trace.space H, ∀ B : H →L[ℂ] H, det (A * B) = det (B * A)) ∧
    (∀ A B : H →L[ℂ] H, IsHS A → IsHS B → det (A * B) = det (B * A)) := by
  refine ⟨fun T hT => ⟨unit_iff hT, fun R h _ => ?_⟩, fun A hA B => exchange_trace hA B,
    fun A B hA hB => exchange_hs hA hB⟩
  obtain ⟨t, d⟩ := inverse hT h
  exact ⟨t, eq_inv_of_mul_eq_one_right d⟩

end Arche.Lessons.FredholmDeterminant.Zero
