import Arche.Lessons.FredholmOperators.HilbertSchmidt
import Mathlib.Analysis.InnerProductSpace.Trace

noncomputable section
open Filter Topology
open scoped InnerProductSpace

namespace Arche.Lessons.FredholmOperators.Trace
open HilbertSchmidt

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*}

local postfix:max "⋆" => ContinuousLinearMap.adjoint

/-- A trace class operator: a finite sum of products of two Hilbert–Schmidt operators. -/
def TraceClass (T : H →L[ℂ] H) : Prop :=
  ∃ (n : ℕ) (A B : Fin n → H →L[ℂ] H), (∀ r, IsHS (A r) ∧ IsHS (B r)) ∧ T = ∑ r, A r * B r

/-- The trace, computed with one chosen basis. In the convention of Mathlib the inner product
is linear in the second place, so `⟪eᵢ, T eᵢ⟫` is the `⟨T eᵢ, eᵢ⟩` of the text. -/
def trace (T : H →L[ℂ] H) : ℂ := ∑' i, ⟪std H i, T (std H i)⟫_ℂ

/-! ### Step 1 -/

omit [CompleteSpace H] in
lemma TraceClass.product {X Y : H →L[ℂ] H} (hX : IsHS X) (hY : IsHS Y) : TraceClass (X * Y) :=
  ⟨1, fun _ => X, fun _ => Y, fun _ => ⟨hX, hY⟩, by simp⟩

omit [CompleteSpace H] in
lemma TraceClass.zero : TraceClass (0 : H →L[ℂ] H) := ⟨0, 0, 0, fun r => r.elim0, by simp⟩

omit [CompleteSpace H] in
theorem TraceClass.add {S T : H →L[ℂ] H} (hS : TraceClass S) (hT : TraceClass T) :
    TraceClass (S + T) := by
  obtain ⟨n, A, B, h, rfl⟩ := hS
  obtain ⟨m, C, D, k, rfl⟩ := hT
  refine ⟨n + m, Fin.append A C, Fin.append B D, fun r => ?_, by simp [Fin.sum_univ_add]⟩
  refine Fin.addCases (fun i => ?_) (fun i => ?_) r
  · simpa using h i
  · simpa using k i

theorem TraceClass.mul_left {T : H →L[ℂ] H} (hT : TraceClass T) (A : H →L[ℂ] H) :
    TraceClass (A * T) := by
  obtain ⟨n, X, Y, h, rfl⟩ := hT
  exact ⟨n, fun r => A * X r, Y, fun r => ⟨((h r).1.comp_left A).1, (h r).2⟩,
    by simp [Finset.mul_sum, mul_assoc]⟩

theorem TraceClass.mul_right {T : H →L[ℂ] H} (hT : TraceClass T) (A : H →L[ℂ] H) :
    TraceClass (T * A) := by
  obtain ⟨n, X, Y, h, rfl⟩ := hT
  exact ⟨n, X, fun r => Y r * A, fun r => ⟨(h r).1, ((h r).2.comp_right A).1⟩,
    by simp [Finset.sum_mul, mul_assoc]⟩

theorem TraceClass.smul {T : H →L[ℂ] H} (hT : TraceClass T) (c : ℂ) : TraceClass (c • T) := by
  simpa using hT.mul_left (c • 1)

theorem TraceClass.sub {S T : H →L[ℂ] H} (hS : TraceClass S) (hT : TraceClass T) :
    TraceClass (S - T) := by
  simpa [sub_eq_add_neg] using hS.add (hT.smul (-1))

theorem TraceClass.isCompact {T : H →L[ℂ] H} (hT : TraceClass T) : IsCompactOperator T := by
  obtain ⟨n, X, Y, h, rfl⟩ := hT
  exact (compactOperator (RingHom.id ℂ) H H).sum_mem fun r _ =>
    ((h r).1.comp_right (Y r)).1.isCompact

/-- `F = PF` with the projection `P` to the image of `F`. -/
theorem TraceClass.of_finiteRank {F : H →L[ℂ] H} (hF : FiniteRank F) : TraceClass F := by
  have : FiniteDimensional ℂ F.range := hF
  have hP : FiniteRank F.range.starProjection :=
    FiniteRank.of_le F.range fun x => F.range.starProjection_apply_mem x
  have e : F = F.range.starProjection * F := ContinuousLinearMap.ext fun x =>
    (Submodule.starProjection_eq_self_iff.mpr (show F x ∈ F.range from ⟨x, rfl⟩)).symm
  rw [e]
  exact .product (isHS_of_finiteRank _ hP) (isHS_of_finiteRank _ hF)

variable (H) in
/-- The vector space of the trace class operators. -/
def space : Submodule ℂ (H →L[ℂ] H) where
  carrier := {T | TraceClass T}
  add_mem' h k := h.add k
  zero_mem' := .zero
  smul_mem' c _ h := h.smul c

/-! ### Step 2 -/

omit [CompleteSpace H] in
lemma polarization (x y : H) :
    ⟪y, x⟫_ℂ = (∑ r ∈ Finset.range 4, Complex.I ^ r * (‖x + Complex.I ^ r • y‖ ^ 2 : ℝ)) / 4 := by
  have h := congrArg (starRingEnd ℂ) (inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) x y)
  rw [inner_conj_symm] at h
  rw [h]
  have four : (starRingEnd ℂ) 4 = 4 := Complex.conj_ofNat 4
  simp [Finset.sum_range_succ, pow_succ, ← sub_eq_add_neg, four]
  ring

/-- The number `(X,Y)`, given by norms that do not depend on a basis. -/
def pair (X Y : H →L[ℂ] H) : ℂ :=
  (∑ r ∈ Finset.range 4, Complex.I ^ r * (hsNorm (X + Complex.I ^ r • Y) ^ 2 : ℝ)) / 4

theorem pair_hasSum (e : HilbertBasis ι ℂ H) {X Y : H →L[ℂ] H} (hX : IsHS X) (hY : IsHS Y) :
    HasSum (fun i => ⟪Y (e i), X (e i)⟫_ℂ) (pair X Y) := by
  have t (r : ℕ) : HasSum
      (fun i => Complex.I ^ r * ((‖X (e i) + Complex.I ^ r • Y (e i)‖ ^ 2 : ℝ) : ℂ))
      (Complex.I ^ r * ((hsNorm (X + Complex.I ^ r • Y) ^ 2 : ℝ) : ℂ)) :=
    (Complex.hasSum_ofReal.mpr ((hX.add (hY.smul (Complex.I ^ r)).1).1.hasSum e)).mul_left _
  have s := (hasSum_sum fun r (_ : r ∈ Finset.range 4) => t r).div_const 4
  exact s.congr_fun fun i => polarization (X (e i)) (Y (e i))

theorem pair_summable (e : HilbertBasis ι ℂ H) {X Y : H →L[ℂ] H} (hX : IsHS X) (hY : IsHS Y) :
    Summable fun i => ‖⟪Y (e i), X (e i)⟫_ℂ‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_)
    ((hX.hasSum e).summable.add (hY.hasSum e).summable)
  have := norm_inner_le_norm (𝕜 := ℂ) (Y (e i)) (X (e i))
  nlinarith [sq_nonneg (‖X (e i)‖ - ‖Y (e i)‖), sq_nonneg ‖X (e i)‖, sq_nonneg ‖Y (e i)‖]

theorem pair_adjoint {X Y : H →L[ℂ] H} (hX : IsHS X) (hY : IsHS Y) :
    pair X Y = pair Y⋆ X⋆ := by
  unfold pair
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  have e : Y⋆ + Complex.I ^ r • X⋆ = Complex.I ^ r • (X + Complex.I ^ r • Y)⋆ := by
    have u : Complex.I ^ r * (starRingEnd ℂ) (Complex.I ^ r) = 1 := by
      rw [Complex.mul_conj']; simp
    rw [map_add, map_smulₛₗ, smul_add, smul_smul, u, one_smul, add_comm]
  have h := (hX.add (hY.smul (Complex.I ^ r)).1).1.adjoint.smul (Complex.I ^ r)
  rw [e, h.2, hsNorm_adjoint]
  simp

/-! ### Step 3 -/

/-- The series for the trace converges, absolutely, for every basis and to the same number. -/
theorem trace_hasSum (e : HilbertBasis ι ℂ H) {T : H →L[ℂ] H} (hT : TraceClass T) :
    (Summable fun i => ‖⟪e i, T (e i)⟫_ℂ‖) ∧ HasSum (fun i => ⟪e i, T (e i)⟫_ℂ) (trace T) := by
  obtain ⟨n, A, B, h, eq⟩ := hT
  have term (x : H) : ⟪x, T x⟫_ℂ = ∑ r, ⟪(A r)⋆ x, B r x⟫_ℂ := by
    simp [eq, inner_sum, ContinuousLinearMap.adjoint_inner_left]
  have t : trace T = ∑ r, pair (B r) (A r)⋆ := by
    unfold trace
    simp only [term]
    exact (hasSum_sum fun r _ => pair_hasSum (std H) (h r).2 (h r).1.adjoint).tsum_eq
  simp only [term, t]
  refine ⟨?_, hasSum_sum fun r _ => pair_hasSum e (h r).2 (h r).1.adjoint⟩
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => norm_sum_le _ _)
    (summable_sum fun r (_ : r ∈ Finset.univ) => pair_summable e (h r).2 (h r).1.adjoint)

theorem trace_add {S T : H →L[ℂ] H} (hS : TraceClass S) (hT : TraceClass T) :
    trace (S + T) = trace S + trace T :=
  (trace_hasSum (std H) (hS.add hT)).2.unique
    (by simpa [inner_add_right] using ((trace_hasSum (std H) hS).2.add (trace_hasSum (std H) hT).2))

theorem trace_smul {T : H →L[ℂ] H} (hT : TraceClass T) (c : ℂ) :
    trace (c • T) = c * trace T :=
  (trace_hasSum (std H) (hT.smul c)).2.unique
    (by simpa [inner_smul_right] using ((trace_hasSum (std H) hT).2.mul_left c))

theorem trace_sub {S T : H →L[ℂ] H} (hS : TraceClass S) (hT : TraceClass T) :
    trace (S - T) = trace S - trace T := by
  have := trace_add hS (hT.smul (-1))
  rw [trace_smul hT] at this
  simpa [sub_eq_add_neg] using this

/-! ### Step 4 -/

/-- If `TH ⊆ W` with `dim W < ∞`, the trace is that of the linear map `W → W`. -/
theorem trace_eq (T : H →L[ℂ] H) (W : Submodule ℂ H) [FiniteDimensional ℂ W]
    (hW : ∀ x, T x ∈ W) :
    trace T = LinearMap.trace ℂ W ((T.toLinearMap.restrict fun x _ => hW x) : W →ₗ[ℂ] W) := by
  obtain ⟨w, e, g, hg, hv, perp⟩ := extend W
  have h := (trace_hasSum e (.of_finiteRank (FiniteRank.of_le W hW))).2
  have z (j) (hj : j ∉ Set.range g) : ⟪e j, T (e j)⟫_ℂ = 0 := by
    rw [inner_eq_zero_symm]
    exact perp j hj _ (hW _)
  rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℂ W)]
  have h' : HasSum (fun i => ⟪e (g i), T (e (g i))⟫_ℂ) (trace T) := (hg.hasSum_iff z).mpr h
  rw [← h'.tsum_eq, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hv]
  rfl

/-! ### Step 5 -/

theorem trace_product {A B : H →L[ℂ] H} (hA : IsHS A) (hB : IsHS B) :
    trace (A * B) = pair B A⋆ := by
  refine (trace_hasSum (std H) (.product hA hB)).2.unique ?_
  simpa [ContinuousLinearMap.adjoint_inner_left] using pair_hasSum (std H) hB hA.adjoint

theorem trace_comm {A B : H →L[ℂ] H} (hA : IsHS A) (hB : IsHS B) :
    trace (A * B) = trace (B * A) := by
  rw [trace_product hA hB, pair_adjoint hB hA.adjoint, ContinuousLinearMap.adjoint_adjoint,
    trace_product hB hA]

lemma trace_sum {n : ℕ} (F : Fin n → H →L[ℂ] H) (h : ∀ r, TraceClass (F r)) :
    trace (∑ r, F r) = ∑ r, trace (F r) := by
  have t : TraceClass (∑ r, F r) := (space H).sum_mem fun r _ => h r
  refine (trace_hasSum (std H) t).2.unique ?_
  simpa [inner_sum] using hasSum_sum fun r (_ : r ∈ Finset.univ) => (trace_hasSum (std H) (h r)).2

theorem trace_comm' {A : H →L[ℂ] H} (hA : TraceClass A) (B : H →L[ℂ] H) :
    trace (A * B) = trace (B * A) := by
  obtain ⟨n, X, Y, h, rfl⟩ := hA
  rw [Finset.sum_mul, Finset.mul_sum,
    trace_sum _ fun r => (TraceClass.product (h r).1 (h r).2).mul_right B,
    trace_sum _ fun r => (TraceClass.product (h r).1 (h r).2).mul_left B]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hX := (h r).1
  have hY := (h r).2
  calc trace (X r * Y r * B) = trace (Y r * B * X r) := by
        rw [mul_assoc]; exact trace_comm hX (hY.comp_right B).1
    _ = trace (B * (X r * Y r)) := by
        rw [mul_assoc, ← mul_assoc B]; exact trace_comm hY (hX.comp_left B).1

/-- ana.fredholm.trace.proof, all parts. The trace class operators are the subspace `space H`. -/
theorem traceClass :
    (∀ T ∈ space H, (∀ A : H →L[ℂ] H, A * T ∈ space H ∧ T * A ∈ space H) ∧
      IsCompactOperator T) ∧
    (∀ F : H →L[ℂ] H, FiniteRank F → F ∈ space H) ∧
    (∀ T ∈ space H, ∀ (w : Set H) (e : HilbertBasis w ℂ H),
      (Summable fun i => ‖⟪e i, T (e i)⟫_ℂ‖) ∧ trace T = ∑' i, ⟪e i, T (e i)⟫_ℂ) ∧
    (∀ S ∈ space H, ∀ T ∈ space H, ∀ c : ℂ, trace (S + c • T) = trace S + c * trace T) ∧
    (∀ (T : H →L[ℂ] H) (W : Submodule ℂ H) [FiniteDimensional ℂ W] (hW : ∀ x, T x ∈ W),
      trace T = LinearMap.trace ℂ W (T.toLinearMap.restrict fun x _ => hW x)) ∧
    (∀ A B : H →L[ℂ] H, IsHS A → IsHS B → trace (A * B) = trace (B * A)) ∧
    (∀ A ∈ space H, ∀ B : H →L[ℂ] H, trace (A * B) = trace (B * A)) := by
  refine ⟨fun T hT => ⟨fun A => ⟨hT.mul_left A, hT.mul_right A⟩, hT.isCompact⟩,
    fun F hF => .of_finiteRank hF, fun T hT w e => ?_, fun S hS T hT c => ?_,
    fun T W _ hW => trace_eq T W hW, fun A B hA hB => trace_comm hA hB,
    fun A hA B => trace_comm' hA B⟩
  · exact ⟨(trace_hasSum e hT).1, (trace_hasSum e hT).2.tsum_eq.symm⟩
  · rw [trace_add hS (hT.smul c), trace_smul hT]

end Arche.Lessons.FredholmOperators.Trace
