import Arche.Lessons.FredholmDeterminant.Shared

noncomputable section
open Filter Topology
open scoped InnerProductSpace ENNReal

namespace Arche.Lessons.FredholmDeterminant.TraceNorm
open FredholmOperators FredholmOperators.HilbertSchmidt FredholmOperators.Trace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*}

local postfix:max "⋆" => ContinuousLinearMap.adjoint

/-! ### Step 1 -/

lemma sums_nonneg {T : H →L[ℂ] H} {s : ℝ} (h : s ∈ sums T) : 0 ≤ s := by
  obtain ⟨n, A, B, _, _, rfl⟩ := h
  exact Finset.sum_nonneg fun r _ => mul_nonneg (hsNorm_nonneg _) (hsNorm_nonneg _)

lemma bdd (T : H →L[ℂ] H) : BddBelow (sums T) := ⟨0, fun _ => sums_nonneg⟩

lemma sums_nonempty {T : H →L[ℂ] H} (hT : TraceClass T) : (sums T).Nonempty := by
  obtain ⟨n, A, B, h, e⟩ := hT
  exact ⟨_, n, A, B, h, e, rfl⟩

lemma nonneg (T : H →L[ℂ] H) : 0 ≤ traceNorm T := Real.sInf_nonneg fun _ => sums_nonneg

/-- A bound for all the sums is a bound for `‖T‖₁`. -/
lemma le_of_sums {T : H →L[ℂ] H} (hT : TraceClass T) {c : ℝ} (h : ∀ s ∈ sums T, c ≤ s) :
    c ≤ traceNorm T := le_csInf (sums_nonempty hT) h

/-- `‖AB‖₁ ≤ ‖A‖₂ ‖B‖₂`, by definition. -/
theorem product {A B : H →L[ℂ] H} (hA : IsHS A) (hB : IsHS B) :
    traceNorm (A * B) ≤ hsNorm A * hsNorm B :=
  csInf_le (bdd _) ⟨1, fun _ => A, fun _ => B, fun _ => ⟨hA, hB⟩, by simp, by simp⟩

/-- `CTD = ∑ (C A_r)(B_r D)`. -/
theorem sandwich {T : H →L[ℂ] H} (hT : TraceClass T) (C D : H →L[ℂ] H) :
    traceNorm (C * T * D) ≤ ‖C‖ * traceNorm T * ‖D‖ := by
  have key : ∀ s ∈ sums T, traceNorm (C * T * D) ≤ (‖C‖ * ‖D‖) * s := by
    rintro _ ⟨n, A, B, h, rfl, rfl⟩
    refine (csInf_le (bdd _) ⟨n, fun r => C * A r, fun r => B r * D, fun r =>
      ⟨((h r).1.comp_left C).1, ((h r).2.comp_right D).1⟩,
      by simp [Finset.mul_sum, Finset.sum_mul, mul_assoc], rfl⟩).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    calc hsNorm (C * A r) * hsNorm (B r * D)
        ≤ (‖C‖ * hsNorm (A r)) * (hsNorm (B r) * ‖D‖) :=
          mul_le_mul ((h r).1.comp_left C).2 ((h r).2.comp_right D).2 (hsNorm_nonneg _)
            (mul_nonneg (norm_nonneg _) (hsNorm_nonneg _))
      _ = _ := by ring
  have inf : traceNorm (C * T * D) ≤ (‖C‖ * ‖D‖) * traceNorm T := by
    unfold traceNorm at key ⊢
    rw [← smul_eq_mul (‖C‖ * ‖D‖), ← Real.sInf_smul_of_nonneg (by positivity)]
    refine le_csInf ((sums_nonempty hT).image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    exact key s hs
  linarith

theorem mul_left {T : H →L[ℂ] H} (hT : TraceClass T) (C : H →L[ℂ] H) :
    traceNorm (C * T) ≤ ‖C‖ * traceNorm T := by
  have h := sandwich hT C 1
  rw [mul_one] at h
  exact h.trans (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (nonneg _))
    ContinuousLinearMap.norm_id_le)

theorem mul_right {T : H →L[ℂ] H} (hT : TraceClass T) (D : H →L[ℂ] H) :
    traceNorm (T * D) ≤ traceNorm T * ‖D‖ := by
  have h := sandwich hT 1 D
  rw [one_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (nonneg _)
    ContinuousLinearMap.norm_id_le) (norm_nonneg _))

lemma smul_le {T : H →L[ℂ] H} (hT : TraceClass T) (c : ℂ) :
    traceNorm (c • T) ≤ ‖c‖ * traceNorm T := by
  have h := mul_left hT (c • 1)
  rw [smul_mul_assoc, one_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (nonneg _))
  exact (norm_smul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
    ContinuousLinearMap.norm_id_le)

lemma zero : traceNorm (0 : H →L[ℂ] H) = 0 :=
  le_antisymm (csInf_le (bdd _) ⟨0, 0, 0, fun r => r.elim0, by simp, by simp⟩) (nonneg _)

/-- For `c ≠ 0` the same inequality for `c⁻¹` and `cT` gives equality. -/
theorem smul {T : H →L[ℂ] H} (hT : TraceClass T) (c : ℂ) :
    traceNorm (c • T) = ‖c‖ * traceNorm T := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [zero]
  refine le_antisymm (smul_le hT c) ?_
  have h := smul_le (hT.smul c) c⁻¹
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul, norm_inv] at h
  have pos := norm_pos_iff.mpr hc
  calc ‖c‖ * traceNorm T ≤ ‖c‖ * (‖c‖⁻¹ * traceNorm (c • T)) :=
        mul_le_mul_of_nonneg_left h pos.le
    _ = _ := by field_simp

/-- Put together, sums for `S` and for `T` form a sum for `S + T`. -/
theorem add {S T : H →L[ℂ] H} (hS : TraceClass S) (hT : TraceClass T) :
    traceNorm (S + T) ≤ traceNorm S + traceNorm T := by
  have key : ∀ s ∈ sums S, ∀ t ∈ sums T, traceNorm (S + T) ≤ s + t := by
    rintro _ ⟨n, A, B, h, rfl, rfl⟩ _ ⟨m, C, D, k, rfl, rfl⟩
    refine csInf_le (bdd _) ⟨n + m, Fin.append A C, Fin.append B D, fun r => ?_,
      by simp [Fin.sum_univ_add], by simp [Fin.sum_univ_add]⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) r
    · simpa using h i
    · simpa using k i
  have one : ∀ s ∈ sums S, traceNorm (S + T) - s ≤ traceNorm T := fun s hs =>
    le_of_sums hT fun t ht => by linarith [key s hs t ht]
  have two : traceNorm (S + T) - traceNorm T ≤ traceNorm S :=
    le_of_sums hS fun s hs => by linarith [one s hs]
  linarith

theorem neg {T : H →L[ℂ] H} (hT : TraceClass T) : traceNorm (-T) = traceNorm T := by
  simpa using smul hT (-1)

theorem sub_comm {S T : H →L[ℂ] H} (hS : TraceClass S) (hT : TraceClass T) :
    traceNorm (S - T) = traceNorm (T - S) := by
  rw [← neg (hT.sub hS), neg_sub]

theorem sub_triangle {R S T : H →L[ℂ] H} (hR : TraceClass R) (hS : TraceClass S)
    (hT : TraceClass T) : traceNorm (R - T) ≤ traceNorm (R - S) + traceNorm (S - T) := by
  simpa using add (hR.sub hS) (hS.sub hT)

lemma sum_hs {n : ℕ} (F : Fin n → H →L[ℂ] H) (h : ∀ r, IsHS (F r)) :
    IsHS (∑ r, F r) ∧ hsNorm (∑ r, F r) ≤ ∑ r, hsNorm (F r) := by
  induction n with
  | zero => simpa using ⟨isHS_zero, ((hsNorm_eq_zero isHS_zero).mpr rfl).le⟩
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have k := ih (fun r => F r.succ) fun r => h _
    have a := (h 0).add k.1
    exact ⟨a.1, a.2.trans (by linarith [k.2])⟩

/-- `‖T‖₂ ≤ ∑ ‖A_r B_r‖₂ ≤ ∑ ‖A_r‖ ‖B_r‖₂ ≤ ∑ ‖A_r‖₂ ‖B_r‖₂`. -/
theorem hs_le {T : H →L[ℂ] H} (hT : TraceClass T) : IsHS T ∧ hsNorm T ≤ traceNorm T := by
  have key : ∀ s ∈ sums T, IsHS T ∧ hsNorm T ≤ s := by
    rintro _ ⟨n, A, B, h, rfl, rfl⟩
    have k := sum_hs (fun r => A r * B r) fun r => ((h r).2.comp_left (A r)).1
    refine ⟨k.1, k.2.trans (Finset.sum_le_sum fun r _ => ?_)⟩
    exact ((h r).2.comp_left (A r)).2.trans
      (mul_le_mul_of_nonneg_right (opNorm_le (h r).1) (hsNorm_nonneg _))
  obtain ⟨s, hs⟩ := sums_nonempty hT
  exact ⟨(key s hs).1, le_of_sums hT fun s hs => (key s hs).2⟩

theorem op_le {T : H →L[ℂ] H} (hT : TraceClass T) : ‖T‖ ≤ traceNorm T :=
  (opNorm_le (hs_le hT).1).trans (hs_le hT).2

theorem eq_zero {T : H →L[ℂ] H} (hT : TraceClass T) : traceNorm T = 0 ↔ T = 0 :=
  ⟨fun h => norm_le_zero_iff.mp ((op_le hT).trans h.le), by rintro rfl; exact zero⟩

/-- The Cauchy–Schwarz inequality, first in `H` and then for sums. -/
theorem trace_product_le {A B : H →L[ℂ] H} (hA : IsHS A) (hB : IsHS B) :
    ‖trace (A * B)‖ ≤ hsNorm A * hsNorm B := by
  let e := std H
  have h := trace_hasSum e (.product hA hB)
  have a := hA.adjoint.hasSum e
  have b := hB.hasSum e
  have t (i) : ‖⟪e i, (A * B) (e i)⟫_ℂ‖ ≤ ‖A⋆ (e i)‖ * ‖B (e i)‖ := by
    have : ⟪e i, (A * B) (e i)⟫_ℂ = ⟪A⋆ (e i), B (e i)⟫_ℂ := by
      rw [ContinuousLinearMap.adjoint_inner_left]; rfl
    rw [this]
    exact norm_inner_le_norm _ _
  have cs := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    (f := fun i => ‖A⋆ (e i)‖) (g := fun i => ‖B (e i)‖) Real.HolderConjugate.two_two
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (by simpa using a.summable) (by simpa using b.summable)
  have cs' : ∑' i, ‖A⋆ (e i)‖ * ‖B (e i)‖ ≤ hsNorm A * hsNorm B := by
    refine cs.2.trans_eq ?_
    simp only [Real.rpow_two, a.tsum_eq, b.tsum_eq, hsNorm_adjoint, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (hsNorm_nonneg _)]
  rw [← h.2.tsum_eq]
  exact (norm_tsum_le_tsum_norm h.1).trans ((h.1.tsum_le_tsum t cs.1).trans cs')

theorem trace_le {T : H →L[ℂ] H} (hT : TraceClass T) : ‖trace T‖ ≤ traceNorm T := by
  refine le_of_sums hT ?_
  rintro _ ⟨n, A, B, h, rfl, rfl⟩
  rw [trace_sum _ fun r => .product (h r).1 (h r).2]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => trace_product_le (h r).1 (h r).2)

/-! ### Step 2 -/

omit [CompleteSpace H] in
lemma proj_mem (e : HilbertBasis ι ℂ H) (s : Finset ι) (x : H) : proj e s x ∈ basisSpan e s :=
  Submodule.starProjection_apply_mem _ x

omit [CompleteSpace H] in
open Classical in
lemma proj_basis (e : HilbertBasis ι ℂ H) (s : Finset ι) (i : ι) :
    proj e s (e i) = if i ∈ s then e i else 0 := by
  split_ifs with h
  · exact Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span ⟨i, h, rfl⟩)
  · refine (Submodule.starProjection_apply_eq_zero_iff _).mpr ?_
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      exact e.orthonormal.2 fun h' => h (h' ▸ hj)
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]

lemma proj_adjoint (e : HilbertBasis ι ℂ H) (s : Finset ι) : (proj e s)⋆ = proj e s :=
  isSelfAdjoint_starProjection _

omit [CompleteSpace H] in
lemma proj_norm (e : HilbertBasis ι ℂ H) (s : Finset ι) : ‖proj e s‖ ≤ 1 :=
  Submodule.starProjection_norm_le _

omit [CompleteSpace H] in
lemma finiteRank_proj_mul (e : HilbertBasis ι ℂ H) (s : Finset ι) (A : H →L[ℂ] H) :
    FiniteRank (proj e s * A) := .of_le (basisSpan e s) fun _ => proj_mem e s _

lemma hs_sub {S T : H →L[ℂ] H} (hS : IsHS S) (hT : IsHS T) : IsHS (S - T) := by
  simpa [sub_eq_add_neg] using (hS.add (hT.smul (-1)).1).1

/-- `BP - B` is `0` on `e i` for `i ∈ s` and `-B` on `e i` for the others, so
`‖BP - B‖₂² = ∑_{i ∉ s} ‖B e i‖² → 0`. -/
theorem right_tendsto (e : HilbertBasis ι ℂ H) {B : H →L[ℂ] H} (hB : IsHS B) :
    Tendsto (fun s : Finset ι => hsNorm (B * proj e s - B)) atTop (𝓝 0) := by
  have sq (s : Finset ι) : hsNorm (B * proj e s - B) ^ 2 =
      (∑' i : {i // i ∉ s}, ‖B (e i)‖ₑ ^ 2).toReal := by
    rw [hsNorm_sq e, sumSq]
    congr 1
    rw [show (∑' i : {i // i ∉ s}, ‖B (e i)‖ₑ ^ 2) = _ from
      tsum_subtype {i | i ∉ s} (fun i => ‖B (e i)‖ₑ ^ 2)]
    refine tsum_congr fun i => ?_
    by_cases hi : i ∈ s <;> simp [proj_basis, hi]
  have lim := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (ENNReal.tendsto_tsum_compl_atTop_zero ((isHS_iff e).mp hB))
  have lim2 : Tendsto (fun s : Finset ι => hsNorm (B * proj e s - B) ^ 2) atTop (𝓝 0) := by
    simp only [sq]; exact lim
  simpa [Real.sqrt_sq (hsNorm_nonneg _)] using lim2.sqrt

/-- `‖PA - A‖₂ = ‖A*P - A*‖₂ → 0`. -/
theorem left_tendsto (e : HilbertBasis ι ℂ H) {A : H →L[ℂ] H} (hA : IsHS A) :
    Tendsto (fun s : Finset ι => hsNorm (proj e s * A - A)) atTop (𝓝 0) := by
  refine (right_tendsto e hA.adjoint).congr fun s => ?_
  rw [← hsNorm_adjoint (proj e s * A - A), map_sub]
  congr 2
  change _ = (proj e s ∘L A)⋆
  rw [ContinuousLinearMap.adjoint_comp, proj_adjoint]
  rfl

/-- `PABP - AB = (PA - A)BP + A(BP - B)`. -/
theorem compress_product (e : HilbertBasis ι ℂ H) {A B : H →L[ℂ] H} (hA : IsHS A)
    (hB : IsHS B) :
    Tendsto (fun s : Finset ι => traceNorm (proj e s * (A * B) * proj e s - A * B))
      atTop (𝓝 0) := by
  have lim := ((left_tendsto e hA).mul_const (hsNorm B)).add
    ((right_tendsto e hB).const_mul (hsNorm A))
  rw [zero_mul, mul_zero, add_zero] at lim
  refine squeeze_zero (fun _ => nonneg _) (fun s => ?_) lim
  have hl := hs_sub (hA.comp_left (proj e s)).1 hA
  have hr := hB.comp_right (proj e s)
  have hd := hs_sub hr.1 hB
  have eq : proj e s * (A * B) * proj e s - A * B =
      (proj e s * A - A) * (B * proj e s) + A * (B * proj e s - B) := by noncomm_ring
  rw [eq]
  refine (add (.product hl hr.1) (.product hA hd)).trans (add_le_add ?_ (product hA hd))
  refine (product hl hr.1).trans (mul_le_mul_of_nonneg_left (hr.2.trans ?_) (hsNorm_nonneg _))
  exact mul_le_of_le_one_right (hsNorm_nonneg _) (proj_norm e s)

lemma sum_le {n : ℕ} (F : Fin n → H →L[ℂ] H) (h : ∀ r, TraceClass (F r)) :
    traceNorm (∑ r, F r) ≤ ∑ r, traceNorm (F r) := by
  induction n with
  | zero => simp [zero]
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    refine (add (h 0) ((Trace.space H).sum_mem fun r _ => h r.succ)).trans ?_
    linarith [ih (fun r => F r.succ) fun r => h _]

/-- A trace class operator is a finite sum of such products. -/
theorem compress (e : HilbertBasis ι ℂ H) {T : H →L[ℂ] H} (hT : TraceClass T) :
    Tendsto (fun s : Finset ι => traceNorm (proj e s * T * proj e s - T)) atTop (𝓝 0) := by
  obtain ⟨n, A, B, h, rfl⟩ := hT
  have lim := tendsto_finsetSum Finset.univ fun r _ => compress_product e (h r).1 (h r).2
  rw [Finset.sum_const_zero] at lim
  refine squeeze_zero (fun _ => nonneg _) (fun s => ?_) lim
  have eq : proj e s * (∑ r, A r * B r) * proj e s - ∑ r, A r * B r =
      ∑ r, (proj e s * (A r * B r) * proj e s - A r * B r) := by
    simp [Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
  rw [eq]
  have t (r) : TraceClass (A r * B r) := .product (h r).1 (h r).2
  exact sum_le _ fun r => (((t r).mul_left _).mul_right _).sub (t r)

/-- The first `n` vectors of a basis with the indices `0, 1, …`, finite or infinite in number. -/
def first {N : ℕ∞} (n : ℕ) : Finset {i : ℕ // (i : ℕ∞) < N} :=
  (Finset.range n).subtype _

lemma first_tendsto {N : ℕ∞} : Tendsto (first (N := N)) atTop atTop := by
  refine tendsto_atTop_finset_of_monotone (fun a b h i hi => ?_) fun i => ⟨i + 1, ?_⟩
  · simp only [first, Finset.mem_subtype, Finset.mem_range] at hi ⊢; omega
  · simp [first]

/-- ana.fredholm.trace-norm.proof, all parts. In (b) the basis `e` is `e 0, e 1, …` with
`N ≤ ∞` members, and `proj e (first n)` projects to the span of the first `n` of them. -/
theorem traceNorm_facts :
    ((∀ T ∈ Trace.space H, IsGLB (sums T) (traceNorm T) ∧ 0 ≤ traceNorm T ∧ (traceNorm T = 0 ↔ T = 0) ∧
        (∀ c : ℂ, traceNorm (c • T) = ‖c‖ * traceNorm T) ∧
        (∀ S ∈ Trace.space H, traceNorm (S + T) ≤ traceNorm S + traceNorm T) ∧
        ‖trace T‖ ≤ traceNorm T ∧ IsHS T ∧ ‖T‖ ≤ hsNorm T ∧ hsNorm T ≤ traceNorm T ∧
        (∀ C D : H →L[ℂ] H, C * T * D ∈ Trace.space H ∧
          traceNorm (C * T * D) ≤ ‖C‖ * traceNorm T * ‖D‖)) ∧
      (∀ A B : H →L[ℂ] H, IsHS A → IsHS B →
        A * B ∈ Trace.space H ∧ traceNorm (A * B) ≤ hsNorm A * hsNorm B)) ∧
    (∀ (N : ℕ∞) (e : HilbertBasis {i : ℕ // (i : ℕ∞) < N} ℂ H),
      (∀ A : H →L[ℂ] H, IsHS A →
        Tendsto (fun n => hsNorm (proj e (first n) * A - A)) atTop (𝓝 0)) ∧
      (∀ T ∈ Trace.space H,
        Tendsto (fun n => traceNorm (proj e (first n) * T * proj e (first n) - T))
          atTop (𝓝 0))) := by
  refine ⟨⟨fun T hT => ⟨isGLB_csInf (sums_nonempty hT) (bdd T), nonneg T, eq_zero hT, smul hT, fun S hS => add hS hT,
    trace_le hT, (hs_le hT).1, opNorm_le (hs_le hT).1, (hs_le hT).2,
    fun C D => ⟨(hT.mul_left C).mul_right D, sandwich hT C D⟩⟩,
    fun A B hA hB => ⟨.product hA hB, product hA hB⟩⟩,
    fun N e => ⟨fun A hA => (left_tendsto e hA).comp first_tendsto,
      fun T hT => (compress e hT).comp first_tendsto⟩⟩

end Arche.Lessons.FredholmDeterminant.TraceNorm
