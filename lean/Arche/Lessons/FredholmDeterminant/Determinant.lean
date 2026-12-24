import Arche.Lessons.FredholmDeterminant.TraceNorm
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Matrix.Spectrum

noncomputable section
open Filter Topology
open scoped InnerProductSpace Matrix ComplexOrder

namespace Arche.Lessons.FredholmDeterminant.Determinant
open FredholmOperators FredholmOperators.HilbertSchmidt FredholmOperators.Trace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*}

/-! ### Step 1 -/

/-- The map `W → W` given by `F` when `FH ⊆ W`. -/
def onSpace (F : H →L[ℂ] H) (W : Submodule ℂ H) (hW : ∀ x, F x ∈ W) : W →ₗ[ℂ] W :=
  F.toLinearMap.restrict fun x _ => hW x

/-- The matrix of `1 + f` for a basis of `W` completed to one of `V` is block triangular with an
identity block, if `f` maps `V` into `W`. -/
lemma det_larger {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (W : Submodule ℂ V) (f : V →ₗ[ℂ] V) (h : ∀ x, f x ∈ W) :
    LinearMap.det (LinearMap.id + f) =
      LinearMap.det (LinearMap.id + f.restrict fun x _ => h x : W →ₗ[ℂ] W) := by
  have he : W ≤ W.comap (LinearMap.id + f) := fun x hx => W.add_mem hx (h x)
  have q : W.mapQ W (LinearMap.id + f) he = LinearMap.id := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := W.mkQ_surjective y
    simp only [Submodule.mkQ_apply, Submodule.mapQ_apply, LinearMap.add_apply, LinearMap.id_apply]
    rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero W).mpr (h x), add_zero]
  rw [LinearMap.det_eq_det_mul_det W _ he, q, LinearMap.det_id, mul_one]
  rfl

omit [CompleteSpace H] in
lemma det_mono (F : H →L[ℂ] H) {W W' : Submodule ℂ H} [FiniteDimensional ℂ W']
    (le : W ≤ W') (hW : ∀ x, F x ∈ W) :
    LinearMap.det (LinearMap.id + onSpace F W' fun x => le (hW x)) =
      LinearMap.det (LinearMap.id + onSpace F W hW) := by
  rw [det_larger (W.submoduleOf W') _ fun x => hW x,
    ← LinearMap.det_conj _ (Submodule.submoduleOfEquivOfLe le)]
  congr 1

omit [CompleteSpace H] in
/-- Part (a): the determinant does not depend on `W`; compare both spaces with their sum. -/
theorem det_indep (F : H →L[ℂ] H) (W W' : Submodule ℂ H) [FiniteDimensional ℂ W]
    [FiniteDimensional ℂ W'] (hW : ∀ x, F x ∈ W) (hW' : ∀ x, F x ∈ W') :
    LinearMap.det (LinearMap.id + onSpace F W hW) =
      LinearMap.det (LinearMap.id + onSpace F W' hW') :=
  (det_mono F (le_sup_left : W ≤ W ⊔ W') hW).symm.trans
    (det_mono F (le_sup_right : W' ≤ W ⊔ W') hW')

omit [CompleteSpace H] in
theorem detFin_eq (F : H →L[ℂ] H) (W : Submodule ℂ H) [FiniteDimensional ℂ W]
    (hW : ∀ x, F x ∈ W) : detFin F = LinearMap.det (LinearMap.id + onSpace F W hW) := by
  have : FiniteDimensional ℂ F.range := FiniteRank.of_le W hW
  exact det_indep F F.range W (fun x => ⟨x, rfl⟩) hW

omit [CompleteSpace H] in
/-- The same determinant as that of the matrix in an orthonormal basis of `W`. -/
theorem detFin_matrix {n : Type*} [Fintype n] [DecidableEq n] (F : H →L[ℂ] H)
    (W : Submodule ℂ H) (b : OrthonormalBasis n ℂ W) (hW : ∀ x, F x ∈ W) :
    detFin F = (Matrix.of fun i j => (if i = j then 1 else 0) + ⟪(b i : H), F (b j)⟫_ℂ).det := by
  have : FiniteDimensional ℂ W := b.toBasis.finiteDimensional_of_finite
  rw [detFin_eq F W hW, ← LinearMap.det_toMatrix b.toBasis]
  congr 1
  ext i j
  rw [map_add, LinearMap.toMatrix_id, Matrix.add_apply, Matrix.one_apply, LinearMap.toMatrix_apply]
  simp [onSpace, OrthonormalBasis.repr_apply_apply]

/-! ### Step 2 -/

/-- The product of the eigenvalues of `C*C` is at most the power of their mean. -/
lemma det_sq_le {m : ℕ} (hm : 0 < m) (C : Matrix (Fin m) (Fin m) ℂ) :
    ‖C.det‖ ^ 2 ≤ ((∑ j, ∑ i, ‖C i j‖ ^ 2) / m) ^ m := by
  have hp := Matrix.posSemidef_conjTranspose_mul_self C
  have hh := hp.isHermitian
  let μ := hh.eigenvalues
  have pos (i) : 0 ≤ μ i := hp.eigenvalues_nonneg i
  have d : ‖C.det‖ ^ 2 = ∏ i, μ i := by
    have : _ = ((∏ i, (μ i : ℂ))) := hh.det_eq_prod_eigenvalues
    rw [Matrix.det_mul, Matrix.det_conjTranspose] at this
    have h2 : ((‖C.det‖ ^ 2 : ℝ) : ℂ) = ((∏ i, μ i : ℝ) : ℂ) := by
      push_cast
      rw [← this]
      exact (Complex.conj_mul' _).symm
    exact_mod_cast h2
  have t : ∑ j, ∑ i, ‖C i j‖ ^ 2 = ∑ i, μ i := by
    have := hh.trace_eq_sum_eigenvalues
    have h2 : ((∑ j, ∑ i, ‖C i j‖ ^ 2 : ℝ) : ℂ) = ((∑ i, μ i : ℝ) : ℂ) := by
      push_cast
      refine Eq.trans ?_ this
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
        (Complex.conj_mul' _).symm
    exact_mod_cast h2
  have amgm : (∏ i, μ i) ^ ((m : ℝ)⁻¹) ≤ (∑ i, μ i) / m := by
    have := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (m : ℝ)⁻¹) μ
      (fun _ _ => by positivity) (by simp [hm.ne']) fun i _ => pos i
    rwa [Real.finsetProd_rpow _ _ fun i _ => pos i, ← Finset.mul_sum, mul_comm,
      ← div_eq_mul_inv] at this
  have p0 : 0 ≤ ∏ i, μ i := Finset.prod_nonneg fun i _ => pos i
  rw [d, t]
  calc ∏ i, μ i = ((∏ i, μ i) ^ ((m : ℝ)⁻¹)) ^ m := (Real.rpow_inv_natCast_pow p0 hm.ne').symm
    _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg p0 _) amgm m

/-- `∑ ‖F wᵢ‖² ≤ ‖F‖₂²`, because the `wᵢ` belong to an orthonormal basis of `H`. -/
lemma sum_sq_le {F : H →L[ℂ] H} (hF : IsHS F) (W : Submodule ℂ H) [FiniteDimensional ℂ W] :
    ∑ i, ‖F (stdOrthonormalBasis ℂ W i)‖ ^ 2 ≤ hsNorm F ^ 2 := by
  obtain ⟨w, e, g, hg, hv, _⟩ := extend W
  have h := hF.hasSum e
  have k := h.summable.comp_injective hg
  calc _ = ∑' i, ‖F (e (g i))‖ ^ 2 := by simp [tsum_fintype, hv]
    _ ≤ ∑' j, ‖F (e j)‖ ^ 2 :=
      tsum_comp_le_tsum_of_inj h.summable (fun _ => sq_nonneg _) hg
    _ = _ := h.tsum_eq

/-- Step 2. `|det(1+F)| ≤ e^{(1+‖F‖₁)²/2}` for `F` of finite rank. -/
theorem bound {F : H →L[ℂ] H} (hF : FiniteRank F) :
    ‖detFin F‖ ≤ Real.exp ((1 + traceNorm F) ^ 2 / 2) := by
  have : FiniteDimensional ℂ F.range := hF
  let W := F.range
  have hW (x) : F x ∈ W := ⟨x, rfl⟩
  let b := stdOrthonormalBasis ℂ W
  let f := traceNorm F
  have f0 : 0 ≤ f := TraceNorm.nonneg F
  have tc := TraceClass.of_finiteRank hF
  let C := Matrix.of fun i j => (if i = j then (1 : ℂ) else 0) + ⟪(b i : H), F (b j)⟫_ℂ
  have det : detFin F = C.det := detFin_matrix F W b hW
  rcases Nat.eq_zero_or_pos (Module.finrank ℂ W) with h0 | hm
  · have : IsEmpty (Fin (Module.finrank ℂ W)) := by rw [h0]; infer_instance
    rw [det, Matrix.det_isEmpty, norm_one]
    exact Real.one_le_exp (by positivity)
  let m := Module.finrank ℂ W
  have col (j) : ∑ i, ‖C i j‖ ^ 2 =
      1 + 2 * (⟪(b j : H), F (b j)⟫_ℂ).re + ‖F (b j)‖ ^ 2 := by
    let y : W := b j + ⟨F (b j), hW _⟩
    have e (i) : C i j = ⟪b i, y⟫_ℂ := by
      simp only [C, y, inner_add_right, Matrix.of_apply, orthonormal_iff_ite.mp b.orthonormal]
      rfl
    simp only [e]
    rw [b.sum_sq_norm_inner_right, @norm_add_sq ℂ, b.orthonormal.1 j]
    simp [Submodule.coe_inner]
  have tr : ∑ j, ⟪(b j : H), F (b j)⟫_ℂ = trace F := by
    rw [trace_eq F W hW, LinearMap.trace_eq_sum_inner _ b]
    rfl
  have sum : ∑ j, ∑ i, ‖C i j‖ ^ 2 ≤ m + 2 * f + f ^ 2 := by
    simp only [col, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← Complex.re_sum, tr]
    have h1 := (Complex.re_le_norm (trace F)).trans (TraceNorm.trace_le tc)
    have hs := TraceNorm.hs_le tc
    have h2 := (sum_sq_le hs.1 W).trans (pow_le_pow_left₀ (hsNorm_nonneg F) hs.2 2)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    linarith
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have sq : ‖detFin F‖ ^ 2 ≤ Real.exp ((1 + f) ^ 2) := by
    rw [det]
    refine (det_sq_le hm C).trans ?_
    calc ((∑ j, ∑ i, ‖C i j‖ ^ 2) / m) ^ m ≤ (1 + (2 * f + f ^ 2) / m) ^ m := by
          refine pow_le_pow_left₀ (by positivity) ?_ m
          rw [div_le_iff₀ m0]
          field_simp
          linarith
      _ ≤ (Real.exp ((2 * f + f ^ 2) / m)) ^ m := by
          refine pow_le_pow_left₀ (by positivity) ?_ m
          linarith [Real.add_one_le_exp ((2 * f + f ^ 2) / m)]
      _ = Real.exp (2 * f + f ^ 2) := by
          rw [← Real.exp_natCast_mul]; congr 1; field_simp
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
  refine (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp (sq.trans_eq ?_)
  rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring

/-! ### Step 3 -/

omit [CompleteSpace H] in
/-- On `W = FH + GH` the entries of the matrix are polynomials in `z`. -/
lemma line_differentiable {A B : H →L[ℂ] H} (hA : FiniteRank A) (hB : FiniteRank B) :
    Differentiable ℂ fun z : ℂ => detFin (A + z • B) := by
  have : FiniteDimensional ℂ A.range := hA
  have : FiniteDimensional ℂ B.range := hB
  let W := A.range ⊔ B.range
  have hW (z : ℂ) (x) : (A + z • B) x ∈ W :=
    Submodule.add_mem_sup ⟨x, rfl⟩ (B.range.smul_mem z ⟨x, rfl⟩)
  simp only [fun z => detFin_matrix (A + z • B) W (stdOrthonormalBasis ℂ W) (hW z),
    Matrix.det_apply, Matrix.of_apply, add_apply, smul_apply, inner_add_right,
    inner_smul_right]
  fun_prop

/-- Step 3. The estimate for finite rank, by Cauchy's estimate for the derivative of
`h(z) = det(1 + (F+G)/2 + z(F-G))` on circles of radius `1/‖F-G‖₁`. -/
theorem difference {F G : H →L[ℂ] H} (hF : FiniteRank F) (hG : FiniteRank G) :
    ‖detFin F - detFin G‖ ≤
      traceNorm (F - G) * Real.exp ((2 + traceNorm F + traceNorm G) ^ 2 / 2) := by
  have tF := TraceClass.of_finiteRank hF
  have tG := TraceClass.of_finiteRank hG
  rcases eq_or_ne F G with rfl | ne
  · simp [TraceNorm.zero]
  let d := traceNorm (F - G)
  let N := traceNorm F + traceNorm G
  have d0 : 0 < d := lt_of_le_of_ne (TraceNorm.nonneg _) fun h =>
    ne (sub_eq_zero.mp ((TraceNorm.eq_zero (tF.sub tG)).mp h.symm))
  have dN : d ≤ N := by
    have := TraceNorm.add tF (tG.smul (-1))
    simpa [d, N, ← sub_eq_add_neg, TraceNorm.neg tG] using this
  let A : H →L[ℂ] H := (1 / 2 : ℂ) • (F + G)
  have rA : FiniteRank A := by
    simpa [A] using (hF.add hG).mul_left ((1 / 2 : ℂ) • 1)
  have rB : FiniteRank (F - G) := by simpa [sub_eq_add_neg] using hF.add hG.neg
  have rZ (z : ℂ) : FiniteRank (A + z • (F - G)) :=
    rA.add (by simpa using rB.mul_left (z • 1))
  let h := fun z : ℂ => detFin (A + z • (F - G))
  have dh : Differentiable ℂ h := line_differentiable rA rB
  have h1 : h (1 / 2) = detFin F := by
    simp only [h, A]; congr 1; module
  have h2 : h (-(1 / 2)) = detFin G := by
    simp only [h, A]; congr 1; module
  let K := Real.exp ((2 + traceNorm F + traceNorm G) ^ 2 / 2)
  have hb (z : ℂ) (hz : ‖z‖ ≤ 1 / 2 + 1 / d) : ‖h z‖ ≤ K := by
    refine (bound (rZ z)).trans (Real.exp_le_exp.mpr ?_)
    have n1 : traceNorm A ≤ N / 2 := by
      rw [TraceNorm.smul (tF.add tG)]
      have := TraceNorm.add tF tG
      norm_num
      linarith
    have n2 : traceNorm (z • (F - G)) ≤ d / 2 + 1 := by
      rw [TraceNorm.smul (tF.sub tG)]
      calc ‖z‖ * d ≤ (1 / 2 + 1 / d) * d := mul_le_mul_of_nonneg_right hz d0.le
        _ = _ := by field_simp
    have n3 := TraceNorm.add (.of_finiteRank rA) ((tF.sub tG).smul z)
    have n4 : 1 + traceNorm (A + z • (F - G)) ≤ 2 + traceNorm F + traceNorm G := by
      simp only [N] at n1 dN
      linarith
    have n5 := TraceNorm.nonneg (A + z • (F - G))
    have := pow_le_pow_left₀ (by linarith) n4 2
    linarith
  have hd (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) (1 / 2)) : ‖deriv h z‖ ≤ d * K := by
    have r : 0 < 1 / d := by positivity
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := z) (C := K) r
      dh.diffContOnCl fun w hw => hb w ?_
    · refine this.trans_eq ?_
      field_simp
    · have e : w = z + (w - z) := by ring
      rw [mem_sphere_iff_norm] at hw
      rw [mem_closedBall_zero_iff] at hz
      rw [e]
      exact (norm_add_le _ _).trans (by linarith)
  have mv := (convex_closedBall (0 : ℂ) (1 / 2)).norm_image_sub_le_of_norm_deriv_le
    (𝕜 := ℂ) (f := h) (x := -(1 / 2)) (y := 1 / 2) (fun z _ => dh z) hd (by simp) (by simp)
  rw [h1, h2] at mv
  refine mv.trans_eq ?_
  norm_num [d, K]

/-! ### Step 4 -/

/-- Operators of finite rank that converge to `T` exist: `P T P` for the projections `P`. -/
theorem exists_seq {T : H →L[ℂ] H} (hT : TraceClass T) :
    ∃ F : ℕ → H →L[ℂ] H, (∀ n, FiniteRank (F n)) ∧
      Tendsto (fun n => traceNorm (F n - T)) atTop (𝓝 0) := by
  have h := TraceNorm.compress (std H) hT
  choose s hs using fun n : ℕ =>
    ((h.eventually_lt_const (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity))).exists
  refine ⟨fun n => proj (std H) (s n) * T * proj (std H) (s n), fun n => ?_, ?_⟩
  · beta_reduce; rw [mul_assoc]; exact TraceNorm.finiteRank_proj_mul _ _ _
  · exact squeeze_zero (fun _ => TraceNorm.nonneg _) (fun n => (hs n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat

lemma to_approx {α : Type*} {l : Filter α} {F : α → H →L[ℂ] H} {T : H →L[ℂ] H}
    (hF : ∀ a, FiniteRank (F a)) (h : Tendsto (fun a => traceNorm (F a - T)) l (𝓝 0)) :
    Tendsto F l (approx T) :=
  tendsto_inf.mpr ⟨tendsto_comap_iff.mpr h, tendsto_principal.mpr (.of_forall hF)⟩

/-- By the third step the numbers `det(1+F)` satisfy Cauchy's condition as `‖F-T‖₁ → 0`. -/
lemma cauchy {T : H →L[ℂ] H} (hT : TraceClass T) : Cauchy (map detFin (approx T)) := by
  obtain ⟨F, hF, lim⟩ := exists_seq hT
  have ne : (approx T).NeBot := (to_approx hF lim).neBot
  refine Metric.cauchy_iff.mpr ⟨ne.map _, fun ε hε => ?_⟩
  let c := traceNorm T
  let K := Real.exp ((2 + (c + 1) + (c + 1)) ^ 2 / 2)
  have K0 : 0 < K := Real.exp_pos _
  let δ := min 1 (ε / (4 * K))
  have δ0 : 0 < δ := by positivity
  let U := {F : H →L[ℂ] H | traceNorm (F - T) < δ ∧ FiniteRank F}
  have hU : U ∈ approx T :=
    inter_mem_inf (preimage_mem_comap (Iio_mem_nhds δ0)) (mem_principal_self _)
  have nb (A) (hA : A ∈ U) : traceNorm A ≤ c + 1 := by
    have := TraceNorm.add ((TraceClass.of_finiteRank hA.2).sub hT) hT
    rw [sub_add_cancel] at this
    linarith [hA.1, min_le_left 1 (ε / (4 * K))]
  refine ⟨detFin '' U, image_mem_map hU, ?_⟩
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
  have tA := TraceClass.of_finiteRank hA.2
  have tB := TraceClass.of_finiteRank hB.2
  have dist : traceNorm (A - B) ≤ 2 * δ := by
    have := TraceNorm.sub_triangle tA hT tB
    rw [TraceNorm.sub_comm hT tB] at this
    linarith [hA.1, hB.1]
  rw [dist_eq_norm]
  calc _ ≤ _ := difference hA.2 hB.2
    _ ≤ 2 * δ * K := by
      refine mul_le_mul dist (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
      have a0 := TraceNorm.nonneg A
      have b0 := TraceNorm.nonneg B
      have := pow_le_pow_left₀ (show 0 ≤ 2 + traceNorm A + traceNorm B by linarith)
        (show _ ≤ 2 + (c + 1) + (c + 1) by linarith [nb A hA, nb B hB]) 2
      linarith
    _ ≤ 2 * (ε / (4 * K)) * K := by gcongr; exact min_le_right _ _
    _ < ε := by field_simp; linarith

/-- Part (b): the limit exists for all operators of finite rank that converge to `T`. -/
theorem det_tendsto {α : Type*} {l : Filter α} {F : α → H →L[ℂ] H} {T : H →L[ℂ] H}
    (hT : TraceClass T) (hF : ∀ a, FiniteRank (F a))
    (h : Tendsto (fun a => traceNorm (F a - T)) l (𝓝 0)) :
    Tendsto (fun a => detFin (F a)) l (𝓝 (det T)) :=
  Tendsto.comp (cauchy hT).le_nhds_lim (to_approx hF h)

/-- If `T` has finite rank, take `Fₙ = T` for all `n`. -/
theorem det_finite {F : H →L[ℂ] H} (hF : FiniteRank F) : det F = detFin F :=
  tendsto_nhds_unique (tendsto_const_nhds (x := detFin F) (f := (atTop : Filter ℕ)))
    (det_tendsto (.of_finiteRank hF) (fun _ => hF) (by simp [TraceNorm.zero])) |>.symm

/-- Part (c): the determinants of the finite sections, for `n` vectors `v` of the basis. -/
theorem section_det (e : HilbertBasis ι ℂ H) (T : H →L[ℂ] H) {n : Type*} [Fintype n]
    [DecidableEq n] (g : n → ι) (hg : Function.Injective g) (s : Finset ι)
    (hs : ∀ i, i ∈ s ↔ i ∈ Set.range g) :
    detFin (proj e s * T * proj e s) =
      (Matrix.of fun i j => (if i = j then 1 else 0) + ⟪e (g i), T (e (g j))⟫_ℂ).det := by
  have mem (i) : e (g i) ∈ basisSpan e s :=
    Submodule.subset_span ⟨g i, (hs _).mpr ⟨i, rfl⟩, rfl⟩
  let v : n → basisSpan e s := fun i => ⟨e (g i), mem i⟩
  have ov : Orthonormal ℂ v := by
    refine ⟨fun i => e.orthonormal.1 (g i), fun i j hij => ?_⟩
    exact e.orthonormal.2 (hg.ne hij)
  have sp : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    rintro ⟨x, hx⟩ _
    refine (Submodule.apply_mem_span_image_iff_mem_span (f := (basisSpan e s).subtype)
      Subtype.val_injective).mp ?_
    rw [← Set.range_comp]
    refine Submodule.span_mono ?_ hx
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨j, rfl⟩ := (hs i).mp hi
    exact ⟨j, rfl⟩
  let b := OrthonormalBasis.mk ov sp
  have hb (i) : (b i : H) = e (g i) := by simp [b, v]
  rw [detFin_matrix (proj e s * T * proj e s) (basisSpan e s) b
    fun x => TraceNorm.proj_mem e s _]
  congr 1
  ext i j
  have p (i) : proj e s (e (g i)) = e (g i) := by
    classical
    rw [TraceNorm.proj_basis, ite_eq_left ((hs _).mpr ⟨i, rfl⟩)]
  simp only [Matrix.of_apply, hb]
  congr 1
  change ⟪e (g i), proj e s (T (proj e s (e (g j))))⟫_ℂ = _
  rw [← ContinuousLinearMap.adjoint_inner_left, TraceNorm.proj_adjoint, p, p]

theorem sections (e : HilbertBasis ℕ ℂ H) {T : H →L[ℂ] H} (hT : TraceClass T) :
    Tendsto (fun n : ℕ => (Matrix.of fun i j : Fin n =>
      (if i = j then 1 else 0) + ⟪e i, T (e j)⟫_ℂ).det) atTop (𝓝 (det T)) := by
  have h := det_tendsto hT (fun n : ℕ => by
    rw [mul_assoc]; exact TraceNorm.finiteRank_proj_mul e (Finset.range n) _)
    ((TraceNorm.compress e hT).comp tendsto_finset_range)
  refine h.congr fun n => ?_
  exact section_det e T (fun i : Fin n => (i : ℕ)) Fin.val_injective _ fun i => by
    simp

lemma norm_tendsto {A : ℕ → H →L[ℂ] H} {T : H →L[ℂ] H} (hA : ∀ n, TraceClass (A n))
    (hT : TraceClass T) (h : Tendsto (fun n => traceNorm (A n - T)) atTop (𝓝 0)) :
    Tendsto (fun n => traceNorm (A n)) atTop (𝓝 (traceNorm T)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h
  have a := TraceNorm.add ((hA n).sub hT) hT
  have b := TraceNorm.add (hT.sub (hA n)) (hA n)
  rw [TraceNorm.sub_comm hT (hA n)] at b
  rw [sub_add_cancel] at a b
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Part (e): the third step passes to the limit. -/
theorem estimate {S T : H →L[ℂ] H} (hS : TraceClass S) (hT : TraceClass T) :
    ‖det S - det T‖ ≤
      traceNorm (S - T) * Real.exp ((2 + traceNorm S + traceNorm T) ^ 2 / 2) := by
  obtain ⟨F, hF, f⟩ := exists_seq hS
  obtain ⟨G, hG, g⟩ := exists_seq hT
  have tF (n) := TraceClass.of_finiteRank (hF n)
  have tG (n) := TraceClass.of_finiteRank (hG n)
  have fg : Tendsto (fun n => traceNorm (F n - G n - (S - T))) atTop (𝓝 0) := by
    have := f.add g
    rw [add_zero] at this
    refine squeeze_zero (fun _ => TraceNorm.nonneg _) (fun n => ?_) this
    have t := TraceNorm.add ((tF n).sub hS) (hT.sub (tG n))
    rw [TraceNorm.sub_comm hT (tG n)] at t
    convert t using 2
    abel
  have l1 := norm_tendsto tF hS f
  have l2 := norm_tendsto tG hT g
  have l3 := norm_tendsto (fun n => (tF n).sub (tG n)) (hS.sub hT) fg
  refine le_of_tendsto_of_tendsto ((det_tendsto hS hF f).sub (det_tendsto hT hG g)).norm
    (l3.mul ((Real.continuous_exp.tendsto _).comp
      ((((l1.const_add 2).add l2).pow 2).div_const 2))) (.of_forall fun n => ?_)
  exact difference (hF n) (hG n)

/-! ### Step 5 -/

omit [CompleteSpace H] in
/-- On `W = SH + TH` the determinant of the composed map is the product. -/
lemma mul_finite {F G : H →L[ℂ] H} (hF : FiniteRank F) (hG : FiniteRank G) :
    detFin (F + G + F * G) = detFin F * detFin G := by
  have : FiniteDimensional ℂ F.range := hF
  have : FiniteDimensional ℂ G.range := hG
  let W := F.range ⊔ G.range
  have f (x) : F x ∈ W := (le_sup_left : F.range ≤ W) ⟨x, rfl⟩
  have g (x) : G x ∈ W := (le_sup_right : G.range ≤ W) ⟨x, rfl⟩
  rw [detFin_eq _ W fun x => W.add_mem (W.add_mem (f x) (g x)) (f _), detFin_eq F W f,
    detFin_eq G W g, ← LinearMap.det_comp]
  congr 1
  refine LinearMap.ext fun x => Subtype.ext ?_
  change (x : H) + (F x + G x + F (G x)) = (x + G x) + F (x + G x)
  rw [map_add]; abel

omit [CompleteSpace H] in
lemma product_eq (S T : H →L[ℂ] H) : (1 + S) * (1 + T) - 1 = S + T + S * T := by noncomm_ring

/-- Part (d). -/
theorem multiplicative {S T : H →L[ℂ] H} (hS : TraceClass S) (hT : TraceClass T) :
    TraceClass ((1 + S) * (1 + T) - 1) ∧ det ((1 + S) * (1 + T) - 1) = det S * det T := by
  rw [product_eq]
  have tc := (hS.add hT).add (hS.mul_right T)
  refine ⟨tc, ?_⟩
  obtain ⟨F, hF, f⟩ := exists_seq hS
  obtain ⟨G, hG, g⟩ := exists_seq hT
  have tF (n) := TraceClass.of_finiteRank (hF n)
  have tG (n) := TraceClass.of_finiteRank (hG n)
  have gb := norm_tendsto tG hT g
  -- `‖F_n G_n - ST‖₁ ≤ ‖F_n - S‖₁ ‖G_n‖ + ‖S‖ ‖G_n - T‖₁`
  have fg : Tendsto (fun n => traceNorm (F n * G n - S * T)) atTop (𝓝 0) := by
    have lim := (f.mul gb).add (g.const_mul ‖S‖)
    rw [zero_mul, mul_zero, add_zero] at lim
    refine squeeze_zero (fun _ => TraceNorm.nonneg _) (fun n => ?_) lim
    have eq : F n * G n - S * T = (F n - S) * G n + S * (G n - T) := by noncomm_ring
    have d := (tF n).sub hS
    have d' := (tG n).sub hT
    rw [eq]
    refine (TraceNorm.add (d.mul_right _) (d'.mul_left _)).trans
      (add_le_add ((TraceNorm.mul_right d _).trans ?_) (TraceNorm.mul_left d' S))
    exact mul_le_mul_of_nonneg_left (TraceNorm.op_le (tG n)) (TraceNorm.nonneg _)
  have all : Tendsto (fun n => traceNorm (F n + G n + F n * G n - (S + T + S * T)))
      atTop (𝓝 0) := by
    have lim := (f.add g).add fg
    rw [add_zero, add_zero] at lim
    refine squeeze_zero (fun _ => TraceNorm.nonneg _) (fun n => ?_) lim
    have d := (tF n).sub hS
    have d' := (tG n).sub hT
    have d'' := ((tF n).mul_right (G n)).sub (hS.mul_right T)
    have eq : F n + G n + F n * G n - (S + T + S * T) =
        (F n - S) + (G n - T) + (F n * G n - S * T) := by abel
    rw [eq]
    exact (TraceNorm.add (d.add d') d'').trans (by linarith [TraceNorm.add d d'])
  refine tendsto_nhds_unique (det_tendsto tc
    (fun n => ((hF n).add (hG n)).add ((hF n).mul_right (G n))) all) ?_
  simp only [mul_finite (hF _) (hG _)]
  exact (det_tendsto hS hF f).mul (det_tendsto hT hG g)

/-- ana.fredholm.determinant.proof, all parts. `det T` stands for the `det(1+T)` of the text, and
`detFin F` for the determinant of `1+F` on `FH`. -/
theorem determinant :
    (∀ F : H →L[ℂ] H, FiniteRank F → ∀ (W : Submodule ℂ H) [FiniteDimensional ℂ W]
      (_ : ∀ x, F x ∈ W), (∀ w ∈ W, (1 + F) w ∈ W) ∧
        ∀ h : ∀ w ∈ W, (1 + F) w ∈ W,
          LinearMap.det ((1 + F).toLinearMap.restrict h) = detFin F) ∧
    (∀ T ∈ Trace.space H,
      (∃ F : ℕ → H →L[ℂ] H, (∀ n, FiniteRank (F n)) ∧
        Tendsto (fun n => traceNorm (F n - T)) atTop (𝓝 0)) ∧
      (∀ a : ℂ, (∀ F : ℕ → H →L[ℂ] H, (∀ n, FiniteRank (F n)) →
        Tendsto (fun n => traceNorm (F n - T)) atTop (𝓝 0) →
        Tendsto (fun n => detFin (F n)) atTop (𝓝 a)) ↔ a = det T)) ∧
    (∀ F : H →L[ℂ] H, FiniteRank F → det F = detFin F) ∧
    (∀ (e : HilbertBasis ℕ ℂ H), ∀ T ∈ Trace.space H,
      Tendsto (fun n : ℕ => (Matrix.of fun i j : Fin n =>
        (if i = j then 1 else 0) + ⟪e i, T (e j)⟫_ℂ).det) atTop (𝓝 (det T))) ∧
    (∀ S ∈ Trace.space H, ∀ T ∈ Trace.space H,
      (1 + S) * (1 + T) - 1 ∈ Trace.space H ∧
        det ((1 + S) * (1 + T) - 1) = det S * det T) ∧
    (∀ S ∈ Trace.space H, ∀ T ∈ Trace.space H, ‖det S - det T‖ ≤
      traceNorm (S - T) * Real.exp ((2 + traceNorm S + traceNorm T) ^ 2 / 2)) := by
  refine ⟨fun F _ W _ hW => ⟨fun w hw => W.add_mem hw (hW w), fun h => ?_⟩, fun T hT => ?_,
    fun F hF => det_finite hF, fun e T hT => sections e hT,
    fun S hS T hT => multiplicative hS hT, fun S hS T hT => estimate hS hT⟩
  · rw [detFin_eq F W hW]; rfl
  · obtain ⟨F, hF, f⟩ := exists_seq hT
    refine ⟨⟨F, hF, f⟩, fun a => ⟨fun h => tendsto_nhds_unique (h F hF f) (det_tendsto hT hF f),
      ?_⟩⟩
    rintro rfl G hG g
    exact det_tendsto hT hG g

end Arche.Lessons.FredholmDeterminant.Determinant
