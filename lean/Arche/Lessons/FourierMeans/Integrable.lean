import Arche.Lessons.FourierMeans.Shared
import Arche.Lessons.FourierSeries.Divergence

/-!
# Partial sums of an integrable function need not converge in the mean

The bound `∫ |D_N| ≥ 4/π² (1 + 1/2 + ⋯ + 1/N)` is `Divergence.lower`, the second step of
`ana.fourier.divergence.proof`, which the witness cites.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal Real

namespace Arche.Lessons.FourierMeans.Integrable
noncomputable section

/-- The Dirichlet kernel with real values, as in the certificate that is cited. -/
abbrev Dr (N : ℕ) : T → ℝ := FourierSeries.Divergence.D N

/-- The Dirichlet kernel `D_N`. -/
def D (N : ℕ) : C(T, ℂ) := ∑ n ∈ Finset.Icc (-N : ℤ) N, AddCircle.fourier n

/-- The mean `F_M = (D_0 + ⋯ + D_{M-1}) / M`. -/
def F (M : ℕ) : C(T, ℂ) := (M : ℂ)⁻¹ • ∑ N ∈ Finset.range M, D N

lemma D_succ (N : ℕ) : D (N + 1) = D N + (AddCircle.fourier (N + 1 : ℤ) + AddCircle.fourier (-(N + 1 : ℤ))) := by
  have : Finset.Icc (-(N + 1 : ℕ) : ℤ) (N + 1 : ℕ) =
      insert (N + 1 : ℤ) (insert (-(N + 1 : ℤ)) (Finset.Icc (-N : ℤ) N)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [D, this, Finset.sum_insert, Finset.sum_insert, D]
  · abel
  · simp
  · simp only [Finset.mem_insert, Finset.mem_Icc]; omega

lemma D_real (N : ℕ) (x : T) : D N x = (Dr N x : ℂ) := by
  induction N with
  | zero => simp [D, Dr, FourierSeries.Divergence.D]
  | succ N ih =>
    have : Dr (N + 1) x = Dr N x + 2 * (AddCircle.fourier ((N : ℤ) + 1) x).re := by
      simp only [Dr, FourierSeries.Divergence.D, Finset.sum_range_succ]; ring
    rw [D_succ, this]
    simp only [add_apply, ih, AddCircle.fourier_neg, Complex.add_conj]
    push_cast; ring

/-! ### The means of the partial sums are not bounded together -/

/-- `D_N(x) sin² πx = ½ (cos 2Nπx - cos 2(N+1)πx)`. -/
lemma kernel_diff (N : ℕ) (t : ℝ) : Dr N (t : T) * Real.sin (π * t) ^ 2 =
    (Real.cos (2 * N * (π * t)) - Real.cos (2 * (N + 1 : ℕ) * (π * t))) / 2 := by
  have h := FourierSeries.Divergence.sine N t
  have c := Real.cos_sub_cos (2 * N * (π * t)) (2 * (N + 1 : ℕ) * (π * t))
  rw [pow_two, ← mul_assoc, h, c]
  push_cast
  rw [show (2 * N * (π * t) + 2 * (N + 1) * (π * t)) / 2 = (2 * N + 1) * (π * t) by ring,
    show (2 * N * (π * t) - 2 * (N + 1) * (π * t)) / 2 = -(π * t) by ring, Real.sin_neg]
  ring

/-- The sum telescopes, and so it is not negative. -/
lemma sum_nonneg (M : ℕ) (x : T) : 0 ≤ ∑ N ∈ Finset.range M, Dr N x := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  have tele : (∑ N ∈ Finset.range M, Dr N (t : T)) * Real.sin (π * t) ^ 2 =
      (1 - Real.cos (2 * M * (π * t))) / 2 := by
    rw [Finset.sum_mul]
    simp_rw [kernel_diff, ← Finset.sum_div]
    rw [Finset.sum_range_sub' (fun N : ℕ => Real.cos (2 * N * (π * t)))]
    simp
  by_cases hs : Real.sin (π * t) = 0
  · -- `x` is an integer, and `D_N(x) = 2N + 1`
    refine Finset.sum_nonneg fun N _ => ?_
    have c (k : ℕ) : Real.cos (2 * (k + 1 : ℝ) * (π * t)) = 1 := by
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hs
      rw [← hn, show 2 * (k + 1 : ℝ) * (n * π) = ((k + 1) * n : ℤ) * (2 * π) by push_cast; ring]
      exact Real.cos_int_mul_two_pi _
    rw [Dr, FourierSeries.Divergence.coeD]
    simp_rw [c]
    positivity
  · have : 0 < Real.sin (π * t) ^ 2 := by positivity
    refine nonneg_of_mul_nonneg_left ?_ this
    rw [tele]
    linarith [Real.cos_le_one (2 * M * (π * t))]

/-- `F_M` has the coefficients `1 - |n| / M` for `|n| < M`, and `0` for the other `n`. -/
lemma coeff_F (M : ℕ) (n : ℤ) :
    AddCircle.fourierCoeff (F M) n = (M : ℂ)⁻¹ * ((M - n.natAbs : ℕ) : ℂ) := by
  have one (N : ℕ) : AddCircle.fourierCoeff (D N) n = if n.natAbs ≤ N then 1 else 0 := by
    rw [D, FunLike.coe_sum, AddCircle.fourierCoeff_sum _ _ fun i _ => cont_int _, Finset.sum_apply]
    simp_rw [AddCircle.fourierCoeff_fourier, Pi.single_apply]
    rw [Finset.sum_ite_eq]
    congr 1
    rw [Finset.mem_Icc, eq_iff_iff]
    omega
  rw [F, FunLike.coe_smul, AddCircle.fourierCoeff_const_smul, FunLike.coe_sum,
    AddCircle.fourierCoeff_sum _ _ fun i _ => cont_int _, Finset.sum_apply]
  simp_rw [one]
  rw [Finset.sum_boole, smul_eq_mul]
  congr 2
  rw [show (Finset.range M).filter (fun N => n.natAbs ≤ N) = Finset.Ico n.natAbs M by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; tauto, Nat.card_Ico]

/-- `∫ |F_M| = ∫ F_M = 1`. -/
lemma mean_F {M : ℕ} (hM : 0 < M) : ∫ x, ‖F M x‖ ∂μ₁ = 1 := by
  have real (x : T) : F M x = (‖F M x‖ : ℂ) := by
    have e : F M x = ((M : ℝ)⁻¹ * ∑ N ∈ Finset.range M, Dr N x : ℝ) := by
      simp only [F, smul_apply, sum_apply, D_real, smul_eq_mul]
      push_cast; rfl
    rw [e, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by positivity) (sum_nonneg M x))]
  have c0 := coeff_F M 0
  have : AddCircle.fourierCoeff (F M) 0 = ((∫ x, ‖F M x‖ ∂μ₁ : ℝ) : ℂ) := by
    rw [AddCircle.fourierCoeff, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [neg_zero, AddCircle.fourier_zero, one_smul]
    exact real x
  rw [this] at c0
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have c1 : ((∫ x, ‖F M x‖ ∂μ₁ : ℝ) : ℂ) = 1 := c0.trans (by simp [hM'])
  exact_mod_cast c1

/-- For fixed `N` we have `S_N F_M → D_N` uniformly for `M → ∞`, so that the means converge. -/
lemma mean_tendsto (N : ℕ) :
    Tendsto (fun M => ∫ x, ‖S N (F M) x‖ ∂μ₁) atTop (𝓝 (∫ x, ‖D N x‖ ∂μ₁)) := by
  have coeff (n : ℤ) : Tendsto (fun M => AddCircle.fourierCoeff (F M) n) atTop (𝓝 1) := by
    have h : Tendsto (fun M : ℕ => 1 - (n.natAbs : ℂ) * (M : ℂ)⁻¹) atTop (𝓝 (1 - n.natAbs * 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ) |>.const_mul _)
    rw [mul_zero, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop n.natAbs] with M hM
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    rw [coeff_F, Nat.cast_sub hM.le]
    field_simp
  -- a bound for the difference that does not depend on the point
  let b (M : ℕ) : ℝ := ∑ n ∈ Finset.Icc (-N : ℤ) N, ‖AddCircle.fourierCoeff (F M) n - 1‖
  have hb : Tendsto b atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.Icc (-N : ℤ) N) fun n _ => ((coeff n).sub_const 1).norm
    simpa using this
  have unif (M : ℕ) (x : T) : ‖S N (F M) x - D N x‖ ≤ b M := by
    rw [S, D, sum_apply, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [← sub_one_mul, norm_mul, AddCircle.fourier_apply, Circle.norm_coe, mul_one]
  have i1 (M : ℕ) : Integrable (fun x => ‖S N (F M) x‖) μ₁ := (cont_int ⟨_, S_cont N _⟩).norm
  have i2 : Integrable (fun x => ‖D N x‖) μ₁ := (cont_int _).norm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun M => ?_) hb
  rw [← integral_sub (i1 M) i2]
  refine (norm_integral_le_of_norm_le_const (C := b M) (ae_of_all _ fun x => ?_)).trans (by simp)
  exact (abs_norm_sub_norm_le _ _).trans (unif M x)

/-- `∫ |D_N| ≥ 4/π² (1 + ⋯ + 1/N)`. -/
lemma mean_D (N : ℕ) :
    4 / π ^ 2 * (∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1)) ≤ ∫ x, ‖D N x‖ ∂μ₁ := by
  refine (FourierSeries.Divergence.lower N).trans_eq ?_
  have h := AddCircle.intervalIntegral_preimage (1 : ℝ) (-1 / 2) (fun x : T => |Dr N x|)
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul]
  simp_rw [D_real, Complex.norm_real, Real.norm_eq_abs]
  rw [← h, FourierSeries.Divergence.mass]
  norm_num

/-! ### One function -/

/-- `S_N` as a continuous linear map from `L¹` to itself. -/
def op (N : ℕ) : Lp ℂ 1 μ₁ →L[ℂ] Lp ℂ 1 μ₁ :=
  ∑ n ∈ Finset.Icc (-N : ℤ) N, (LinearMap.mkContinuous
    { toFun := fun f : Lp ℂ 1 μ₁ => AddCircle.fourierCoeff f n
      map_add' := fun f g => by
        rw [AddCircle.fourierCoeff_congr_ae (Lp.coeFn_add f g),
          AddCircle.fourierCoeff_add (L1.integrable_coeFn f) (L1.integrable_coeFn g)]; rfl
      map_smul' := fun c f => by
        rw [AddCircle.fourierCoeff_congr_ae (Lp.coeFn_smul c f), AddCircle.fourierCoeff_const_smul]; rfl }
    1 fun f => by
      -- `|f̂(n)| ≤ ‖f‖₁`
      rw [one_mul, L1.norm_eq_integral_norm]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      congr 1
      funext x
      rw [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]).smulRight
    (AddCircle.fourierLp (T := 1) 1 n)

lemma op_coe (N : ℕ) (f : Lp ℂ 1 μ₁) : op N f =ᵐ[μ₁] S N f := by
  have e : op N f = ∑ n ∈ Finset.Icc (-N : ℤ) N,
      AddCircle.fourierCoeff f n • AddCircle.fourierLp (T := 1) 1 n := by
    simp only [op, sum_apply]; rfl
  rw [e]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have all : ∀ᵐ x ∂μ₁, ∀ n : ℤ, (AddCircle.fourierCoeff f n • AddCircle.fourierLp (T := 1) 1 n :
      Lp ℂ 1 μ₁) x = AddCircle.fourierCoeff f n * AddCircle.fourier n x := by
    refine ae_all_iff.mpr fun n => ?_
    filter_upwards [Lp.coeFn_smul (AddCircle.fourierCoeff f n) (AddCircle.fourierLp (T := 1) 1 n),
      AddCircle.coeFn_fourierLp (T := 1) 1 n] with x h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  filter_upwards [all] with x hx
  rw [Finset.sum_apply, S]
  exact Finset.sum_congr rfl fun n _ => hx n

lemma op_norm (N : ℕ) (f : Lp ℂ 1 μ₁) : ‖op N f‖ = ∫ x, ‖S N f x‖ ∂μ₁ := by
  rw [L1.norm_eq_integral_norm]
  exact integral_congr_ae ((op_coe N f).fun_comp _)

/-- The norm of `S_N` is at least `∫ |S_N F_M|` for every `M`, and so at least `∫ |D_N|`. -/
lemma le_op (N : ℕ) : ∫ x, ‖D N x‖ ∂μ₁ ≤ ‖op N‖ := by
  refine le_of_tendsto (mean_tendsto N) ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  let f : Lp ℂ 1 μ₁ := (cont_int (F M)).toL1 _
  have hf : f =ᵐ[μ₁] F M := Integrable.coeFn_toL1 _
  have n1 : ‖f‖ = 1 := by
    rw [L1.norm_eq_integral_norm]
    exact (integral_congr_ae (hf.fun_comp _)).trans (mean_F hM)
  have := (op N).le_opNorm f
  rwa [n1, mul_one, op_norm, show S N f = S N (F M) by
    funext x; simp only [S, AddCircle.fourierCoeff_congr_ae hf]] at this

/-- ana.fourier-mean.false-integrable.witness. There is an integrable `f` for which the means of the
partial sums are not bounded. So the partial sums converge in the mean neither to `f` nor to another
integrable function. -/
theorem not_in_mean : ∃ f : T → ℂ, Integrable f μ₁ ∧
    (∀ C : ℝ, ∃ N, C < ∫ x, ‖S N f x‖ ∂μ₁) ∧
    ∀ g : T → ℂ, Integrable g μ₁ →
      ¬ Tendsto (fun N => ∫ x, ‖S N f x - g x‖ ∂μ₁) atTop (𝓝 0) := by
  have bad : ∃ f : Lp ℂ 1 μ₁, ∀ C : ℝ, ∃ N, C < ∫ x, ‖S N f x‖ ∂μ₁ := by
    by_contra! h
    obtain ⟨C, hC⟩ := banach_steinhaus (g := op) fun f => by
      obtain ⟨C, hC⟩ := h f
      exact ⟨C, fun N => (op_norm N f).trans_le (hC N)⟩
    obtain ⟨N, hN⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
      (eventually_gt_atTop (C / (4 / π ^ 2)))).exists
    rw [div_lt_iff₀' (by positivity)] at hN
    exact absurd (hN.trans_le ((mean_D N).trans ((le_op N).trans (hC N)))) (lt_irrefl _)
  obtain ⟨f, hf⟩ := bad
  refine ⟨f, L1.integrable_coeFn f, hf, fun g hg lim => ?_⟩
  obtain ⟨B, hB⟩ := lim.bddAbove_range
  obtain ⟨N, hN⟩ := hf (B + ∫ x, ‖g x‖ ∂μ₁)
  have iS : Integrable (S N f) μ₁ := cont_int ⟨_, S_cont N _⟩
  refine hN.not_ge ?_
  calc ∫ x, ‖S N f x‖ ∂μ₁ ≤ ∫ x, (‖S N f x - g x‖ + ‖g x‖) ∂μ₁ :=
        integral_mono iS.norm ((iS.sub hg).norm.add hg.norm) fun x => by
          simpa using norm_add_le (S N f x - g x) (g x)
    _ = _ := integral_add (iS.sub hg).norm hg.norm
    _ ≤ _ := by gcongr; exact hB (mem_range_self N)

end
end Arche.Lessons.FourierMeans.Integrable
