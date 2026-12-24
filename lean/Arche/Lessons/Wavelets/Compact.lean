import Arche.Lessons.Wavelets.CompactNested

/-! When a function with bounded support is a scaling function: `ana.wavelets.compact`. -/

noncomputable section
open MeasureTheory Filter Topology Submodule
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace Arche.Lessons.Wavelets.Compact
open Scaling Multiresolution CompactNested
open CompactNested.Good (near coef coef_zero card_Icc)

attribute [local instance] level_complete

variable {N : ℕ} {φ : ℝ → ℂ} {c : ℤ → ℂ}

lemma coef_scaled (φ f : ℝ → ℂ) (j k : ℤ) (x : ℝ) :
    coef φ j k f * scaled j k φ x =
      φ ((2:ℝ)^j * x - k) * ((((2:ℝ)^j : ℝ) : ℂ) * ∫ y, f y * conj (φ ((2:ℝ)^j * y - k))) := by
  have e : (fun y => f y * conj (scaled j k φ y)) = fun y =>
      (((2:ℝ) ^ ((j:ℝ)/2) : ℝ) : ℂ) * (f y * conj (φ ((2:ℝ)^j * y - k))) := by
    funext y; simp only [scaled, map_mul, Complex.conj_ofReal]; ring
  have r : (((2:ℝ) ^ ((j:ℝ)/2) : ℝ) : ℂ) * (((2:ℝ) ^ ((j:ℝ)/2) : ℝ) : ℂ) = (((2:ℝ)^j : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, root_sq]
  rw [coef, e, integral_const_mul, scaled]
  linear_combination
    (φ ((2:ℝ)^j * x - k) * ∫ y, f y * conj (φ ((2:ℝ)^j * y - k))) * r

/-- Step 2, the local average: if `f` varies by at most `ε` on intervals of length `N 2^{-j}`,
then `|P_j f - f| ≤ (N+1) N M² ε` almost everywhere. -/
lemma average (G : Good N φ c) {M : ℝ} (hM : ∀ x, ‖φ x‖ ≤ M) {f : ℝ → ℂ}
    {r : ℝ} (hf : Integrable f volume) (hr : ∀ x, x ∉ Set.Icc (-r) r → f x = 0) {ε : ℝ} (hε : 0 ≤ ε) (j : ℤ)
    (near_f : ∀ x y, |x-y| ≤ (N:ℝ) / 2^j → ‖f x - f y‖ ≤ ε) :
    ∀ᵐ x, ‖∑ k ∈ near N j r, coef φ j k f * scaled j k φ x - f x‖ ≤ (N+1) * (N * M^2 * ε) := by
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have p := two_pos j
  filter_upwards [(quasi j 0).ae G.unity] with x hx
  simp only [Int.cast_zero, sub_zero] at hx
  -- the integers `k` with `2^j x ∈ [k,k+N]`
  set A : Finset ℤ := Finset.Icc ⌈2^j * x - N⌉ ⌊2^j * x⌋ with hA
  have out {k : ℤ} (hk : k ∉ A) : φ ((2:ℝ)^j * x - k) = 0 := by
    by_contra q
    obtain ⟨a, b⟩ := G.supp_scaled q
    exact hk (Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr a⟩)
  have one : ∑ k ∈ A, φ ((2:ℝ)^j * x - k) = 1 := by
    rw [← hx, tsum_eq_sum fun k hk => out hk]
  have s1 : ∑ k ∈ near N j r, coef φ j k f * scaled j k φ x =
      ∑ k ∈ A, coef φ j k f * scaled j k φ x := by
    refine (Finset.sum_subset (Finset.subset_union_left (s₂ := A)) fun k _ hk => ?_).trans
      (Finset.sum_subset (Finset.subset_union_right (s₁ := near N j r)) fun k _ hk => ?_).symm
    · rw [G.coef_zero hr hk, zero_mul]
    · rw [scaled, out hk, mul_zero, mul_zero]
  have iφ (k : ℤ) : Integrable (fun y => conj (φ ((2:ℝ)^j * y - k))) volume := by
    have := (G.integrable.comp_sub_right (k:ℝ)).comp_mul_left' p.ne'
    exact (Complex.conjCLE.toContinuousLinearMap).integrable_comp this
  have mφ (k : ℤ) : AEStronglyMeasurable (fun y => conj (φ ((2:ℝ)^j * y - k))) volume :=
    (iφ k).aestronglyMeasurable
  have ifφ (k : ℤ) : Integrable (fun y => f y * conj (φ ((2:ℝ)^j * y - k))) volume :=
    hf.mul_bdd (c := M) (mφ k) (.of_forall fun y => by simpa using hM _)
  have s2 : ∑ k ∈ A, coef φ j k f * scaled j k φ x - f x =
      ∑ k ∈ A, φ ((2:ℝ)^j * x - k) *
        ((((2:ℝ)^j : ℝ) : ℂ) * ∫ y, (f y - f x) * conj (φ ((2:ℝ)^j * y - k))) := by
    conv_lhs => rw [← mul_one (f x), ← one, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coef_scaled]
    have : ∫ y, (f y - f x) * conj (φ ((2:ℝ)^j * y - k)) =
        (∫ y, f y * conj (φ ((2:ℝ)^j * y - k))) - f x * ∫ y, conj (φ ((2:ℝ)^j * y - k)) := by
      simp only [sub_mul]
      rw [integral_sub (ifφ k) ((iφ k).const_mul _), integral_const_mul]
    rw [this]
    linear_combination (φ ((2:ℝ)^j * x - k) * f x) * (G.mass j k)
  rw [s1, s2]
  have bound : ∀ k ∈ A, ‖φ ((2:ℝ)^j * x - k) *
      ((((2:ℝ)^j : ℝ) : ℂ) * ∫ y, (f y - f x) * conj (φ ((2:ℝ)^j * y - k)))‖ ≤ N * M^2 * ε := by
    intro k _
    by_cases q : φ ((2:ℝ)^j * x - k) = 0
    · rw [q, zero_mul, norm_zero]; positivity
    obtain ⟨x1, x2⟩ := G.supp_scaled q
    set T := Set.Icc ((k:ℝ) / 2^j) ((k + N) / 2^j)
    have eT : ∫ y, (f y - f x) * conj (φ ((2:ℝ)^j * y - k)) =
        ∫ y in T, (f y - f x) * conj (φ ((2:ℝ)^j * y - k)) := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
      by_contra h
      have h' : φ ((2:ℝ)^j * y - k) ≠ 0 := fun z => h (by rw [z]; simp)
      obtain ⟨a, b⟩ := G.supp_scaled h'
      exact hy ⟨by rw [div_le_iff₀ p]; linarith, by rw [le_div_iff₀ p]; linarith⟩
    have bT : ‖∫ y in T, (f y - f x) * conj (φ ((2:ℝ)^j * y - k))‖ ≤ (ε * M) * volume.real T := by
      refine norm_setIntegral_le_of_norm_le_const (by simp [T]) fun y hy => ?_
      rw [norm_mul]
      refine mul_le_mul (near_f y x ?_) (by simpa using hM _) (norm_nonneg _) hε
      have y1 := (div_le_iff₀ p).mp hy.1
      have y2 := (le_div_iff₀ p).mp hy.2
      rw [le_div_iff₀ p, ← abs_of_pos p, ← abs_mul, abs_le]
      constructor <;> linarith
    have vT : volume.real T = N / 2^j := by
      simp only [T, Measure.real, Real.volume_Icc]
      rw [ENNReal.toReal_ofReal]
      · ring
      · rw [← sub_div]; simp; positivity
    rw [norm_mul, norm_mul, eT, Complex.norm_real, Real.norm_of_nonneg p.le]
    calc _ ≤ M * (2^j * ((ε * M) * (N / 2^j))) := by
          rw [← vT]
          gcongr
          exact hM _
      _ = N * M^2 * ε := by field_simp
  refine (norm_sum_le_of_le _ bound).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have := card_Icc (a := 2^j * x - N) (b := 2^j * x) (by simp; positivity)
  linarith

/-- Step 2: `‖P_j f - f‖ → 0` for `j → ∞`. -/
lemma fine (G : Good N φ c) {f : ℝ → ℂ} (cf : Continuous f) (hc : HasCompactSupport f)
    (mf : MemLp f 2 volume) {η : ℝ} (hη : 0 < η) :
    ∃ J : ℕ, ∀ j : ℤ, J ≤ j → ‖(space φ j).starProjection (cls volume f) - cls volume f‖ ≤ η := by
  obtain ⟨M, hM⟩ := G.bounded
  obtain ⟨r, r0, hr⟩ := radius hc
  -- the constant in the estimate, and the choice of `ε`
  set K : ℝ := (N+1) * (N * M^2) * √(2*(r+N)) with hK
  have K0 : 0 ≤ K := by positivity
  set ε := η / (K+1)
  have ε0 : 0 < ε := by positivity
  obtain ⟨δ, δ0, hδ⟩ := Metric.uniformContinuous_iff.mp (hc.uniformContinuous_of_continuous cf) ε ε0
  obtain ⟨J, hJ⟩ := exists_nat_gt (N/δ)
  refine ⟨J, fun j hj => ?_⟩
  have big : (J:ℝ) ≤ 2^j := by
    have a : (J:ℝ) ≤ 2^J := by exact_mod_cast J.lt_two_pow_self.le
    refine a.trans ?_
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) hj
  have one : (1:ℝ) ≤ 2^j := one_le_zpow₀ (by norm_num) (by omega)
  have p := two_pos j
  have av := average G hM (cf.integrable_of_hasCompactSupport hc) hr ε0.le j fun x y hxy => by
    rw [← dist_eq_norm]
    refine (hδ ?_).le
    rw [Real.dist_eq]
    refine hxy.trans_lt ?_
    rw [div_lt_iff₀ p, ← div_lt_iff₀' δ0]
    exact hJ.trans_le big
  set g : ℝ → ℂ := fun x => ∑ k ∈ near N j r, coef φ j k f * scaled j k φ x
  have ms (k : ℤ) : MemLp (fun x => coef φ j k f * scaled j k φ x) 2 volume :=
    (memLp_scaled j k G.memφ).const_mul _
  have mg : MemLp g 2 volume := memLp_finsetSum _ fun k _ => ms k
  have eg : (space φ j).starProjection (cls volume f) = cls volume g := by
    rw [G.projection mf hr j, cls_sum _ fun k _ => ms k]
    exact Finset.sum_congr rfl fun k _ => (cls_smul _ (memLp_scaled j k G.memφ)).symm
  have ed : cls volume g - cls volume f = cls volume (fun x => g x - f x) := by
    have := cls_add (mg.sub mf) mf
    simp only [Pi.sub_apply, sub_add_cancel] at this
    rw [this, add_sub_cancel_right]; rfl
  have bd : ∀ᵐ x, ‖g x - f x‖ ≤ (Set.Icc (-(r+N)) (r+N)).indicator
      (fun _ => (N+1) * (N * M^2 * ε)) x := by
    filter_upwards [av] with x hx
    by_cases q : x ∈ Set.Icc (-(r+N)) (r+N)
    · rw [Set.indicator_of_mem q]; exact hx
    rw [Set.indicator_of_notMem q]
    have fx : f x = 0 := hr x fun m => q ⟨by linarith [m.1, (Nat.cast_nonneg N : (0:ℝ) ≤ N)],
      by linarith [m.2, (Nat.cast_nonneg N : (0:ℝ) ≤ N)]⟩
    have gx : g x = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      by_cases z : φ ((2:ℝ)^j * x - k) = 0
      · simp [scaled, z]
      exfalso
      obtain ⟨a, b⟩ := G.supp_scaled z
      obtain ⟨k1, k2⟩ := Finset.mem_Icc.mp hk
      have k1 := Int.ceil_le.mp k1
      have k2 := Int.le_floor.mp k2
      have N1 : (N:ℝ) ≤ 2^j * N := le_mul_of_one_le_left (by positivity) one
      apply q
      constructor
      · refine le_of_mul_le_mul_left ?_ p; linarith
      · refine le_of_mul_le_mul_left ?_ p; linarith
    rw [fx, gx]; simp
  have nb := norm_box (mg.sub mf).aestronglyMeasurable (by linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]) bd
  rw [eg, ed]
  refine le_of_sq_le_sq ?_ hη.le
  refine nb.trans ?_
  have sq : √(2*(r+N))^2 = 2*(r+N) := Real.sq_sqrt (by positivity)
  have eq : (K * ε)^2 = ((N+1) * (N * M^2 * ε))^2 * √(2*(r+N))^2 := by rw [hK]; ring
  calc _ = (K * ε)^2 := by rw [eq, sq]; ring
    _ ≤ η^2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        change K * (η/(K+1)) ≤ η
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

/-- Continuous functions with bounded support are dense. -/
lemma approx (u : H) {η : ℝ} (hη : 0 < η) : ∃ f : ℝ → ℂ, Continuous f ∧ HasCompactSupport f ∧
    MemLp f 2 volume ∧ ‖u - cls volume f‖ ≤ η := by
  obtain ⟨f, hc, hf, cf, mf⟩ := (Lp.memLp u).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num)
    (ε := ENNReal.ofReal η) (by simpa using hη)
  refine ⟨f, cf, hc, mf, ?_⟩
  rw [cls_eq mf]
  conv_lhs => rw [← Lp.toLp_coeFn u (Lp.memLp u)]
  rw [← MemLp.toLp_sub, Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal hη.le hf

lemma dense (G : Good N φ c) : Dense (⋃ j, (space φ j : Set H)) := by
  rw [Metric.dense_iff]
  intro u η hη
  obtain ⟨f, cf, hc, mf, hf⟩ := approx u (by positivity : 0 < η/3)
  obtain ⟨J, hJ⟩ := fine G cf hc mf (by positivity : 0 < η/3)
  refine ⟨(space φ J).starProjection (cls volume f), ?_,
    Set.mem_iUnion.mpr ⟨J, starProjection_apply_mem _ _⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have h := hJ J le_rfl
  calc _ = ‖((space φ J).starProjection (cls volume f) - cls volume f) - (u - cls volume f)‖ := by
        congr 1; abel
    _ ≤ η/3 + η/3 := (norm_sub_le _ _).trans (add_le_add h hf)
    _ < η := by linarith

/-- Step 3: `‖P_j f‖² ≤ (2r+N+1) 2^j M² (∫|f|)²` for `j ≤ 0`. -/
lemma coarse (G : Good N φ c) {M : ℝ} (hM : ∀ x, ‖φ x‖ ≤ M) {f : ℝ → ℂ} (mf : MemLp f 2 volume)
    (hf : Integrable f volume) {r : ℝ} (r0 : 0 ≤ r) (hr : ∀ x, x ∉ Set.Icc (-r) r → f x = 0)
    {j : ℤ} (hj : j ≤ 0) : ‖(space φ j).starProjection (cls volume f)‖^2 ≤
      (2*r+N+1) * 2^j * M^2 * (∫ x, ‖f x‖)^2 := by
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have p := two_pos j
  have one : (2:ℝ)^j ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) hj
  have e : ‖(space φ j).starProjection (cls volume f)‖^2 = ∑ k ∈ near N j r, ‖coef φ j k f‖^2 := by
    rw [G.projection mf hr j, ← inner_self_eq_norm_sq (𝕜 := ℂ), (G.orthoj j).inner_sum]
    simp only [map_sum, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have b (k : ℤ) : ‖coef φ j k f‖^2 ≤ 2^j * M^2 * (∫ x, ‖f x‖)^2 := by
    have h : ‖coef φ j k f‖ ≤ (2:ℝ)^((j:ℝ)/2) * M * ∫ x, ‖f x‖ := by
      rw [coef, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hf.norm.const_mul _) (.of_forall fun x => ?_)
      rw [norm_mul, RCLike.norm_conj, scaled, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), mul_comm]
      gcongr
      exact hM _
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq ?_
    rw [← root_sq j]; ring
  rw [e]
  refine (Finset.sum_le_sum fun k _ => b k).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have cd := card_Icc (a := -(2^j * r) - N) (b := 2^j * r)
    (by have := mul_nonneg p.le r0; linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)])
  have : (2:ℝ)^j * r ≤ r := mul_le_of_le_one_left r0 one
  have cd' : ((near N j r).card : ℝ) ≤ 2*r+N+1 := cd.trans (by linarith)
  calc _ ≤ (2*r+N+1) * (2^j * M^2 * (∫ x, ‖f x‖)^2) := by gcongr
    _ = _ := by ring

/-- Step 3: the intersection is zero. -/
lemma inter (G : Good N φ c) : ⋂ j, (space φ j : Set H) = {0} := by
  obtain ⟨M, hM⟩ := G.bounded
  refine Set.Subset.antisymm (fun u hu => ?_) (by simp)
  rw [Set.mem_iInter] at hu
  rw [Set.mem_singleton_iff, ← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  obtain ⟨f, cf, hc, mf, hf⟩ := approx u hε
  obtain ⟨r, r0, hr⟩ := radius hc
  set C := (2*r+N+1) * M^2 * (∫ x, ‖f x‖)^2
  -- `P_j f → 0` for `j → -∞`
  have t : Tendsto (fun n : ℕ => (space φ (-(n:ℤ))).starProjection (cls volume f)) atTop (𝓝 0) := by
    have q : Tendsto (fun n : ℕ => C * (1/2:ℝ)^n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1/2:ℝ) < 1)).const_mul C
    have s : Tendsto (fun n : ℕ => ‖(space φ (-(n:ℤ))).starProjection (cls volume f)‖^2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => sq_nonneg _) (fun n => ?_) q
      refine (coarse G hM mf (cf.integrable_of_hasCompactSupport hc) r0 hr (j := -(n:ℤ)) (by simp)).trans_eq ?_
      simp only [C, zpow_neg, zpow_natCast, one_div, inv_pow]; ring
    have s' := s.sqrt
    simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at s'
    exact tendsto_zero_iff_norm_tendsto_zero.mpr s'
  have b (n : ℕ) : ‖u‖ ≤ ε + ‖(space φ (-(n:ℤ))).starProjection (cls volume f)‖ := by
    have e : u = (space φ (-(n:ℤ))).starProjection (u - cls volume f) +
        (space φ (-(n:ℤ))).starProjection (cls volume f) := by
      rw [← map_add, sub_add_cancel]
      exact (starProjection_eq_self_iff.mpr (hu _)).symm
    calc ‖u‖ = _ := congrArg norm e
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by gcongr; exact (norm_starProjection_apply_le _ _).trans hf
  have l := (t.norm.const_add ε)
  rw [norm_zero, add_zero] at l
  exact ge_of_tendsto' l b

/-- Step 4: the `V_j` are a multiresolution analysis. -/
lemma analysis (G : Good N φ c) : Multiresolution (space φ) φ where
  closed j := isClosed_topologicalClosure _
  mem := by
    refine ⟨G.memφ, ?_⟩
    have : cls volume (scaled 0 0 φ) ∈ space φ 0 := le_topologicalClosure _ (subset_span ⟨0, rfl⟩)
    simpa [scaled_zero] using this
  increasing := G.increasing
  scale := G.scale
  dense := dense G
  inter := inter G
  basis := by
    refine ⟨fun k => ?_, G.ortho, ?_⟩
    · simpa [scaled_zero] using memLp_scaled 0 k G.memφ
    · simp only [space, scaled_zero]

/-- `ψ(x) = ∑ (-1)^n \bar c_{1-n} φ(2x-n)`. -/
def wave (φ : ℝ → ℂ) (c : ℤ → ℂ) : ℝ → ℂ :=
  fun x => ∑' n : ℤ, (-1)^n * conj (c (1-n)) * φ (2*x - n)

lemma wave_sum (G : Good N φ c) : wave φ c = fun x => ∑ n ∈ Finset.Icc (1-(N:ℤ)) 1,
    (-1)^n * conj (c (1-n)) * φ (2*x - n) := by
  funext x
  refine tsum_eq_sum fun n hn => ?_
  rw [Finset.mem_Icc, not_and_or] at hn
  rw [G.coeff (1-n) (by omega)]; simp

/-- Step 4: the numbers `hₙ` are `cₙ/√2`, and the function `ψ` there is the one here. -/
lemma pair (G : Good N φ c) : Refines φ (fun n => c n / √2) ∧
    Partner φ (fun n => c n / √2) (wave φ c) := by
  have m (n : ℤ) : MemLp (fun x => φ (2*x - n)) 2 volume := by
    simpa using memLp_affine 1 n G.memφ
  have r2 : (√2 : ℂ) ≠ 0 := by simp
  have cs (a : ℂ) (n : ℤ) : (a / √2) • cls volume (fun x => (√2 : ℂ) * φ (2*x - n)) =
      cls volume (fun x => a * φ (2*x - n)) := by
    rw [cls_smul _ (m n), cls_smul _ (m n), smul_smul, div_mul_cancel₀ _ r2]
  constructor
  · constructor
    · refine summable_of_ne_finset_zero (s := Finset.Icc (0:ℤ) N) fun n hn => ?_
      rw [Finset.mem_Icc, not_and_or] at hn
      simp [G.coeff n (by omega)]
    · simp only [cs]
      rw [cls_congr G.refine, cls_sum _ fun n _ => (m n).const_mul _]
      refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
      rw [Finset.mem_Icc, not_and_or] at hn
      rw [cls_smul _ (m n), G.coeff n (by omega), zero_smul]
  · constructor
    · rw [wave_sum G]
      exact memLp_finsetSum _ fun n _ => (m n).const_mul _
    · have e (n : ℤ) : (-1)^n * conj (c (1-n) / √2) = ((-1)^n * conj (c (1-n))) / √2 := by
        rw [map_div₀, Complex.conj_ofReal, mul_div_assoc]
      simp only [e, cs]
      rw [wave_sum G, cls_sum _ fun n _ => (m n).const_mul _]
      refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
      rw [Finset.mem_Icc, not_and_or] at hn
      rw [cls_smul _ (m n), G.coeff (1-n) (by omega)]; simp

/-- `ana.wavelets.compact.proof`. -/
theorem certificate (G : Good N φ c) :
    Multiresolution (space φ) φ ∧ Wavelet (wave φ c) ∧
      ∃ a b : ℝ, ∀ x, x ∉ Set.Icc a b → wave φ c x = 0 := by
  obtain ⟨r, p⟩ := pair G
  refine ⟨analysis G, (((Multiresolution.certificate (analysis G)).2 _ r).2 _ p).2,
    (1-N)/2, (1+N)/2, fun x hx => ?_⟩
  rw [wave_sum G]
  refine Finset.sum_eq_zero fun n hn => ?_
  obtain ⟨n1, n2⟩ := Finset.mem_Icc.mp hn
  have n1 : (1:ℝ) - N ≤ n := by exact_mod_cast n1
  have n2 : (n:ℝ) ≤ 1 := by exact_mod_cast n2
  rw [G.supp, mul_zero]
  exact fun q => hx ⟨by linarith [q.1], by linarith [q.2]⟩

end Arche.Lessons.Wavelets.Compact
