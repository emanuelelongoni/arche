import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic

/-! Critical values of a map between spaces of equal dimension have measure zero (top.morse.sard). -/
noncomputable section
namespace Arche.Lessons.Morse.Sard
open MeasureTheory Set Topology
open scoped ENNReal RealInnerProductSpace

variable {n : ℕ}

/-- The closed cube with the least corner `a` and the side `s`. -/
def cube (a : EuclideanSpace ℝ (Fin n)) (s : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + s}

lemma cubeConvex (a : EuclideanSpace ℝ (Fin n)) (s : ℝ) : Convex ℝ (cube a s) := by
  intro x hx y hy p q hp hq e i
  have h : (p • x + q • y) i = p * x i + q * y i := by simp
  rw [h]
  obtain ⟨x1,x2⟩ := hx i
  obtain ⟨y1,y2⟩ := hy i
  have mix (c : ℝ) : p * c + q * c = c := by rw [← add_mul,e,one_mul]
  constructor
  · linarith [mul_le_mul_of_nonneg_left x1 hp,mul_le_mul_of_nonneg_left y1 hq,mix (a i)]
  · linarith [mul_le_mul_of_nonneg_left x2 hp,mul_le_mul_of_nonneg_left y2 hq,mix (a i + s)]

/-- The diameter of a cube with the side `s` is at most `s√n`. -/
lemma cubeDiameter {a x y : EuclideanSpace ℝ (Fin n)} {s : ℝ} (hs : 0 ≤ s) (hx : x ∈ cube a s)
    (hy : y ∈ cube a s) : ‖x - y‖ ≤ s * √n := by
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
  calc ∑ i, ‖(x - y) i‖^2 ≤ ∑ _i : Fin n, s^2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Real.norm_eq_abs,sq_abs]
        have := hx i
        have := hy i
        apply sq_le_sq'
        · change -s ≤ x i - y i; linarith
        · change x i - y i ≤ s; linarith
    _ = s^2 * n := by simp [mul_comm]

lemma cubeCompact (a : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 ≤ s) : IsCompact (cube a s) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have : cube a s = ⋂ i, {x | a i ≤ x i} ∩ {x | x i ≤ a i + s} := by
      ext x; simp [cube]
    rw [this]
    exact isClosed_iInter fun i => (isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_le (by fun_prop) continuous_const)
  · apply Metric.isBounded_iff.mpr ⟨s * √n,fun x hx y hy => ?_⟩
    rw [dist_eq_norm]
    exact cubeDiameter hs hx hy

/-- Along each side of a cube there is a part of length `s / N` that contains the given number. -/
lemma part {N : ℕ} (hN : 0 < N) {a s x : ℝ} (hs : 0 < s) (h : a ≤ x) (h' : x ≤ a + s) :
    ∃ k : Fin N, a + k * (s / N) ≤ x ∧ x ≤ a + k * (s / N) + s / N := by
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have q : 0 < s / N := by positivity
  have top : (N:ℝ) * (s / N) = s := by field_simp
  let y := (x - a) / (s / N)
  have hy : y * (s / N) = x - a := div_mul_cancel₀ _ q.ne'
  have y0 : 0 ≤ y := div_nonneg (sub_nonneg.mpr h) q.le
  by_cases e : ⌊y⌋₊ < N
  · refine ⟨⟨_,e⟩,?_,?_⟩
    · have := mul_le_mul_of_nonneg_right (Nat.floor_le y0) q.le
      dsimp only
      linarith
    · have := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one y).le q.le
      dsimp only
      linarith
  · have big : (N:ℝ) ≤ y := (Nat.le_floor_iff y0).mp (not_lt.mp e)
    have := mul_le_mul_of_nonneg_right big q.le
    have c : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub hN]; simp
    refine ⟨⟨N-1,by omega⟩,?_,?_⟩
    · dsimp only; rw [c]; linarith
    · dsimp only; rw [c]; linarith

/-- The volume of a box whose sides are parallel to the vectors of an orthonormal basis. -/
lemma boxVolume (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n)) (r : Fin n → ℝ) :
    volume {y | ∀ i, |⟪b i,y - p⟫| ≤ r i} = ∏ i, ENNReal.ofReal (2 * r i) := by
  have h := (PiLp.volume_preserving_ofLp (Fin n)).comp b.measurePreserving_repr
  have e : {y | ∀ i, |⟪b i,y - p⟫| ≤ r i} = (WithLp.ofLp ∘ b.repr) ⁻¹'
      Icc (fun i => ⟪b i,p⟫ - r i) (fun i => ⟪b i,p⟫ + r i) := by
    ext y
    simp only [mem_ofPred_eq,mem_preimage,mem_Icc,Pi.le_def,Function.comp,
      OrthonormalBasis.repr_apply_apply,inner_sub_right,abs_le,← forall_and]
    refine forall_congr' fun i => ?_
    constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith
  rw [e,h.measure_preimage measurableSet_Icc.nullMeasurableSet,Real.volume_Icc_pi]
  exact Finset.prod_congr rfl fun i _ => by ring_nf

/-- The image of a linear map with determinant zero lies in a hyperplane, and there is an orthonormal
basis whose first vector is perpendicular to it. -/
lemma hyperplane {m : ℕ} (T : EuclideanSpace ℝ (Fin (m+1)) →L[ℝ] EuclideanSpace ℝ (Fin (m+1)))
    (h : T.det = 0) : ∃ b : OrthonormalBasis (Fin (m+1)) ℝ (EuclideanSpace ℝ (Fin (m+1))),
      ∀ v, ⟪b 0,T v⟫ = 0 := by
  let T' : EuclideanSpace ℝ (Fin (m+1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m+1)) := T
  have lt : LinearMap.range T' < ⊤ := LinearMap.range_lt_top_of_det_eq_zero h
  have ne : (LinearMap.range T')ᗮ ≠ ⊥ := fun e =>
    lt.ne (Submodule.orthogonal_eq_bot_iff.mp e)
  obtain ⟨w,hw,w0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  let u := (‖w‖⁻¹ : ℝ) • w
  have hu : ‖u‖ = 1 := by
    rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr w0)]
  have on : Orthonormal ℝ (({0} : Set (Fin (m+1))).domRestrict fun _ => u) := by
    refine ⟨fun _ => hu,fun i j ij => (ij (Subsingleton.elim i j)).elim⟩
  obtain ⟨b,hb⟩ := on.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨b,fun v => ?_⟩
  rw [hb 0 rfl]
  change ⟪(‖w‖⁻¹ : ℝ) • w,T v⟫ = 0
  rw [real_inner_smul_left,real_inner_comm]
  have : ⟪T v,w⟫ = 0 := (Submodule.mem_orthogonal _ _).mp hw _ ⟨v,rfl⟩
  rw [this,mul_zero]

variable {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {U Q : Set (EuclideanSpace ℝ (Fin n))} {A : ℝ}

/-- Step 1. The image of a small convex piece of `Q` with the diameter at most `d` that contains a
critical point lies in a box with the volume `2^n (A+1)^(n-1) ε d^n`: the side perpendicular to the
hyperplane is `2εd`, and the other sides are `2(A+ε)d`. -/
lemma smallImage (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hQ : IsCompact Q) (sub : Q ⊆ U)
    (hA : ∀ x ∈ Q, ‖fderiv ℝ f x‖ ≤ A) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    ∃ δ > 0, ∀ Q' ⊆ Q, Convex ℝ Q' → ∀ d, 0 ≤ d → d ≤ δ → (∀ x ∈ Q', ∀ y ∈ Q', ‖x - y‖ ≤ d) →
      ∀ x ∈ Q', (fderiv ℝ f x).det = 0 →
        ∃ S, f '' Q' ⊆ S ∧ volume S ≤ ENNReal.ofReal (2^n * (A+1)^(n-1) * ε * d^n) := by
  have cont : ContinuousOn (fderiv ℝ f) Q :=
    (hf.continuousOn_fderiv_of_isOpen ho le_rfl).mono sub
  obtain ⟨δ,hδ,uni⟩ := Metric.uniformContinuousOn_iff.mp
    (hQ.uniformContinuousOn_of_continuous cont) ε h0
  refine ⟨δ/2,half_pos hδ,fun Q' hQ' conv d d0 dδ diam x hx crit => ?_⟩
  -- the error is at most `ε |y - x|`
  have err (y) (hy : y ∈ Q') : ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ ε * ‖y - x‖ := by
    refine conv.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (fun z hz => ?_) (fun z hz => ?_) hx hy
    · exact (hf.contDiffAt (ho.mem_nhds (sub (hQ' hz)))).differentiableAt one_ne_zero
    · rw [← dist_eq_norm]
      refine (uni z (hQ' hz) x (hQ' hx) ?_).le
      rw [dist_eq_norm]
      linarith [diam z hz x hx]
  have A0 : 0 ≤ A := (norm_nonneg _).trans (hA x (hQ' hx))
  cases n with
  | zero =>
    -- there are no critical points in dimension zero
    have : (fderiv ℝ f x).det = 1 := by
      rw [ContinuousLinearMap.det,Subsingleton.elim (fderiv ℝ f x) (ContinuousLinearMap.id ℝ _)]
      exact LinearMap.det_id
    rw [this] at crit
    exact (one_ne_zero crit).elim
  | succ m =>
    obtain ⟨b,hb⟩ := hyperplane _ crit
    let r : Fin (m+1) → ℝ := Fin.cons (ε * d) fun _ => (A + ε) * d
    refine ⟨{y | ∀ i, |⟪b i,y - f x⟫| ≤ r i},?_,?_⟩
    · rintro _ ⟨y,hy,rfl⟩ i
      have yd := diam y hy x hx
      have e := err y hy
      have e' : ε * ‖y - x‖ ≤ ε * d := mul_le_mul_of_nonneg_left yd h0.le
      have unit (i v) : |⟪b i,v⟫| ≤ ‖v‖ := by
        have := abs_real_inner_le_norm (b i) v
        rwa [b.norm_eq_one,one_mul] at this
      refine Fin.cases ?_ (fun j => ?_) i
      · have : ⟪b 0,f y - f x⟫ = ⟪b 0,f y - f x - fderiv ℝ f x (y - x)⟫ := by
          rw [inner_sub_right _ (f y - f x),hb,sub_zero]
        rw [this]
        exact (unit 0 _).trans (e.trans e')
      · refine (unit _ _).trans ?_
        have t := norm_add_le (f y - f x - fderiv ℝ f x (y - x)) (fderiv ℝ f x (y - x))
        rw [sub_add_cancel] at t
        have l := ((fderiv ℝ f x).le_opNorm (y - x)).trans
          (mul_le_mul (hA x (hQ' hx)) yd (norm_nonneg _) A0)
        change _ ≤ (A + ε) * d
        linarith
    · rw [boxVolume,Fin.prod_univ_succ]
      simp only [r,Fin.cons_zero,Fin.cons_succ,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [Nat.add_sub_cancel]
      calc 2 * (ε * d) * (2 * ((A + ε) * d))^m
          = 2^(m+1) * (A + ε)^m * ε * d^(m+1) := by rw [mul_pow,mul_pow]; ring
        _ ≤ 2^(m+1) * (A + 1)^m * ε * d^(m+1) := by gcongr

/-- Step 2. The image of the critical points in a cube has measure zero. -/
lemma cubeImage (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (a : EuclideanSpace ℝ (Fin n)) {s : ℝ}
    (hs : 0 < s) (sub : cube a s ⊆ U) :
    volume (f '' {x ∈ cube a s | (fderiv ℝ f x).det = 0}) = 0 := by
  have hQ := cubeCompact a hs.le
  obtain ⟨A',hA'⟩ := hQ.exists_bound_of_continuousOn
    ((hf.continuousOn_fderiv_of_isOpen ho le_rfl).mono sub)
  let A := max A' 0
  have hA (x) (hx : x ∈ cube a s) : ‖fderiv ℝ f x‖ ≤ A := (hA' x hx).trans (le_max_left _ _)
  have A0 : 0 ≤ A := le_max_right _ _
  -- the bound for the sum of all volumes does not depend on `N`
  have bound {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
      volume (f '' {x ∈ cube a s | (fderiv ℝ f x).det = 0}) ≤
        ENNReal.ofReal ((2 * s * √n)^n * (A+1)^(n-1) * ε) := by
    obtain ⟨δ,hδ,small⟩ := smallImage ho hf hQ sub hA h0 h1
    obtain ⟨N,hN⟩ := exists_nat_gt (max (s * √n / δ) 0)
    have hN0 : (0:ℝ) < N := (le_max_right _ _).trans_lt hN
    have hN1 : 0 < N := Nat.cast_pos.mp hN0
    let d := s * √n / N
    have dδ : d ≤ δ := by
      rw [div_le_iff₀ hN0,mul_comm δ]
      exact ((div_lt_iff₀ hδ).mp ((le_max_left _ _).trans_lt hN)).le
    let corner (k : Fin n → Fin N) : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun i => a i + (k i : ℕ) * (s / N)
    let piece (k : Fin n → Fin N) := cube (corner k) (s / N)
    have inside (k) : piece k ⊆ cube a s := by
      intro x hx i
      obtain ⟨u,v⟩ := hx i
      change a i + (k i : ℕ) * (s / N) ≤ x i at u
      change x i ≤ a i + (k i : ℕ) * (s / N) + s / N at v
      have q : 0 < s / N := by positivity
      refine ⟨by nlinarith [(Nat.cast_nonneg (k i : ℕ) : (0:ℝ) ≤ _)],?_⟩
      have w : ((k i : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast (k i).isLt
      have := mul_le_mul_of_nonneg_right w q.le
      have top : (N:ℝ) * (s / N) = s := by field_simp
      linarith
    have cover : f '' {x ∈ cube a s | (fderiv ℝ f x).det = 0} ⊆
        ⋃ k, f '' {x ∈ piece k | (fderiv ℝ f x).det = 0} := by
      rintro _ ⟨x,⟨hx,c⟩,rfl⟩
      choose k hk using fun i => part hN1 hs (hx i).1 (hx i).2
      exact mem_iUnion.mpr ⟨k,x,⟨hk,c⟩,rfl⟩
    have one (k) : volume (f '' {x ∈ piece k | (fderiv ℝ f x).det = 0}) ≤
        ENNReal.ofReal (2^n * (A+1)^(n-1) * ε * d^n) := by
      by_cases h : ∃ x ∈ piece k, (fderiv ℝ f x).det = 0
      · obtain ⟨x,hx,c⟩ := h
        obtain ⟨S,hS,vol⟩ := small (piece k) (inside k) (cubeConvex _ _) d (by positivity) dδ
          (fun x hx y hy => (cubeDiameter (by positivity) hx hy).trans_eq (by ring)) x hx c
        exact (measure_mono ((image_mono (sep_subset _ _)).trans hS)).trans vol
      · have : {x ∈ piece k | (fderiv ℝ f x).det = 0} = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun x hx => h ⟨x,hx⟩
        rw [this,image_empty,measure_empty]
        exact zero_le
    calc _ ≤ ∑ k, volume (f '' {x ∈ piece k | (fderiv ℝ f x).det = 0}) :=
          (measure_mono cover).trans (measure_iUnion_fintype_le _ _)
      _ ≤ ∑ _k : Fin n → Fin N, ENNReal.ofReal (2^n * (A+1)^(n-1) * ε * d^n) :=
          Finset.sum_le_sum fun k _ => one k
      _ = ENNReal.ofReal ((N:ℝ)^n * (2^n * (A+1)^(n-1) * ε * d^n)) := by
          rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
            nsmul_eq_mul,ENNReal.ofReal_mul (p := (N:ℝ)^n) (by positivity),← Nat.cast_pow,ENNReal.ofReal_natCast]
      _ = _ := by
          congr 1
          have : (N:ℝ)^n * d^n = (s * √n)^n := by
            rw [← mul_pow]
            congr 1
            change (N:ℝ) * (s * √n / N) = _
            field_simp
          calc _ = 2^n * ((N:ℝ)^n * d^n) * (A+1)^(n-1) * ε := by ring
            _ = _ := by rw [this,← mul_pow,mul_assoc 2 s]
  -- here `ε` is arbitrary
  let c := (2 * s * √n)^n * (A+1)^(n-1)
  have lim : Filter.Tendsto (fun ε => ENNReal.ofReal (c * ε)) (𝓝[>] 0) (𝓝 0) := by
    have : Filter.Tendsto (fun ε => ENNReal.ofReal (c * ε)) (𝓝 0) (𝓝 (ENNReal.ofReal (c * 0))) :=
      ENNReal.tendsto_ofReal (Filter.tendsto_id.const_mul c)
    rw [mul_zero,ENNReal.ofReal_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine le_antisymm (ge_of_tendsto lim ?_) zero_le
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
  exact bound hε.1 hε.2

/-- top.morse.sard.proof. The derivative is the total derivative `fderiv`, and the volume is the
Lebesgue measure on `ℝⁿ` with the Euclidean norm. -/
theorem sard (n : ℕ) {U : Set (EuclideanSpace ℝ (Fin n))} (ho : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ContDiffOn ℝ 1 f U) :
    volume (f '' {x ∈ U | (fderiv ℝ f x).det = 0}) = 0 := by
  have near (x) (hx : x ∈ U) : ∃ a s, 0 < s ∧ cube a s ⊆ U ∧ cube a s ∈ 𝓝 x := by
    obtain ⟨ε,hε,ball⟩ := Metric.isOpen_iff.mp ho x hx
    have q : 0 < √n + 1 := by positivity
    let s := ε / (√n + 1)
    have hs : 0 < s := div_pos hε q
    have hx' : x ∈ cube (WithLp.toLp 2 fun i => x i - s / 2) s := fun i => by
      change x i - s / 2 ≤ x i ∧ x i ≤ x i - s / 2 + s
      constructor <;> linarith
    refine ⟨WithLp.toLp 2 fun i => x i - s / 2,s,hs,fun y hy => ball ?_,?_⟩
    · rw [Metric.mem_ball,dist_eq_norm]
      have : s * (√n + 1) = ε := div_mul_cancel₀ _ q.ne'
      linarith [cubeDiameter hs.le hy hx']
    · refine Filter.mem_of_superset (Metric.ball_mem_nhds x (half_pos hs)) fun y hy i => ?_
      rw [Metric.mem_ball,dist_eq_norm] at hy
      have := (abs_le.mp ((PiLp.norm_apply_le (y - x) i).trans hy.le))
      change -(s/2) ≤ y i - x i ∧ y i - x i ≤ s/2 at this
      change x i - s / 2 ≤ y i ∧ y i ≤ x i - s / 2 + s
      constructor <;> linarith
  choose! a s hs inside nhd using near
  obtain ⟨t,tU,ct,cov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    fun x hx => mem_nhdsWithin_of_mem_nhds (nhd x hx)
  have : f '' {x ∈ U | (fderiv ℝ f x).det = 0} ⊆
      ⋃ x ∈ t, f '' {y ∈ cube (a x) (s x) | (fderiv ℝ f y).det = 0} := by
    rintro _ ⟨y,⟨hy,c⟩,rfl⟩
    obtain ⟨x,hx,h⟩ := mem_iUnion₂.mp (cov hy)
    exact mem_iUnion₂.mpr ⟨x,hx,y,⟨h,c⟩,rfl⟩
  refine measure_mono_null this ((measure_biUnion_null_iff ct).mpr fun x hx => ?_)
  exact cubeImage ho hf _ (hs x (tU hx)) (inside x (tU hx))

end Arche.Lessons.Morse.Sard
