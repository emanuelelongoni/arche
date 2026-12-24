import Arche.Lessons.HilbertSpaces.Orthonormal
import Arche.Lessons.Wavelets.BalianLowBox

/-! The Zak transform: steps 1 and 2 of `ana.wavelets.zak.proof`. The rules for shifts and
the continuity are in `Zak.lean`. -/

open MeasureTheory Filter Real Set
open scoped Real Topology ComplexConjugate ENNReal

namespace Arche.Lessons.Wavelets.ZakIsometry

noncomputable section
open Complex (I)
open Arche.Lessons.Wavelets.Derivative Arche.Lessons.Wavelets.Uncertainty
open Arche.Lessons.Wavelets.BalianLowBox

/-- Lebesgue measure on `[0,1]`. -/
def J : Measure ℝ := volume.restrict (Icc 0 1)
/-- Lebesgue measure on the square `Q = [0,1]²`. -/
def Q : Measure (ℝ × ℝ) := volume.restrict (Icc 0 1 ×ˢ Icc 0 1)

lemma J_Ioc : J = volume.restrict (Ioc 0 1) := (Measure.restrict_congr_set Ioc_ae_eq_Icc).symm
lemma Q_prod : Q = J.prod J := by rw [J, Measure.prod_restrict]; rfl

instance : IsProbabilityMeasure J := ⟨by simp [J]⟩
instance : IsProbabilityMeasure Q := by rw [Q_prod]; infer_instance

lemma lint_Q {φ : ℝ × ℝ → ℝ≥0∞} (h : AEMeasurable φ Q) :
    ∫⁻ p, φ p ∂Q = ∫⁻ x, ∫⁻ ξ, φ (x, ξ) ∂J ∂J := by
  rw [Q_prod] at h ⊢; exact lintegral_prod _ h

/-- The wave `e^{2πimx}`. -/
def w (m : ℤ) (x : ℝ) : ℂ := Complex.exp (2 * π * I * m * x)

lemma w_cont (m : ℤ) : Continuous (w m) := by unfold w; fun_prop
lemma w_norm (m : ℤ) (x : ℝ) : ‖w m x‖ = 1 := osc_norm m x
lemma w_enorm (m : ℤ) (x : ℝ) : ‖w m x‖ₑ = 1 := by rw [← ofReal_norm, w_norm]; simp
lemma w_add (m n : ℤ) (x : ℝ) : w (m + n) x = w m x * w n x := by
  rw [w, w, w, ← Complex.exp_add]; congr 1; push_cast; ring
lemma w_zero (x : ℝ) : w 0 x = 1 := by simp [w]
lemma w_conj (m : ℤ) (x : ℝ) : conj (w m x) = w (-m) x := by
  rw [w, w, ← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast]
  push_cast; ring
lemma w_int (m n : ℤ) (x : ℝ) : w m (x + n) = w m x := by
  rw [w, w, show (2 * π * I * m * (x + n : ℝ) : ℂ) = 2 * π * I * m * x + (m * n : ℤ) * (2 * π * I) by
    push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The term `f(x+k) e^{-2πikξ}` of the series. -/
def term (f : ℝ → ℂ) (k : ℤ) (p : ℝ × ℝ) : ℂ := f (p.1 + k) * w (-k) p.2

/-- The square of the norm in `L²`. -/
lemma enorm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ} (h : MemLp f 2 μ) :
    ‖h.toLp f‖ₑ^2 = ∫⁻ x, ‖f x‖ₑ^2 ∂μ := by
  rw [Lp.eNorm_toLp]
  have := eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 2) two_ne_zero
    h.aestronglyMeasurable
  simpa using this

lemma enorm_sq' {α : Type*} [MeasurableSpace α] {μ : Measure α} (u : Lp ℂ 2 μ) :
    ‖u‖ₑ^2 = ∫⁻ x, ‖u x‖ₑ^2 ∂μ := by
  rw [← enorm_sq (Lp.memLp u), Lp.toLp_coeFn]

lemma memLp_of_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hm : AEStronglyMeasurable f μ) (h : ∫⁻ x, ‖f x‖ₑ^2 ∂μ ≠ ⊤) : MemLp f 2 μ := by
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hm]
  simpa using lt_top_iff_ne_top.mpr h

/-- The line is the union of the shifted unit intervals. -/
lemma tile {φ : ℝ → ℝ≥0∞} : ∫⁻ x, φ x = ∑' k : ℤ, ∫⁻ x, φ (x + k) ∂J := by
  rw [← setLIntegral_univ, ← iUnion_Ioc_intCast ℝ, lintegral_iUnion (fun _ => measurableSet_Ioc)
    (pairwise_disjoint_Ioc_intCast ℝ)]
  congr 1; funext k
  rw [J_Ioc, ← (measurePreserving_add_right volume (k:ℝ)).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addRight _)]
  congr 2; simp

lemma ac_add (a : ℝ) : QuasiMeasurePreserving (fun x : ℝ => x + a) J volume :=
  (measurePreserving_add_right volume a).quasiMeasurePreserving.mono_left
    Measure.absolutelyContinuous_restrict

lemma term_meas {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume) (k : ℤ) :
    AEStronglyMeasurable (term f k) Q := by
  rw [Q_prod]
  exact (hf.comp_quasiMeasurePreserving ((ac_add k).comp Measure.quasiMeasurePreserving_fst)).mul
    ((w_cont _).comp continuous_snd).aestronglyMeasurable

/-- `‖u_k‖² = ∫_k^{k+1} |f|²`. -/
lemma term_sq {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume) (k : ℤ) :
    ∫⁻ p, ‖term f k p‖ₑ^2 ∂Q = ∫⁻ x, ‖f (x + k)‖ₑ^2 ∂J := by
  have m := (term_meas hf k).eNorm.pow_const 2
  rw [Q_prod] at m ⊢
  rw [lintegral_prod _ m]
  simp [term, eNorm_mul, w_enorm]

lemma term_memLp {f : ℝ → ℂ} (hf : MemLp f 2 volume) (k : ℤ) : MemLp (term f k) 2 Q := by
  refine memLp_of_lintegral (term_meas hf.aestronglyMeasurable k) (ne_top_of_le_ne_top ?_
    ((term_sq hf.aestronglyMeasurable k).le.trans (le_tsum (fun k : ℤ => ∫⁻ x, ‖f (x + k)‖ₑ^2 ∂J) k)))
  rw [← tile (φ := fun x => ‖f x‖ₑ^2), ← enorm_sq hf]
  exact ENNReal.pow_ne_top eNorm_ne_top

lemma term_congr {f g : ℝ → ℂ} (h : f =ᵐ[volume] g) (k : ℤ) : term f k =ᵐ[Q] term g k := by
  rw [Q_prod]
  filter_upwards [((ac_add k).comp Measure.quasiMeasurePreserving_fst).ae h] with p hp
  exact congrArg (· * w (-k) p.2) hp

/-- The term as a linear map between the spaces `L²`. -/
def U (k : ℤ) : L2 →ₗ[ℂ] Lp ℂ 2 Q where
  toFun u := (term_memLp (Lp.memLp u) k).toLp _
  map_add' u v := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    refine (term_congr (Lp.coeFn_add u v) k).trans (Eventually.of_forall fun p => ?_)
    simp [term, add_mul]
  map_smul' c u := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    refine (term_congr (Lp.coeFn_smul c u) k).trans (Eventually.of_forall fun p => ?_)
    simp [term, mul_assoc]

lemma U_toLp {f : ℝ → ℂ} (hf : MemLp f 2 volume) (k : ℤ) :
    U k (hf.toLp f) = (term_memLp hf k).toLp _ :=
  MemLp.toLp_congr (term_memLp (Lp.memLp _) k) (term_memLp hf k) (term_congr hf.coeFn_toLp k)

/-- The integral of a wave over one period. -/
lemma w_integral (m : ℤ) : (∫ x, w m x ∂J) = if m = 0 then 1 else 0 := by
  rw [J_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  split_ifs with h
  · subst h; simp [w_zero]
  · have := wave_integral 0 1 m (by exact_mod_cast h)
    rw [show Complex.exp (2 * π * I * (1:ℝ) * (m:ℝ)) = 1 by
      rw [Complex.exp_eq_one_iff]; exact ⟨m, by push_cast; ring⟩] at this
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, sub_self,
      Complex.ofReal_intCast] at this
    exact (mul_eq_zero.mp this).resolve_right (by simp [h, Real.pi_ne_zero])

lemma ae_Q {P : ℝ × ℝ → Prop} (h : ∀ x ∈ Ioc (0:ℝ) 1, ∀ ξ ∈ Ioc (0:ℝ) 1, P (x, ξ)) :
    ∀ᵐ p ∂Q, P p := by
  rw [Q_prod, J_Ioc, Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
  exact h p.1 hp.1 p.2 hp.2

/-- Step 1: the terms are perpendicular, by integration over `ξ` first. -/
lemma U_perp (u : L2) {k l : ℤ} (h : k ≠ l) : inner ℂ (U k u) (U l u) = 0 := by
  have a := term_memLp (Lp.memLp u) k
  have b := term_memLp (Lp.memLp u) l
  have e : inner ℂ (U k u) (U l u) = ∫ p, term u l p * conj (term u k p) ∂Q := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [a.coeFn_toLp, b.coeFn_toLp] with p h1 h2
    rw [show U k u p = _ from h1, show U l u p = _ from h2, RCLike.inner_apply]
  have i : Integrable (fun p => term u l p * conj (term u k p)) Q := b.integrable_mul a.star
  rw [e]
  rw [Q_prod] at i ⊢
  rw [integral_prod _ i]
  have z (x : ℝ) : (∫ ξ, term u l (x, ξ) * conj (term u k (x, ξ)) ∂J) = 0 := by
    have : (fun ξ => term u l (x, ξ) * conj (term u k (x, ξ))) =
        fun ξ => (u (x + l) * conj (u (x + k))) * w (-l + k) ξ := by
      funext ξ
      rw [w_add, ← neg_neg k, ← w_conj (-k), neg_neg]; simp only [term, map_mul]; ring
    rw [this, integral_const_mul, w_integral, ite_eq_right (by omega), mul_zero]
  simp [z]

/-- The sizes of the terms add up to the size of the function. -/
lemma U_sizes (u : L2) : HasSum (fun k => ‖U k u‖^2) (‖u‖^2) := by
  have e (k : ℤ) : ‖U k u‖ₑ^2 = ∫⁻ x, ‖u (x + k)‖ₑ^2 ∂J := by
    rw [← term_sq (Lp.aestronglyMeasurable u)]; exact enorm_sq (term_memLp (Lp.memLp u) k)
  have t : ∑' k : ℤ, ENNReal.ofReal (‖U k u‖^2) = ENNReal.ofReal (‖u‖^2) := by
    simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, e]
    rw [enorm_sq', tile (φ := fun x => ‖u x‖ₑ^2)]
  have s : Summable fun k => ‖U k u‖^2 := by
    have := ENNReal.summable_toReal (f := fun k : ℤ => ENNReal.ofReal (‖U k u‖^2)) (by rw [t]; simp)
    refine this.congr fun k => ?_
    rw [ENNReal.toReal_ofReal (by positivity)]
  rw [s.hasSum_iff]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) s] at t
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ => by positivity) (by positivity)).mp t

/-- As the space is complete, the series converges in every order. -/
lemma U_summable (u : L2) : Summable fun k => U k u := by
  have o : OrthogonalFamily ℂ (fun k : ℤ => (ℂ ∙ U k u)) (fun k => (ℂ ∙ U k u).subtypeₗᵢ) := by
    refine OrthogonalFamily.of_pairwise fun k l h => ?_
    rw [Function.onFun, Submodule.isOrtho_span]
    rintro _ rfl _ rfl
    exact U_perp u h
  exact (o.summable_iff_norm_sq_summable
    fun k => (⟨U k u, Submodule.mem_span_singleton_self _⟩ : (ℂ ∙ U k u))).mpr (U_sizes u).summable

lemma U_norm (u : L2) : ‖∑' k, U k u‖ = ‖u‖ := by
  have h := (U_summable u).hasSum
  set s := ∑' k, U k u
  have c (k : ℤ) : inner ℂ (U k u) s = ((‖U k u‖^2 : ℝ) : ℂ) := by
    have h1 := h.mapL (innerSL ℂ (U k u))
    refine h1.unique ((hasSum_ite_eq k _).congr_fun fun l => ?_)
    simp only [innerSL_apply_apply]
    split_ifs with e
    · subst e; rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    · exact U_perp u (Ne.symm e)
  have h2 := h.mapL (innerSL ℂ s)
  simp only [innerSL_apply_apply] at h2
  have h3 := (Complex.hasSum_ofReal.mpr (U_sizes u))
  have h4 : inner ℂ s s = ((‖u‖^2 : ℝ) : ℂ) := by
    refine h2.unique (h3.congr_fun fun k => ?_)
    rw [← inner_conj_symm, c, Complex.conj_ofReal]
  rw [inner_self_eq_norm_sq_to_K] at h4
  have h5 : ‖s‖^2 = ‖u‖^2 := Complex.ofReal_injective (by rw [← h4]; push_cast; rfl)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h5

/-- The transform as a linear isometry. -/
def Zi : L2 →ₗᵢ[ℂ] Lp ℂ 2 Q where
  toFun u := ∑' k, U k u
  map_add' u v := by simp only [map_add]; exact (U_summable u).tsum_add (U_summable v)
  map_smul' c u := by simp only [map_smul]; exact (U_summable u).tsum_const_smul c
  norm_map' := U_norm

/-! ### Step 2: every function is reached -/

lemma memJ (m : ℤ) : MemLp (w m) 2 J :=
  MemLp.of_bound (w_cont m).aestronglyMeasurable 1 (Eventually.of_forall fun x => (w_norm m x).le)

lemma memJ_line {φ : ℝ → ℂ} (h : MemLp φ 2 J) : MemLp ((Ioc (0:ℝ) 1).indicator φ) 2 volume := by
  rw [J_Ioc] at h
  exact (memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).mpr h

/-- The waves are an orthonormal basis of `L²([0,1])`. -/
def basis : HilbertBasis ℤ ℂ (Lp ℂ 2 J) :=
  HilbertBasis.mk (v := fun m : ℤ => (memJ (-m)).toLp _) (by
    rw [orthonormal_iff_ite]
    intro k l
    rw [L2.inner_def]
    trans ∫ x, w (-l + k) x ∂J
    · apply integral_congr_ae
      filter_upwards [(memJ (-k)).coeFn_toLp, (memJ (-l)).coeFn_toLp] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, w_conj, neg_neg, w_add]
    · rw [w_integral]; congr 1; exact propext ⟨fun h => by omega, fun h => by omega⟩) (by
    rw [top_le_iff, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro u hu
    have u2 := Lp.memLp u
    have h := interval_total (memJ_line u2) 0 fun m => by
      have p : inner ℂ ((memJ m).toLp _) u = 0 :=
        (Submodule.mem_orthogonal _ _).mp hu _ (Submodule.subset_span ⟨-m, by simp⟩)
      rw [L2.inner_def] at p
      rw [Int.cast_zero, zero_add, intervalIntegral.integral_of_le zero_le_one, ← p, ← J_Ioc]
      apply integral_congr_ae
      have mem : ∀ᵐ x ∂J, x ∈ Ioc (0:ℝ) 1 := by rw [J_Ioc]; exact ae_restrict_mem measurableSet_Ioc
      filter_upwards [(memJ m).coeFn_toLp, mem] with x h1 h2
      rw [h1, RCLike.inner_apply, w_conj, indicator_of_mem h2]; rfl
    apply Lp.ext
    refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 J).symm
    have : ∀ᵐ x ∂J, x ∈ Ioc (0:ℝ) 1 → u x = 0 := by
      refine ae_restrict_of_ae ?_
      filter_upwards [h] with x hx hm
      rw [← hx (by simpa using hm), indicator_of_mem hm]
    have mem : ∀ᵐ x ∂J, x ∈ Ioc (0:ℝ) 1 := by rw [J_Ioc]; exact ae_restrict_mem measurableSet_Ioc
    filter_upwards [this, mem] with x h1 h2 using h1 h2)

lemma basis_ae (k : ℤ) : ⇑(basis k) =ᵐ[J] w (-k) := by
  rw [basis, HilbertBasis.coe_mk]; exact (memJ (-k)).coeFn_toLp

/-- The coefficients `∫_0^1 φ(ξ) e^{2πikξ} dξ`. -/
def co (φ : ℝ → ℂ) (k : ℤ) : ℂ := ∫ ξ, φ ξ * w k ξ ∂J

lemma basis_inner {φ : ℝ → ℂ} (h : MemLp φ 2 J) (k : ℤ) : inner ℂ (basis k) (h.toLp φ) = co φ k := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [basis_ae k, h.coeFn_toLp] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, w_conj, neg_neg]

lemma toLp_partial {φ : ℝ → ℂ} (h : MemLp φ 2 J) (c : ℤ → ℂ) (s : Finset ℤ) :
    ∃ m : MemLp (fun ξ => φ ξ - ∑ k ∈ s, c k * w (-k) ξ) 2 J,
      m.toLp _ = h.toLp φ - ∑ k ∈ s, c k • basis k := by
  have m : MemLp (fun ξ => φ ξ - ∑ k ∈ s, c k * w (-k) ξ) 2 J :=
    h.sub (memLp_finsetSum _ fun k _ => (memJ (-k)).const_mul (c k))
  refine ⟨m, ?_⟩
  apply Lp.ext
  have hs : ⇑(∑ k ∈ s, c k • basis k) =ᵐ[J] fun ξ => ∑ k ∈ s, c k * w (-k) ξ := by
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    have : ∀ᵐ ξ ∂J, ∀ k : ℤ, (c k • basis k : Lp ℂ 2 J) ξ = c k * w (-k) ξ := by
      rw [ae_all_iff]; intro k
      filter_upwards [Lp.coeFn_smul (c k) (basis k), basis_ae k] with ξ h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    filter_upwards [this] with ξ h
    simp only [Finset.sum_apply, h]
  filter_upwards [m.coeFn_toLp, Lp.coeFn_sub (h.toLp φ) (∑ k ∈ s, c k • basis k), h.coeFn_toLp, hs]
    with ξ h1 h2 h3 h4
  rw [h1, h2, Pi.sub_apply, h3, h4]

/-- The sums of the Fourier series of one function converge, and the errors are bounded. -/
lemma one_series {φ : ℝ → ℂ} (h : MemLp φ 2 J) :
    Tendsto (fun s : Finset ℤ => ∫⁻ ξ, ‖φ ξ - ∑ k ∈ s, co φ k * w (-k) ξ‖ₑ^2 ∂J) atTop (𝓝 0) ∧
    (∀ s : Finset ℤ, ∫⁻ ξ, ‖φ ξ - ∑ k ∈ s, co φ k * w (-k) ξ‖ₑ^2 ∂J ≤ ∫⁻ ξ, ‖φ ξ‖ₑ^2 ∂J) ∧
    ∑' k, ‖co φ k‖ₑ^2 = ∫⁻ ξ, ‖φ ξ‖ₑ^2 ∂J := by
  have e (s : Finset ℤ) : ∫⁻ ξ, ‖φ ξ - ∑ k ∈ s, co φ k * w (-k) ξ‖ₑ^2 ∂J =
      ‖h.toLp φ - ∑ k ∈ s, co φ k • basis k‖ₑ^2 := by
    obtain ⟨m, hm⟩ := toLp_partial h (co φ) s
    rw [← enorm_sq m, hm]
  have r (k : ℤ) : basis.repr (h.toLp φ) k = co φ k := by
    rw [HilbertBasis.repr_apply_apply, basis_inner]
  simp only [e]
  refine ⟨?_, fun s => ?_, ?_⟩
  · have t := basis.hasSum_repr (h.toLp φ)
    simp only [r] at t
    have t1 : Tendsto (fun s => h.toLp φ - ∑ k ∈ s, co φ k • basis k) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := h.toLp φ)).sub t
    have t2 := (ENNReal.continuous_pow 2).continuousAt.tendsto.comp t1.eNorm
    simp only [eNorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at t2
    exact t2
  · rw [← enorm_sq h]
    gcongr
    rw [eNorm_le_iff_norm_le]
    have p : inner ℂ (∑ k ∈ s, co φ k • basis k) (h.toLp φ - ∑ k ∈ s, co φ k • basis k) = 0 := by
      rw [sum_inner]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [inner_smul_left, inner_sub_right, basis_inner, basis.orthonormal.inner_right_sum _ hk,
        sub_self, mul_zero]
    have q := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ p
    rw [add_sub_cancel] at q
    exact le_of_sq_le_sq (by nlinarith [norm_nonneg (∑ k ∈ s, co φ k • basis k)]) (norm_nonneg _)
  · have t := (HilbertSpaces.Orthonormal.bases basis.orthonormal).2.mp
      (top_le_iff.mp basis.dense_span.ge) (h.toLp φ)
    simp only [basis_inner h] at t
    have su : Summable fun k => ‖co φ k‖^2 := by
      simpa only [basis_inner h] using basis.orthonormal.inner_products_summable (h.toLp φ)
    rw [← enorm_sq h, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← t,
      ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) su]
    congr 1; funext k
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-- Convergence of the series in terms of integrals. -/
lemma hasSum_iff {f : ℝ → ℂ} (hf : MemLp f 2 volume) (H : Lp ℂ 2 Q) :
    HasSum (fun k => (term_memLp hf k).toLp (term f k)) H ↔
      Tendsto (fun s : Finset ℤ => ∫⁻ p, ‖H p - ∑ k ∈ s, term f k p‖ₑ^2 ∂Q) atTop (𝓝 0) := by
  have e (s : Finset ℤ) : ∫⁻ p, ‖H p - ∑ k ∈ s, term f k p‖ₑ^2 ∂Q =
      ‖H - ∑ k ∈ s, (term_memLp hf k).toLp (term f k)‖ₑ^2 := by
    rw [enorm_sq']
    apply lintegral_congr_ae
    have h : ∀ᵐ p ∂Q, ∀ k, (term_memLp hf k).toLp (term f k) p = term f k p := by
      rw [ae_all_iff]; exact fun k => (term_memLp hf k).coeFn_toLp
    filter_upwards [Lp.coeFn_sub H (∑ k ∈ s, (term_memLp hf k).toLp (term f k)),
      Lp.coeFn_finsetSum s (fun k => (term_memLp hf k).toLp (term f k)), h] with p h1 h2 h3
    rw [h1, Pi.sub_apply, h2, Finset.sum_apply]
    simp only [h3]
  simp only [e]
  rw [HasSum, tendsto_iff_norm_sub_tendsto_zero]
  constructor
  · intro h
    have h1 := (ENNReal.tendsto_ofReal h)
    simp only [ofReal_norm, ENNReal.ofReal_zero] at h1
    have h2 := (ENNReal.continuous_pow 2).continuousAt.tendsto.comp h1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h2
    refine h2.congr fun s => ?_
    simp only [Function.comp_apply]
    rw [← eNorm_neg, neg_sub]
  · intro h
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    have h2 := (Real.continuous_sqrt.tendsto _).comp h1
    simp only [ENNReal.toReal_zero, Real.sqrt_zero] at h2
    refine h2.congr fun s => ?_
    simp only [Function.comp_apply, ENNReal.toReal_pow, toReal_eNorm]
    rw [Real.sqrt_sq (norm_nonneg _), norm_sub_rev]

lemma Zi_hasSum {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    HasSum (fun k => (term_memLp hf k).toLp (term f k)) (Zi (hf.toLp f)) := by
  exact (U_summable (hf.toLp f)).hasSum.congr_fun fun k => (U_toLp hf k).symm

/-- The function with the given Fourier coefficients on each piece. -/
def glue (F : ℝ × ℝ → ℂ) (y : ℝ) : ℂ := co (fun ξ => F (Int.fract y, ξ)) ⌊y⌋

lemma glue_add (F : ℝ × ℝ → ℂ) {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (k : ℤ) :
    glue F (x + k) = co (fun ξ => F (x, ξ)) k := by
  rw [glue, Int.fract_add_intCast, Int.floor_add_intCast, Int.floor_eq_zero_iff.mpr hx, zero_add,
    Int.fract_eq_self.mpr hx]

lemma ae_Ico : ∀ᵐ x ∂J, x ∈ Ico (0:ℝ) 1 := by
  rw [J, ← Measure.restrict_congr_set Ico_ae_eq_Icc]; exact ae_restrict_mem measurableSet_Ico

lemma co_meas {F : ℝ × ℝ → ℂ} (hF : StronglyMeasurable F) (k : ℤ) :
    Measurable fun x => co (fun ξ => F (x, ξ)) k :=
  (StronglyMeasurable.integral_prod_right' (f := fun p : ℝ × ℝ => F p * w k p.2)
    (hF.mul ((w_cont k).comp continuous_snd).stronglyMeasurable)).measurable

lemma glue_meas {F : ℝ × ℝ → ℂ} (hF : StronglyMeasurable F) : Measurable (glue F) := by
  let c : ℝ × ℤ → ℂ := fun p => co (fun ξ => F (p.1, ξ)) p.2
  have h : Measurable c := measurable_from_prod_countable_left (f := c) fun k => co_meas hF k
  have e : glue F = fun y => c (Int.fract y, ⌊y⌋) := funext fun y => by rw [glue]
  rw [e]
  exact h.comp (measurable_fract.prodMk Int.measurable_floor)

lemma fin_sq (F : Lp ℂ 2 Q) : ∫⁻ x, ∫⁻ ξ, ‖F (x, ξ)‖ₑ^2 ∂J ∂J ≠ ⊤ := by
  have m2 : Measurable fun p => ‖F p‖ₑ^2 := (Lp.stronglyMeasurable F).eNorm.pow_const 2
  rw [← lint_Q m2.aemeasurable, ← enorm_sq']
  exact ENNReal.pow_ne_top eNorm_ne_top

/-- For almost all `x` the function `F(x,·)` is square integrable. -/
lemma sections (F : Lp ℂ 2 Q) : ∀ᵐ x ∂J, MemLp (fun ξ => F (x, ξ)) 2 J := by
  have hF : StronglyMeasurable F := Lp.stronglyMeasurable F
  have m2 : Measurable fun p => ‖F p‖ₑ^2 := hF.eNorm.pow_const 2
  filter_upwards [ae_lt_top m2.lintegral_prod_right' (fin_sq F)] with x hx
  exact memLp_of_lintegral (hF.comp_measurable measurable_prodMk_left).aestronglyMeasurable hx.ne

lemma glue2 (F : Lp ℂ 2 Q) : MemLp (glue F) 2 volume := by
  have hF : StronglyMeasurable F := Lp.stronglyMeasurable F
  refine memLp_of_lintegral (glue_meas hF).aestronglyMeasurable ?_
  have e : ∫⁻ y, ‖glue F y‖ₑ^2 = ∫⁻ x, ∫⁻ ξ, ‖F (x, ξ)‖ₑ^2 ∂J ∂J := by
    rw [tile (φ := fun y => ‖glue F y‖ₑ^2), ← lintegral_tsum fun k => by
      exact (((glue_meas hF).comp (measurable_add_const _)).eNorm.pow_const 2).aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [sections F, ae_Ico] with x h1 h2
    simp only [glue_add _ h2]
    exact (one_series h1).2.2
  rw [e]; exact fin_sq F

/-- Step 2: `Z` is onto. The preimage is given by the Fourier coefficients. -/
lemma onto_glue (F : Lp ℂ 2 Q) : Zi ((glue2 F).toLp _) = F := by
  have hF : StronglyMeasurable F := Lp.stronglyMeasurable F
  have sec := sections F
  have g2 := glue2 F
  have fin := fin_sq F
  refine (Zi_hasSum g2).unique ((hasSum_iff g2 F).mpr ?_)
  have e (s : Finset ℤ) : ∫⁻ p, ‖F p - ∑ k ∈ s, term (glue F) k p‖ₑ^2 ∂Q =
      ∫⁻ x, ∫⁻ ξ, ‖F (x, ξ) - ∑ k ∈ s, co (fun ξ => F (x, ξ)) k * w (-k) ξ‖ₑ^2 ∂J ∂J := by
    have m : AEStronglyMeasurable (fun p => F p - ∑ k ∈ s, term (glue F) k p) Q :=
      hF.aestronglyMeasurable.sub (Finset.aestronglyMeasurable_fun_sum _
        fun k _ => term_meas g2.aestronglyMeasurable k)
    rw [lint_Q (m.eNorm.pow_const 2)]
    apply lintegral_congr_ae
    filter_upwards [ae_Ico] with x h2
    simp only [term, glue_add _ h2]
  simp only [e]
  rw [← lintegral_zero (α := ℝ) (μ := J)]
  refine tendsto_lintegral_filter_of_dominated_convergence (fun x => ∫⁻ ξ, ‖F (x, ξ)‖ₑ^2 ∂J)
    (Eventually.of_forall fun s => ?_) (Eventually.of_forall fun s => ?_) fin ?_
  · refine Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ =>
      ‖F p - ∑ k ∈ s, co (fun ξ => F (p.1, ξ)) k * w (-k) p.2‖ₑ^2) ?_
    refine (hF.measurable.sub (Finset.measurable_fun_sum _ fun k _ => ?_)).eNorm.pow_const 2
    exact ((co_meas hF k).comp measurable_fst).mul ((w_cont _).measurable.comp measurable_snd)
  · filter_upwards [sec] with x h using (one_series h).2.1 s
  · filter_upwards [sec] with x h using (one_series h).1

/-- The Zak transform `Z : L²(ℝ) → L²(Q)`. -/
def Z : L2 ≃ₗᵢ[ℂ] Lp ℂ 2 Q := LinearIsometryEquiv.ofSurjective Zi fun F => ⟨_, onto_glue F⟩

lemma Z_hasSum {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    HasSum (fun k => (term_memLp hf k).toLp (term f k)) (Z (hf.toLp f)) := Zi_hasSum hf

/-- For almost all `x` the values `f(x+k)` are the Fourier coefficients of `Zf(x,·)`. -/
lemma values {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    ∀ᵐ x ∂J, ∀ k : ℤ, co (fun ξ => Z (hf.toLp f) (x, ξ)) k = f (x + k) := by
  have e : (glue2 (Z (hf.toLp f))).toLp _ = hf.toLp f :=
    Z.injective (onto_glue (Z (hf.toLp f)))
  have ae : glue (Z (hf.toLp f)) =ᵐ[volume] f :=
    ((glue2 _).coeFn_toLp.symm.trans (by rw [e])).trans hf.coeFn_toLp
  rw [ae_all_iff]
  intro k
  filter_upwards [(ac_add k).ae ae, ae_Ico] with x h1 h2
  rw [← glue_add _ h2, h1]

end
end Arche.Lessons.Wavelets.ZakIsometry
