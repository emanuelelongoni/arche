import Arche.Lessons.Wavelets.Frames
import Arche.Lessons.Wavelets.ZakWaves

/-! Reading a window from its Zak transform: `ana.wavelets.zak-frames.proof`. Step 1 is in
`ZakWaves.lean`. -/

open MeasureTheory Filter Real Set
open scoped Real Topology ComplexConjugate ENNReal

namespace Arche.Lessons.Wavelets.ZakFrames

noncomputable section
open Complex (I)
open Arche.Lessons.Wavelets.Derivative Arche.Lessons.Wavelets.BalianLowBox
open Arche.Lessons.Wavelets.ZakIsometry Arche.Lessons.Wavelets.Zak
open Arche.Lessons.Wavelets.ZakWaves Arche.Lessons.Wavelets.Frames

variable {g : ℝ → ℂ} (hg : MemLp g 2 volume)

/-- The function `G = Zg`. -/
abbrev G : Lp ℂ 2 Q := Z (hg.toLp g)

lemma G_meas : Measurable (G hg) := (Lp.stronglyMeasurable _).measurable

/-- The product `H = Zf · conj G`. -/
def H (f : L2) (r : ℝ × ℝ) : ℂ := Z f r * conj (G hg r)

lemma H_int (f : L2) : Integrable (H hg f) Q :=
  (Lp.memLp (Z f)).integrable_mul (Lp.memLp (G hg)).star

/-- Equation (1): the inner products are the coefficients of `H`. -/
lemma coefficient (f : L2) (q : ℤ × ℤ) :
    inner ℂ (vec hg q) f = ∫ r, H hg f r * conj (E q r) ∂Q := by
  rw [← Z.inner_map_map, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [waves_Q hg q] with r h
  rw [h, RCLike.inner_apply, map_mul, H]; ring

lemma coefficient_basis (f : L2) (h : MemLp (H hg f) 2 Q) (q : ℤ × ℤ) :
    inner ℂ (vec hg q) f = inner ℂ (waveBasis q) (h.toLp _) := by
  rw [coefficient, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [waveBasis_ae q, h.coeFn_toLp] with r h1 h2
  rw [h1, h2, RCLike.inner_apply]

lemma real_sq {u : ℝ × ℝ → ℂ} (h : MemLp u 2 Q) : ‖h.toLp u‖^2 = ∫ r, ‖u r‖^2 ∂Q := by
  have e := enorm_sq h
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => by positivity)
    (show AEStronglyMeasurable (fun r => ‖u r‖^2) Q from h.aestronglyMeasurable.norm.pow 2)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [← e]; simp

/-- Step 2, part (a). -/
lemma energy (f : L2) (h : MemLp (H hg f) 2 Q) :
    HasSum (fun q => ‖inner ℂ (vec hg q) f‖^2) (∫ r, ‖Z f r‖^2 * ‖G hg r‖^2 ∂Q) := by
  have t := (HilbertSpaces.Orthonormal.bases waveBasis.orthonormal).2.mp
    (top_le_iff.mp waveBasis.dense_span.ge) (h.toLp _)
  have s := (waveBasis.orthonormal.inner_products_summable (h.toLp _)).hasSum
  rw [t, real_sq] at s
  simp only [← coefficient_basis] at s
  convert s using 3 with r
  rw [H, norm_mul, RCLike.norm_conj, mul_pow]

lemma H_mem {B : ℝ} (hB : ∀ᵐ r ∂Q, ‖G hg r‖^2 ≤ B) (f : L2) : MemLp (H hg f) 2 Q := by
  refine (Lp.memLp (Z f)).of_le_mul (c := √B) (H_int hg f).aestronglyMeasurable ?_
  filter_upwards [hB] with r h
  rw [H, norm_mul, RCLike.norm_conj, mul_comm]
  gcongr
  exact Real.le_sqrt_of_sq_le h

lemma norm_int (f : L2) : ∫ r, ‖Z f r‖^2 ∂Q = ‖f‖^2 := by
  rw [← Z.norm_map f, ← Lp.toLp_coeFn (Z f) (Lp.memLp _), real_sq, Lp.toLp_coeFn]

lemma sq_int' (u : Lp ℂ 2 Q) : Integrable (fun r => ‖u r‖^2) Q :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)

/-- Step 2: the bounds of `|G|²` give the bounds of a frame. -/
lemma frame_of {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (h : ∀ᵐ r ∂Q, A ≤ ‖G hg r‖^2 ∧ ‖G hg r‖^2 ≤ B) : IsFrame ℂ (vec hg) A B := by
  have m := H_mem hg (h.mono fun _ h => h.2)
  have i (f : L2) : Integrable (fun r => ‖Z f r‖^2 * ‖G hg r‖^2) Q := by
    refine ((memLp_two_iff_integrable_sq_norm (m f).aestronglyMeasurable).mp (m f)).congr
      (Eventually.of_forall fun r => ?_)
    simp only [H, norm_mul, RCLike.norm_conj, mul_pow]
  refine ⟨hA, hAB, fun f => (energy hg f (m f)).summable, fun f => ?_, fun f => ?_⟩
  · rw [(energy hg f (m f)).tsum_eq, ← norm_int, ← integral_const_mul]
    refine integral_mono_ae ((sq_int' _).const_mul _) (i f) ?_
    filter_upwards [h] with r hr
    nlinarith [sq_nonneg ‖Z f r‖]
  · rw [(energy hg f (m f)).tsum_eq, ← norm_int, ← integral_const_mul]
    refine integral_mono_ae (i f) ((sq_int' _).const_mul _) ?_
    filter_upwards [h] with r hr
    nlinarith [sq_nonneg ‖Z f r‖]

/-- The function that is one on `P` and zero elsewhere. -/
lemma one_mem {P : Set (ℝ × ℝ)} (hP : MeasurableSet P) :
    MemLp (P.indicator fun _ => (1:ℂ)) 2 Q :=
  memLp_indicator_const 2 hP.nullMeasurableSet 1 (Or.inr (measure_ne_top _ _))

/-- The `f` for which `Zf` is one on `P` and zero elsewhere. -/
def pre {P : Set (ℝ × ℝ)} (hP : MeasurableSet P) : L2 := Z.symm ((one_mem hP).toLp _)

lemma pre_ae {P : Set (ℝ × ℝ)} (hP : MeasurableSet P) :
    Z (pre hP) =ᵐ[Q] P.indicator fun _ => (1:ℂ) := by
  rw [pre, LinearIsometryEquiv.apply_symm_apply]; exact (one_mem hP).coeFn_toLp

lemma pre_norm {P : Set (ℝ × ℝ)} (hP : MeasurableSet P) : ‖pre hP‖^2 = Q.real P := by
  rw [← norm_int, integral_congr_ae (g := P.indicator fun _ => (1:ℝ)), integral_indicator hP]
  · simp
  · filter_upwards [pre_ae hP] with r h
    rw [h]; by_cases hr : r ∈ P <;> simp [hr]

/-- For a set on which `G` is bounded, (a) gives the integral of `|G|²` over it. -/
lemma pre_energy {P : Set (ℝ × ℝ)} (hP : MeasurableSet P) {M : ℝ} (hM : ∀ r ∈ P, ‖G hg r‖ ≤ M) :
    HasSum (fun q => ‖inner ℂ (vec hg q) (pre hP)‖^2) (∫ r in P, ‖G hg r‖^2 ∂Q) := by
  have m : MemLp (H hg (pre hP)) 2 Q := by
    refine MemLp.of_bound (H_int hg _).aestronglyMeasurable (max M 0) ?_
    filter_upwards [pre_ae hP] with r h
    rw [H, h, norm_mul, RCLike.norm_conj]
    by_cases hr : r ∈ P
    · simpa [hr] using Or.inl (hM r hr)
    · simp [hr]
  convert energy hg _ m using 1
  rw [← integral_indicator hP]
  apply integral_congr_ae
  filter_upwards [pre_ae hP] with r h
  rw [h]; by_cases hr : r ∈ P <;> simp [hr]

/-- A positive function whose integral over `P` is not positive: `P` has measure zero. -/
lemma null {P : Set (ℝ × ℝ)} (hP : MeasurableSet P) {φ : ℝ × ℝ → ℝ} (i : IntegrableOn φ P Q)
    (pos : ∀ r ∈ P, 0 < φ r) (h : ∫ r in P, φ r ∂Q ≤ 0) : Q P = 0 := by
  have nn : 0 ≤ᵐ[Q.restrict P] φ := by
    filter_upwards [ae_restrict_mem hP] with r hr using (pos r hr).le
  have z := (setIntegral_eq_zero_iff_of_nonneg_ae nn i).mp (le_antisymm h (integral_nonneg_of_ae nn))
  have f : ∀ᵐ r ∂(Q.restrict P), False := by
    filter_upwards [z, ae_restrict_mem hP] with r h1 h2
    exact (pos r h2).ne' h1
  rw [eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at f
  exact f

/-- Step 2: the bounds of a frame give the bounds of `|G|²`. -/
lemma bounds_of {A B : ℝ} (h : IsFrame ℂ (vec hg) A B) :
    ∀ᵐ r ∂Q, A ≤ ‖G hg r‖^2 ∧ ‖G hg r‖^2 ≤ B := by
  have nm : Measurable fun r => ‖G hg r‖ := (G_meas hg).norm
  have i2 := sq_int' (G hg)
  have c (P : Set (ℝ × ℝ)) (x : ℝ) : ∫ _ in P, x ∂Q = x * Q.real P := by simp [mul_comm]
  have up (M : ℕ) : Q ({r | ‖G hg r‖ ≤ M} ∩ {r | B < ‖G hg r‖^2}) = 0 := by
    have hP : MeasurableSet ({r | ‖G hg r‖ ≤ M} ∩ {r | B < ‖G hg r‖^2}) :=
      (measurableSet_le nm measurable_const).inter (measurableSet_lt measurable_const (nm.pow_const 2))
    refine null hP (φ := fun r => ‖G hg r‖^2 - B) (i2.sub (integrable_const _)).integrableOn
      (fun r hr => sub_pos.mpr hr.2) ?_
    rw [integral_sub i2.integrableOn (integrable_const _), c, sub_nonpos, ← pre_norm hP,
      ← (pre_energy hg hP fun r hr => hr.1).tsum_eq]
    exact h.upper _
  have low : Q {r | ‖G hg r‖^2 < A} = 0 := by
    have hP : MeasurableSet {r | ‖G hg r‖^2 < A} := measurableSet_lt (nm.pow_const 2) measurable_const
    refine null hP (φ := fun r => A - ‖G hg r‖^2) ((integrable_const _).sub i2).integrableOn
      (fun r hr => sub_pos.mpr hr) ?_
    rw [integral_sub (integrable_const _) i2.integrableOn, c, sub_nonpos, ← pre_norm hP,
      ← (pre_energy hg hP (M := √A) fun r hr => Real.le_sqrt_of_sq_le (le_of_lt hr)).tsum_eq]
    exact h.lower _
  have l : ∀ᵐ r ∂Q, ¬ ‖G hg r‖^2 < A := measure_eq_zero_iff_ae_notMem.mp low
  have u : ∀ᵐ r ∂Q, ∀ M : ℕ, ¬ (‖G hg r‖ ≤ M ∧ B < ‖G hg r‖^2) :=
    ae_all_iff.mpr fun M => measure_eq_zero_iff_ae_notMem.mp (up M)
  filter_upwards [l, u] with r h1 h2
  obtain ⟨M, hM⟩ := exists_nat_ge ‖G hg r‖
  exact ⟨not_lt.mp h1, not_lt.mp fun h => h2 M ⟨hM, h⟩⟩

lemma vec_norm (q : ℤ × ℤ) : ‖vec hg q‖ = ‖G hg‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← norm_int, ← Lp.toLp_coeFn (G hg) (Lp.memLp _),
    real_sq]
  apply integral_congr_ae
  filter_upwards [waves_Q hg q] with r h
  rw [h, norm_mul, E_norm, one_mul]

/-- Step 2, the second claim of (b). -/
lemma basis_iff : (Orthonormal ℂ (vec hg) ∧
      ⊤ ≤ (Submodule.span ℂ (Set.range (vec hg))).topologicalClosure) ↔
    ∀ᵐ r ∂Q, ‖G hg r‖ = 1 := by
  constructor
  · rintro ⟨o, d⟩
    have p := (HilbertSpaces.Orthonormal.bases o).2.mp (top_le_iff.mp d)
    have f : IsFrame ℂ (vec hg) 1 1 := ⟨one_pos, le_rfl, o.inner_products_summable,
      fun x => by rw [p, one_mul], fun x => by rw [p, one_mul]⟩
    filter_upwards [bounds_of hg f] with r h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp
      (le_antisymm h.2 h.1)
  · intro h
    refine tight (frame_of hg one_pos le_rfl (h.mono fun r h => by simp [h])) fun q => ?_
    rw [vec_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Lp.toLp_coeFn (G hg) (Lp.memLp _), real_sq,
      integral_congr_ae (g := fun _ => (1:ℝ)) (h.mono fun r h => by simp [h])]
    simp

/-- Step 3, part (c). -/
lemma dense_iff : ⊤ ≤ (Submodule.span ℂ (Set.range (vec hg))).topologicalClosure ↔
    ∀ᵐ r ∂Q, G hg r ≠ 0 := by
  have perp (f : L2) : (∀ q, inner ℂ (vec hg q) f = 0) ↔ H hg f =ᵐ[Q] 0 := by
    constructor
    · intro h
      exact vanish (H_int hg f) fun q => by rw [← coefficient]; exact h q
    · intro h q
      rw [coefficient, integral_congr_ae (g := 0) (h.mono fun r h => by simp [h])]; simp
  rw [top_le_iff, Submodule.topologicalClosure_eq_top_iff]
  constructor
  · intro h
    have hP : MeasurableSet {r | G hg r = 0} := G_meas hg (measurableSet_singleton 0)
    have o : pre hP ∈ (Submodule.span ℂ (Set.range (vec hg)))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      have p := (perp (pre hP)).mpr (by
        filter_upwards [pre_ae hP] with r h
        rw [H, h]; by_cases hr : G hg r = 0 <;> simp [indicator, hr])
      induction hu using Submodule.span_induction with
      | mem x hx => obtain ⟨q, rfl⟩ := hx; exact p q
      | zero => simp
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
    rw [h, Submodule.mem_bot] at o
    have z := pre_norm hP
    rw [o, norm_zero, zero_pow two_ne_zero] at z
    exact measure_eq_zero_iff_ae_notMem.mp ((measureReal_eq_zero_iff).mp z.symm)
  · intro h
    rw [Submodule.eq_bot_iff]
    intro f hf
    have z := (perp f).mp fun q =>
      (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span (mem_range_self q))
    have : Z f = 0 := by
      apply Lp.ext
      filter_upwards [z, h, Lp.coeFn_zero ℂ 2 Q] with r h1 h2 h3
      rw [h3]
      simpa [H, h2] using h1
    exact (LinearIsometryEquiv.map_eq_zero_iff Z).mp this

/-! ### Step 4 -/

/-- `Z(Sf) = |G|² Zf` for the frame operator `S`. -/
lemma Z_S {A B : ℝ} (h : IsFrame ℂ (vec hg) A B) (f : L2) :
    Z (S h f) =ᵐ[Q] fun r => ((‖G hg r‖^2 : ℝ) : ℂ) * Z f r := by
  have b := (bounds_of hg h).mono fun _ h => h.2
  have m := H_mem hg b
  have mul : MemLp (fun r => ((‖G hg r‖^2 : ℝ) : ℂ) * Z f r) 2 Q := by
    refine (Lp.memLp (Z f)).of_le_mul (c := B) ?_ ?_
    · exact ((Complex.measurable_ofReal.comp ((G_meas hg).norm.pow_const 2)).mul
        (Lp.stronglyMeasurable (Z f)).measurable).aestronglyMeasurable
    · filter_upwards [b] with r hr
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      gcongr
  have e : Z (S h f) = mul.toLp _ := by
    refine ext_inner_left ℂ fun v => ?_
    obtain ⟨u, rfl⟩ := Z.surjective v
    rw [Z.inner_map_map]
    have s1 := (S_sum h f).mapL (innerSL ℂ u)
    simp only [innerSL_apply_apply, inner_smul_right] at s1
    have s2 := waveBasis.hasSum_inner_mul_inner ((m u).toLp _) ((m f).toLp _)
    have eq : inner ℂ u (S h f) = inner ℂ ((m u).toLp _) ((m f).toLp _) := by
      refine s1.unique (s2.congr_fun fun q => ?_)
      rw [← inner_conj_symm u, coefficient_basis hg u (m u), coefficient_basis hg f (m f),
        inner_conj_symm, mul_comm]
    rw [eq, L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(m u).coeFn_toLp, (m f).coeFn_toLp, mul.coeFn_toLp] with r h1 h2 h3
    rw [h1, h2, h3, RCLike.inner_apply, RCLike.inner_apply, H, H, map_mul, Complex.conj_conj,
      ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    ring
  rw [e]; exact mul.coeFn_toLp

lemma inv_mem {A B : ℝ} (h : IsFrame ℂ (vec hg) A B) :
    MemLp (fun r => 1 / conj (G hg r)) 2 Q := by
  refine MemLp.of_bound ?_ (√A)⁻¹ ?_
  · exact (measurable_const.div (Complex.continuous_conj.measurable.comp
      (G_meas hg))).aestronglyMeasurable
  · filter_upwards [bounds_of hg h] with r hr
    rw [norm_div, norm_one, RCLike.norm_conj, one_div]
    exact inv_anti₀ (Real.sqrt_pos.mpr h.pos) (Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hr.1⟩)

lemma G_ne {A B : ℝ} (h : IsFrame ℂ (vec hg) A B) : ∀ᵐ r ∂Q, G hg r ≠ 0 := by
  filter_upwards [bounds_of hg h] with r hr z
  rw [z, norm_zero] at hr
  have := h.pos; have := hr.1; norm_num at this; linarith

/-- The window `t` with the transform `1/conj G` gives the dual frame. -/
lemma dual_window {A B : ℝ} (h : IsFrame ℂ (vec hg) A B) {t : ℝ → ℂ} (ht : MemLp t 2 volume)
    (e : Z (ht.toLp t) =ᵐ[Q] fun r => 1 / conj (G hg r)) (q : ℤ × ℤ) :
    S h (vec ht q) = vec hg q := by
  apply Z.injective
  apply Lp.ext
  filter_upwards [Z_S hg h (vec ht q), waves_Q ht q, waves_Q hg q, e, G_ne hg h] with r h1 h2 h3 h4 h5
  have : conj (G hg r) ≠ 0 := by simpa using h5
  rw [h1, h2, h3, h4, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  field_simp

lemma biorthogonal {A B : ℝ} (h : IsFrame ℂ (vec hg) A B) {t : ℝ → ℂ} (ht : MemLp t 2 volume)
    (e : Z (ht.toLp t) =ᵐ[Q] fun r => 1 / conj (G hg r)) (q q' : ℤ × ℤ) :
    inner ℂ (vec ht q') (vec hg q) = if q = q' then 1 else 0 := by
  rw [← E_orth, ← Z.inner_map_map, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [waves_Q ht q', waves_Q hg q, e, G_ne hg h] with r h2 h3 h4 h5
  rw [h2, h3, h4, RCLike.inner_apply]
  simp only [map_mul, map_div₀, map_one, Complex.conj_conj]
  field_simp

/-- ana.wavelets.zak-frames.proof. Here `G = Zg` on `Q = [0,1]²`, the family is `vec hg (m,n)`, and
the inner product `⟨f,h⟩` of the text is `inner ℂ h f`. -/
theorem zakFrames (g : ℝ → ℂ) (hg : MemLp g 2 volume) :
    (∀ f : L2, MemLp (fun r => Z f r * conj (Z (hg.toLp g) r)) 2 Q →
      HasSum (fun q => ‖inner ℂ (vec hg q) f‖^2) (∫ r, ‖Z f r‖^2 * ‖Z (hg.toLp g) r‖^2 ∂Q)) ∧
    ((∀ A B : ℝ, 0 < A → A ≤ B → (IsFrame ℂ (vec hg) A B ↔
        ∀ᵐ r ∂Q, A ≤ ‖Z (hg.toLp g) r‖^2 ∧ ‖Z (hg.toLp g) r‖^2 ≤ B)) ∧
      ((Orthonormal ℂ (vec hg) ∧ ⊤ ≤ (Submodule.span ℂ (Set.range (vec hg))).topologicalClosure) ↔
        ∀ᵐ r ∂Q, ‖Z (hg.toLp g) r‖ = 1)) ∧
    (⊤ ≤ (Submodule.span ℂ (Set.range (vec hg))).topologicalClosure ↔
      ∀ᵐ r ∂Q, Z (hg.toLp g) r ≠ 0) ∧
    ∀ (A B : ℝ) (h : IsFrame ℂ (vec hg) A B),
      (∃! u : L2, Z u =ᵐ[Q] fun r => 1 / conj (Z (hg.toLp g) r)) ∧
      ∀ (t : ℝ → ℂ) (ht : MemLp t 2 volume),
        Z (ht.toLp t) =ᵐ[Q] (fun r => 1 / conj (Z (hg.toLp g) r)) →
        (∀ q, S h (vec ht q) = vec hg q) ∧
        ∀ q q' : ℤ × ℤ, inner ℂ (vec ht q') (vec hg q) = if q = q' then 1 else 0 := by
  refine ⟨energy hg, ⟨fun A B hA hAB => ⟨bounds_of hg, frame_of hg hA hAB⟩, basis_iff hg⟩,
    dense_iff hg, fun A B h => ⟨⟨Z.symm ((inv_mem hg h).toLp _), ?_, fun u hu => ?_⟩,
      fun t ht e => ⟨dual_window hg h ht e, biorthogonal hg h ht e⟩⟩⟩
  · simp only [LinearIsometryEquiv.apply_symm_apply]; exact (inv_mem hg h).coeFn_toLp
  · rw [LinearIsometryEquiv.eq_symm_apply]
    exact Lp.ext (hu.trans (inv_mem hg h).coeFn_toLp.symm)

end
end Arche.Lessons.Wavelets.ZakFrames
