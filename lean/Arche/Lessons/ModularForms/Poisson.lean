import Mathlib
import Arche.Lessons.ModularForms.Torus

open MeasureTheory Matrix Complex UnitAddTorus Set
open scoped Real
noncomputable section
namespace Arche.Lessons.ModularForms.Poisson

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An integral vector as a real vector. -/
abbrev r (m : ι → ℤ) : ι → ℝ := fun i => (m i : ℝ)

/-- The square of the length of `A v`. -/
def Q (A : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ := (A *ᵥ v) ⬝ᵥ (A *ᵥ v)

omit [DecidableEq ι] in
lemma Q_nonneg (A : Matrix ι ι ℝ) (v) : 0 ≤ Q A v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- An invertible matrix shortens vectors by a bounded factor. -/
lemma lower (A : Matrix ι ι ℝ) (hA : A.det ≠ 0) :
    ∃ c > 0, ∀ v, c * ∑ i, v i ^ 2 ≤ Q A v := by
  let K := ∑ i, ∑ j, A⁻¹ i j ^ 2
  have hK : 0 ≤ K := by positivity
  refine ⟨1/(K+1), by positivity, fun v => ?_⟩
  have e : A⁻¹ *ᵥ (A *ᵥ v) = v := by
    rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA), one_mulVec]
  have q : Q A v = ∑ j, (A *ᵥ v) j ^ 2 := by simp [Q, dotProduct, sq]
  have b : ∑ i, v i ^ 2 ≤ K * Q A v := by
    rw [q, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    conv_lhs => rw [← e]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have := Q_nonneg A v
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  nlinarith

lemma one_dim {a : ℝ} (ha : 0 < a) : Summable fun m : ℤ => Real.exp (-a * (m : ℝ)^2) := by
  refine (summable_pow_mul_jacobiTheta₂_term_bound 0 (div_pos ha Real.pi_pos) 0).congr fun m => ?_
  have := Real.pi_ne_zero
  rw [pow_zero, one_mul]
  congr 1
  field_simp
  simp

lemma grid {a : ℝ} (ha : 0 < a) : ∀ n : ℕ,
    Summable fun m : Fin n → ℤ => Real.exp (-a * ∑ i, (m i : ℝ)^2)
  | 0 => Summable.of_finite
  | n+1 => by
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => ℤ)).summable_iff]
    refine ((one_dim ha).mul_of_nonneg (grid ha n) (fun _ => (Real.exp_pos _).le)
      (fun _ => (Real.exp_pos _).le)).congr fun p => ?_
    rw [← Real.exp_add]
    simp [Fin.consEquiv, Fin.sum_univ_succ, mul_add]

/-- The Gaussian sum over a lattice converges. -/
lemma summable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0) {a : ℝ} (ha : 0 < a) :
    Summable fun m : Fin n → ℤ => Real.exp (-a * Q A (r m)) := by
  obtain ⟨c,hc,h⟩ := lower A hA
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun m => ?_)
    (grid (mul_pos ha hc) n)
  apply Real.exp_le_exp.mpr
  have := mul_le_mul_of_nonneg_left (h (r m)) ha.le
  linarith

omit [DecidableEq ι] in
lemma shift (A : Matrix ι ι ℝ) (s v : ι → ℝ) : Q A v / 2 - Q A s ≤ Q A (s+v) := by
  have : Q A (s+v) - (Q A v / 2 - Q A s) =
      ((2:ℝ) • (A *ᵥ s) + A *ᵥ v) ⬝ᵥ ((2:ℝ) • (A *ᵥ s) + A *ᵥ v) / 2 := by
    simp only [Q, mulVec_add, dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, dotProduct_comm (A *ᵥ v) (A *ᵥ s)]
    ring
  have h : 0 ≤ ((2:ℝ) • (A *ᵥ s) + A *ᵥ v) ⬝ᵥ ((2:ℝ) • (A *ᵥ s) + A *ᵥ v) / 2 :=
    div_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (by norm_num)
  linarith

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)

def G (s : Fin n → ℝ) : ℂ := Real.exp (-(π*t) * Q A s)

lemma contQ : Continuous (Q A) := by unfold Q; fun_prop
lemma contG : Continuous (G A t) := by have := contQ A; unfold G; fun_prop

/-- nt.modforms.theta-lattices.proof, step 2: the periodic function. -/
def h (s : Fin n → ℝ) : ℂ := ∑' m : Fin n → ℤ, G A t (s + r m)

variable {A t}

lemma bound (ht : 0 < t) {R : ℝ} {s : Fin n → ℝ} (hs : Q A s ≤ R) (m : Fin n → ℤ) :
    ‖G A t (s + r m)‖ ≤ Real.exp (π*t*R) * Real.exp (-(π*t/2) * Q A (r m)) := by
  rw [G, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have := shift A s (r m)
  have p : 0 < π*t := by positivity
  nlinarith

lemma majorant (hA : A.det ≠ 0) (ht : 0 < t) (R : ℝ) : Summable fun m : Fin n → ℤ =>
    Real.exp (π*t*R) * Real.exp (-(π*t/2) * Q A (r m)) :=
  (summable A hA (by positivity)).mul_left _

lemma contH (hA : A.det ≠ 0) (ht : 0 < t) : Continuous (h A t) := by
  rw [continuous_iff_continuousAt]
  intro s
  have o : IsOpen {x | Q A x < Q A s + 1} := isOpen_lt (contQ A) continuous_const
  refine (continuousOn_tsum (fun m => ((contG A t).comp (continuous_id.add_const _)).continuousOn)
    (majorant hA ht (Q A s + 1)) fun m x hx => bound ht (le_of_lt hx) m).continuousAt
    (o.mem_nhds (by simp))

lemma periodH (s : Fin n → ℝ) (k : Fin n → ℤ) : h A t (s + r k) = h A t s := by
  unfold h
  rw [← (Equiv.addLeft k).tsum_eq (fun m => G A t (s + r m))]
  refine tsum_congr fun m => congrArg _ ?_
  ext i
  simp [r, add_assoc]

abbrev proj (s : Fin n → ℝ) : UnitAddTorus (Fin n) := fun i => (s i : UnitAddCircle)

lemma projOpen : IsOpenQuotientMap (proj (n := n)) :=
  IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk

variable (A t) in
def H (x : UnitAddTorus (Fin n)) : ℂ := h A t (Function.surjInv projOpen.surjective x)

lemma H_proj (s : Fin n → ℝ) : H A t (proj s) = h A t s := by
  let u := Function.surjInv projOpen.surjective (proj s)
  have e : proj u = proj s := Function.surjInv_eq projOpen.surjective _
  have d (i) : ∃ k : ℤ, u i = s i + k := by
    obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp
      ((QuotientAddGroup.eq_iff_sub_mem).mp (congrFun e i))
    refine ⟨k, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hk
    linarith
  choose k hk using d
  change h A t u = _
  rw [show u = s + r k from funext hk, periodH]

lemma contHq (hA : A.det ≠ 0) (ht : 0 < t) : Continuous (H A t) := by
  rw [projOpen.isQuotientMap.continuous_iff]
  exact (contH hA ht).congr fun s => (H_proj s).symm

/-- The product of a character with the Gaussian. -/
def φ (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (k : Fin n → ℤ) (s : Fin n → ℝ) : ℂ :=
  cexp (-(2*π*I) * ∑ i, (k i : ℂ) * s i) * G A t s

lemma char (k : Fin n → ℤ) (s : Fin n → ℝ) :
    mFourier (-k) (proj s) = cexp (-(2*π*I) * ∑ i, (k i : ℂ) * s i) := by
  simp only [mFourier, ContinuousMap.coe_mk, proj, AddCircle.fourier_coe_apply, ← Complex.exp_sum,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp
  ring

lemma char_shift (k : Fin n → ℤ) (s : Fin n → ℝ) (m : Fin n → ℤ) :
    cexp (-(2*π*I) * ∑ i, (k i : ℂ) * ((s + r m) i : ℝ)) =
      cexp (-(2*π*I) * ∑ i, (k i : ℂ) * s i) := by
  have e : proj (s + r m) = proj s := by
    funext i
    simp [proj, r]
  rw [← char, ← char, e]

lemma char_norm (k : Fin n → ℤ) (s : Fin n → ℝ) :
    ‖cexp (-(2*π*I) * ∑ i, (k i : ℂ) * s i)‖ = 1 := by
  have : -(2*π*I) * ∑ i, (k i : ℂ) * s i = ((-(2*π) * ∑ i, (k i : ℝ) * s i : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [this, norm_exp_ofReal_mul_I]

/-- The frequency `y = (Aᵀ)⁻¹ k`. -/
def y (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin n → ℤ) : Fin n → ℝ := (Aᵀ)⁻¹ *ᵥ r k

lemma pair (hA : A.det ≠ 0) (k : Fin n → ℤ) (s : Fin n → ℝ) :
    ∑ i, (k i : ℝ) * s i = y A k ⬝ᵥ (A *ᵥ s) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, y, mulVec_mulVec,
    mul_nonsing_inv _ (by rw [det_transpose]; exact isUnit_iff_ne_zero.mpr hA), one_mulVec]
  rfl

/-- The function to which `φ` is carried by `x = A s`. -/
def ψ (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (k : Fin n → ℤ) (x : Fin n → ℝ) : ℂ :=
  cexp (-(π*t : ℂ) * ∑ i, (x i : ℂ)^2 + ∑ i, (-(2*π*I) * y A k i) * x i)

lemma φψ (hA : A.det ≠ 0) (k : Fin n → ℤ) (s : Fin n → ℝ) : φ A t k s = ψ A t k (A *ᵥ s) := by
  have p : ∑ i, (k i : ℂ) * s i = ((y A k ⬝ᵥ (A *ᵥ s) : ℝ) : ℂ) := by
    rw [← pair hA]; push_cast; rfl
  rw [φ, ψ, G, p, ofReal_exp, ← Complex.exp_add]
  congr 1
  simp only [Q, dotProduct]
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma presA (hd : |A.det| = 1) : MeasurePreserving (fun s : Fin n → ℝ => A *ᵥ s) := by
  have hA : A.det ≠ 0 := by intro e; simp [e] at hd
  refine ⟨by fun_prop, ?_⟩
  have := Real.map_matrix_volume_pi_eq_smul_volume_pi hA
  rw [abs_inv, hd] at this
  simpa using! this

lemma embA (hA : A.det ≠ 0) : MeasurableEmbedding (fun s : Fin n → ℝ => A *ᵥ s) := by
  refine Continuous.measurableEmbedding (by fun_prop) ?_
  exact mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hA))

lemma repos (ht : 0 < t) : 0 < ((π*t : ℂ)).re := by
  rw [← ofReal_mul, ofReal_re]; positivity

lemma intφ (hd : |A.det| = 1) (ht : 0 < t) (k : Fin n → ℤ) : Integrable (φ A t k) := by
  have hA : A.det ≠ 0 := by intro e; simp [e] at hd
  have := ((presA hd).integrable_comp_emb (embA hA)).mpr
    (GaussianFourier.integrable_cexp_neg_mul_sum_add (repos ht) (fun i => -(2*π*I) * y A k i))
  exact this.congr (Filter.Eventually.of_forall fun s => (φψ hA k s).symm)

/-- nt.modforms.theta-lattices.proof, step 2: the integral over space, by `x = A s` and
the Gaussian integral in each variable. -/
lemma gauss (hd : |A.det| = 1) (ht : 0 < t) (k : Fin n → ℤ) :
    ∫ s, φ A t k s = (1/t : ℂ)^(n/2 : ℂ) * Real.exp (-(π/t) * (y A k ⬝ᵥ y A k)) := by
  have hA : A.det ≠ 0 := by intro e; simp [e] at hd
  simp only [φψ hA]
  rw [(presA hd).integral_comp (embA hA)]
  unfold ψ
  rw [GaussianFourier.integral_cexp_neg_mul_sum_add (repos ht)]
  have p : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have q : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  congr 1
  · rw [Fintype.card_fin]
    congr 1
    field_simp
  · rw [ofReal_exp]
    congr 1
    simp only [dotProduct, mul_pow, ← Finset.mul_sum]
    push_cast
    field_simp
    ring_nf
    simp

def cube (m : Fin n → ℤ) : Set (Fin n → ℝ) := {s | ∀ i, s i ∈ Ioc (m i : ℝ) (m i + 1)}

lemma cube_meas (m : Fin n → ℤ) : MeasurableSet (cube m) := by
  have : cube m = Set.pi univ fun i => Ioc (m i : ℝ) (m i + 1) := by ext; simp [cube]
  rw [this]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc

lemma cube_iff (m : Fin n → ℤ) (s : Fin n → ℝ) : s ∈ cube m ↔ (fun i => ⌈s i⌉ - 1) = m := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  rw [sub_eq_iff_eq_add, Int.ceil_eq_iff]
  simp

/-- The integral over space is the sum of the integrals over the unit cubes. -/
lemma tiles (f : (Fin n → ℝ) → ℂ) (hf : Integrable f) :
    ∑' m : Fin n → ℤ, ∫ s in cube 0, f (s + r m) = ∫ s, f s := by
  have u : (⋃ m : Fin n → ℤ, cube m) = univ := by
    ext s
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨_, (cube_iff _ s).mpr rfl⟩
  rw [← setIntegral_univ, ← u, integral_iUnion cube_meas ?_ hf.integrableOn]
  · refine tsum_congr fun m => ?_
    have e := (measurePreserving_add_right (volume : Measure (Fin n → ℝ)) (r m)).setIntegral_preimage_emb
      (measurableEmbedding_addRight _) f (cube m)
    rw [← e]
    congr 2
    ext s
    simp [cube]
    refine forall_congr' fun i => ?_
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  · intro a b hab
    refine Set.disjoint_left.mpr fun s ha hb => hab ?_
    rw [← (cube_iff a s).mp ha, (cube_iff b s).mp hb]

lemma cube_bound : ∃ R, ∀ s ∈ cube (0 : Fin n → ℤ), Q A s ≤ R := by
  have c : IsCompact (Set.pi univ fun _ : Fin n => Icc (0:ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨R,hR⟩ := (c.image (contQ A)).bddAbove
  refine ⟨R, fun s hs => hR ⟨s, fun i _ => ?_, rfl⟩⟩
  have := hs i
  simp at this
  exact ⟨this.1.le, this.2⟩

lemma cube_vol : volume.real (cube (0 : Fin n → ℤ)) = 1 := by
  have : cube (0 : Fin n → ℤ) = Set.pi univ fun _ => Ioc (0 : ℝ) 1 := by ext; simp [cube]
  rw [this, Measure.real, Real.volume_pi_Ioc]
  simp

/-- nt.modforms.theta-lattices.proof, step 2: the Fourier coefficients of the periodic function. -/
lemma coeffs (hd : |A.det| = 1) (ht : 0 < t) (k : Fin n → ℤ) :
    mFourierCoeff (H A t) k =
      (1/t : ℂ)^(n/2 : ℂ) * Real.exp (-(π/t) * (y A k ⬝ᵥ y A k)) := by
  have hA : A.det ≠ 0 := by intro e; simp [e] at hd
  rw [← gauss hd ht, ← tiles _ (intφ hd ht k), mFourierCoeff_eq_integral _ _ 0]
  have dom : {x : Fin n → ℝ | ∀ i, x i ∈ Ioc ((0 : Fin n → ℝ) i) ((0 : Fin n → ℝ) i + 1)} =
      cube 0 := by ext; simp [cube]
  rw [dom]
  have e (s : Fin n → ℝ) : mFourier (-k) (proj s) • H A t (proj s) =
      ∑' m : Fin n → ℤ, φ A t k (s + r m) := by
    rw [H_proj, char, h, smul_eq_mul, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    rw [φ, char_shift]
  change ∫ s in cube 0, mFourier (-k) (proj s) • H A t (proj s) = _
  simp only [e]
  obtain ⟨R,hR⟩ := cube_bound (A := A)
  have fin : volume (cube (0 : Fin n → ℤ)) ≠ ⊤ := by
    intro q
    have := cube_vol (n := n)
    simp [Measure.real, q] at this
  have nb (m : Fin n → ℤ) (s) (hs : s ∈ cube (0 : Fin n → ℤ)) : ‖φ A t k (s + r m)‖ ≤
      Real.exp (π*t*R) * Real.exp (-(π*t/2) * Q A (r m)) := by
    rw [φ, norm_mul, char_norm, one_mul]
    exact bound ht (hR s hs) m
  have im (m : Fin n → ℤ) : IntegrableOn (fun s => φ A t k (s + r m)) (cube 0) :=
    ((measurePreserving_add_right (volume : Measure (Fin n → ℝ)) (r m)).integrable_comp_emb
      (measurableEmbedding_addRight _) |>.mpr (intφ hd ht k)).integrableOn
  refine (integral_tsum_of_summable_integral_norm im ?_).symm
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun m => ?_)
    (majorant hA ht R)
  refine (setIntegral_mono_on (im m).norm (integrableOn_const fin) (cube_meas 0) (nb m)).trans ?_
  rw [setIntegral_const, cube_vol, one_smul]

/-- nt.modforms.theta-lattices.proof, step 2. Poisson's formula: the periodic function is
equal to its Fourier series, and `s = 0`. -/
theorem poisson (hd : |A.det| = 1) (ht : 0 < t) :
    ∑' m : Fin n → ℤ, (Real.exp (-(π*t) * Q A (r m)) : ℂ) =
      (1/t : ℂ)^(n/2 : ℂ) * ∑' k : Fin n → ℤ, (Real.exp (-(π/t) * (y A k ⬝ᵥ y A k)) : ℂ) := by
  have hA : A.det ≠ 0 := by intro e; simp [e] at hd
  have hB : ((Aᵀ)⁻¹).det ≠ 0 := by
    rw [det_nonsing_inv, det_transpose, Ring.inverse_eq_inv']
    exact inv_ne_zero hA
  let u : C(UnitAddTorus (Fin n), ℂ) := ⟨H A t, contHq hA ht⟩
  have sc : Summable (mFourierCoeff u) := by
    change Summable (mFourierCoeff (H A t))
    simp only [funext (coeffs hd ht)]
    exact (ofRealCLM.summable (summable _ hB (div_pos Real.pi_pos ht))).mul_left _
  have f := (Torus.series u sc (proj 0)).tsum_eq
  change _ = H A t (proj 0) at f
  rw [H_proj] at f
  have l : h A t 0 = ∑' m : Fin n → ℤ, (Real.exp (-(π*t) * Q A (r m)) : ℂ) := by
    simp [h, G]
  rw [← l, ← f, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have o : mFourier k (proj (0 : Fin n → ℝ)) = 1 := by simp [mFourier, proj]
  change mFourierCoeff (H A t) k * _ = _
  rw [o, mul_one, coeffs hd ht]

end Arche.Lessons.ModularForms.Poisson
