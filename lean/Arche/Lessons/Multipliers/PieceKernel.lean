import Arche.Lessons.FourierMeans.Transform
import Arche.Lessons.Multipliers.Shells
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# The kernel of one shell

Steps 1 and 2 of `ana.multipliers.mikhlin.proof`: the inverse transform `K` of the part of `m` near
`|ξ| = a` is bounded in the mean with the weight `(1 + (a|x|)²)^k`, and this gives the bounds for the
integrals of `|K|`, of `|K(x-y) - K(x)|` and of `|K|` far out.
-/

open MeasureTheory Set Filter Real
open scoped ContDiff Topology FourierTransform RealInnerProductSpace

namespace Arche.Lessons.Multipliers.PieceKernel
noncomputable section
open Weak Shells

variable {n : ℕ}

/-! ### Step 1: derivatives of the multiplier are weights on the kernel -/

/-- Integration by parts. -/
lemma fourier_D {g : Sp n → ℂ} (h : ContDiff ℝ 1 g) (c : HasCompactSupport g) (i : Fin n)
    (x : Sp n) : ‖𝓕 (D i g) x‖ ^ 2 = (2 * π) ^ 2 * (x i ^ 2 * ‖𝓕 g x‖ ^ 2) := by
  have cd : Continuous (fderiv ℝ g) := h.continuous_fderiv (by simp)
  have id : Integrable (fderiv ℝ g) := cd.integrable_of_hasCompactSupport (c.fderiv ℝ)
  have ig : Integrable g := h.continuous.integrable_of_hasCompactSupport c
  have e1 : 𝓕 (D i g) x = 𝓕 (fderiv ℝ g) x (e i) :=
    (Real.fourier_continuousLinearMap_apply id).symm
  rw [e1, Real.fourier_fderiv ig (h.differentiable (by simp)) id]
  have e2 : (innerSL ℝ x) (e i) = x i := by simp [innerSL_apply_apply, EuclideanSpace.inner_single_right]
  simp [VectorFourier.fourierSMulRight_apply, abs_of_pos pi_pos, e2, mul_pow]

/-- Plancherel's theorem, `ana.multipliers.transform` (c). -/
lemma plancherel {g : Sp n → ℂ} (h1 : Integrable g) (h2 : MemLp g 2) :
    Integrable (fun x => ‖𝓕 g x‖ ^ 2) ∧ ∫ x, ‖𝓕 g x‖ ^ 2 = Q univ g := by
  have e := FourierMeans.Transform.F_eq h1 h2
  have m2 : MemLp (𝓕 g) 2 := (Lp.memLp _).ae_eq e
  refine ⟨(memLp_two_iff_integrable_sq_norm m2.aestronglyMeasurable).1 m2, ?_⟩
  have sq {f : Sp n → ℂ} (hf : MemLp f 2) : ∫ x, ‖f x‖ ^ 2 = ‖hf.toLp f‖ ^ 2 := by
    have hf' : L2 univ f := by rwa [L2, Measure.restrict_univ]
    have := Q_eq hf'
    simp only [Q, Lp.norm_toLp, Measure.restrict_univ] at this ⊢
    exact this
  have e' : m2.toLp = FourierMeans.Transform.F n h2.toLp :=
    Lp.ext (m2.coeFn_toLp.trans e.symm)
  rw [sq m2, e', LinearIsometryEquiv.norm_map, ← sq h2, Q, Measure.restrict_univ]

lemma memLp_c {g : Sp n → ℂ} (h : Continuous g) (c : HasCompactSupport g) : MemLp g 2 :=
  h.memLp_of_hasCompactSupport c

/-- Bounds for the derivatives of `g` of order at most `k` are a bound for `ĝ` with the weight
`(1 + (a|x|)²)^k`. -/
lemma weight (k : ℕ) {a : ℝ} (ha : 0 < a) {g : Sp n → ℂ} (h : ContDiff ℝ k g)
    (c : HasCompactSupport g) {B : ℝ}
    (b : ∀ w : List (Fin n), w.length ≤ k → nrm univ (Dw w g) ≤ B * a⁻¹ ^ w.length) :
    Integrable (fun x : Sp n => (1 + (a * ‖x‖) ^ 2) ^ k * ‖𝓕 g x‖ ^ 2) ∧
      ∫ x : Sp n, (1 + (a * ‖x‖) ^ 2) ^ k * ‖𝓕 g x‖ ^ 2 ≤ (1 + n) ^ k * B ^ 2 := by
  induction k generalizing g B with
  | zero =>
    have P := plancherel (h.continuous.integrable_of_hasCompactSupport c) (memLp_c h.continuous c)
    simp only [pow_zero, one_mul]
    refine ⟨P.1, P.2.trans_le ?_⟩
    have b0 := b [] le_rfl
    simp only [Dw, List.length_nil, pow_zero, mul_one, nrm] at b0
    exact (Real.sqrt_le_left ((Real.sqrt_nonneg _).trans b0)).1 b0
  | succ k ih =>
    have e (x : Sp n) : (1 + (a * ‖x‖) ^ 2) ^ (k + 1) * ‖𝓕 g x‖ ^ 2 =
        (1 + (a * ‖x‖) ^ 2) ^ k * ‖𝓕 g x‖ ^ 2 +
        (a ^ 2 * ((2 * π) ^ 2)⁻¹) * ∑ i, (1 + (a * ‖x‖) ^ 2) ^ k * ‖𝓕 (D i g) x‖ ^ 2 := by
      have : ∀ i, (1 + (a * ‖x‖) ^ 2) ^ k * ‖𝓕 (D i g) x‖ ^ 2 =
          ((2 * π) ^ 2 * ((1 + (a * ‖x‖) ^ 2) ^ k * ‖𝓕 g x‖ ^ 2)) * x i ^ 2 := fun i => by
        rw [fourier_D (h.of_le (by norm_cast; omega)) c]; ring
      simp_rw [this]
      rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
      have q : ((2 * π) ^ 2)⁻¹ * (2 * π) ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
      linear_combination (-(a ^ 2 * ‖x‖ ^ 2 * (1 + (a * ‖x‖) ^ 2) ^ k * ‖𝓕 g x‖ ^ 2)) * q
    simp_rw [e]
    have hD (i) : ContDiff ℝ k (D i g) :=
      (h.fderiv_right (m := k) (by norm_cast)).clm_apply contDiff_const
    have A (i) := ih (hD i) (c.fderiv_apply ℝ (Multipliers.e i)) (B := B * a⁻¹) fun w hw => by
      have := b (i :: w) (by simpa using hw)
      rw [List.length_cons, pow_succ'] at this
      rw [mul_assoc]; exact this
    have A0 := ih (h.of_le (by norm_cast; omega)) c (B := B) fun w hw => b w (by omega)
    have I : Integrable fun x : Sp n => ∑ i, (1 + (a * ‖x‖) ^ 2) ^ k * ‖𝓕 (D i g) x‖ ^ 2 :=
      integrable_finsetSum _ fun i _ => (A i).1
    refine ⟨A0.1.add (I.const_mul _), ?_⟩
    rw [integral_add A0.1 (I.const_mul _), integral_const_mul,
      integral_finsetSum _ fun i _ => (A i).1]
    have p : ((2 * π) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [pi_gt_three])
    calc _ ≤ (1 + n : ℝ) ^ k * B ^ 2 +
          (a ^ 2 * 1) * ∑ _i : Fin n, (1 + n : ℝ) ^ k * (B * a⁻¹) ^ 2 := by
          refine add_le_add A0.2 (mul_le_mul (mul_le_mul_of_nonneg_left p (sq_nonneg a))
            (Finset.sum_le_sum fun i _ => (A i).2)
            (Finset.sum_nonneg fun i _ => integral_nonneg fun x => by positivity) (by positivity))
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
          ring

/-- The same for the inverse transform. -/
lemma weight_inv (k : ℕ) {a : ℝ} (ha : 0 < a) {g : Sp n → ℂ} (h : ContDiff ℝ k g)
    (c : HasCompactSupport g) {B : ℝ}
    (b : ∀ w : List (Fin n), w.length ≤ k → nrm univ (Dw w g) ≤ B * a⁻¹ ^ w.length) :
    Integrable (fun x : Sp n => (1 + (a * ‖x‖) ^ 2) ^ k * ‖𝓕⁻ g x‖ ^ 2) ∧
      ∫ x : Sp n, (1 + (a * ‖x‖) ^ 2) ^ k * ‖𝓕⁻ g x‖ ^ 2 ≤ (1 + n) ^ k * B ^ 2 := by
  have W := weight k ha h c b
  have e : (fun x : Sp n => (1 + (a * ‖x‖) ^ 2) ^ k * ‖𝓕⁻ g x‖ ^ 2) =
      fun x => (fun x : Sp n => (1 + (a * ‖x‖) ^ 2) ^ k * ‖𝓕 g x‖ ^ 2) (-x) := by
    funext x; simp only [norm_neg, Real.fourierInv_eq_fourier_neg]
  rw [e]
  refine ⟨W.1.comp_neg, ?_⟩
  rw [integral_neg_eq_self (fun x : Sp n => (1 + (a * ‖x‖) ^ 2) ^ k * ‖𝓕 g x‖ ^ 2)]
  exact W.2

/-- `∂_l` of the inverse transform of `g` is the inverse transform of `2πi ξ_l g`. -/
lemma D_inv {g : Sp n → ℂ} (h : Continuous g) (c : HasCompactSupport g) :
    Differentiable ℝ (𝓕⁻ g) ∧ ∀ l, D l (𝓕⁻ g) = 𝓕⁻ (fun ξ => (2 * π * Complex.I) * ((ξ l : ℂ) * g ξ)) := by
  have ig : Integrable g := h.integrable_of_hasCompactSupport c
  have iv : Integrable fun v => ‖v‖ * ‖g v‖ :=
    (continuous_norm.mul h.norm).integrable_of_hasCompactSupport c.norm.mul_left
  have d (x) := Real.hasFDerivAt_fourier ig iv x
  have e : 𝓕⁻ g = fun x => 𝓕 g (-x) := funext fun x => Real.fourierInv_eq_fourier_neg g x
  have d' (x : Sp n) := (d (-x)).comp x ((hasFDerivAt_id x).neg)
  have cs : Continuous (VectorFourier.fourierSMulRight (innerSL ℝ) g) := by
    unfold VectorFourier.fourierSMulRight; fun_prop
  have is : Integrable (VectorFourier.fourierSMulRight (innerSL ℝ) g) :=
    cs.integrable_of_hasCompactSupport (c.mono fun x hx h0 => hx (by
      ext; simp [VectorFourier.fourierSMulRight_apply, h0]))
  refine ⟨fun x => by rw [e]; exact (d' x).differentiableAt, fun l => funext fun x => ?_⟩
  rw [D, e]
  have := (d' x).fderiv
  change fderiv ℝ (fun x => 𝓕 g (-x)) x = _ at this
  rw [this]
  change 𝓕 (VectorFourier.fourierSMulRight (innerSL ℝ) g) (-x) (-(Multipliers.e l)) = _
  rw [map_neg, Real.fourier_continuousLinearMap_apply is, Real.fourierInv_eq_fourier_neg, Real.fourier_eq,
    Real.fourier_eq, ← integral_neg]
  refine integral_congr_ae (.of_forall fun v => ?_)
  have e2 : (innerSL ℝ v) (Multipliers.e l) = v l := by
    simp [innerSL_apply_apply, EuclideanSpace.inner_single_right]
  simp only [VectorFourier.fourierSMulRight_apply, e2, Circle.smul_def, smul_eq_mul,
    Complex.real_smul]
  ring

/-- Step 1: the kernel `K` of one shell and its partial derivatives are bounded in the mean with the
weight `(1 + (a|x|)²)^k`, the derivatives with one more factor `a`. -/
theorem size {ψ : Sp n → ℝ} (hψ : Cut ψ) (k : ℕ) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ (M : ℝ) (m : Sp n → ℂ), Cond k M m → ∀ a : ℝ, 0 < a →
      (Integrable (fun x : Sp n => (1 + (a * ‖x‖) ^ 2) ^ k * ‖𝓕⁻ (part ψ a m) x‖ ^ 2) ∧
        ∫ x : Sp n, (1 + (a * ‖x‖) ^ 2) ^ k * ‖𝓕⁻ (part ψ a m) x‖ ^ 2 ≤ (c * |M|) ^ 2 * a ^ n) ∧
      ∀ l, Continuous (D l (𝓕⁻ (part ψ a m))) ∧
        Integrable (fun x : Sp n => (1 + (a * ‖x‖) ^ 2) ^ k * ‖D l (𝓕⁻ (part ψ a m)) x‖ ^ 2) ∧
        ∫ x : Sp n, (1 + (a * ‖x‖) ^ 2) ^ k * ‖D l (𝓕⁻ (part ψ a m)) x‖ ^ 2 ≤
          (c * |M| * a) ^ 2 * a ^ n := by
  let θ (l : Fin n) (η : Sp n) : ℝ := η l * ψ η
  have hθ (l) : Cut (θ l) := ⟨(by fun_prop : ContDiff ℝ ∞ fun η : Sp n => η l).mul hψ.smooth,
    fun ξ hξ => by simp [θ, hψ.zero ξ hξ]⟩
  obtain ⟨c₀, h₀, b₀⟩ := part_bound hψ k
  choose c₁ h₁ b₁ using fun l => part_bound (hθ l) k
  have q : (0 : ℝ) ≤ (1 + n) ^ k := by positivity
  let s := √((1 + n : ℝ) ^ k)
  let C := s * c₀ + ∑ l, s * (2 * π) * c₁ l
  have pos (l) : 0 ≤ s * (2 * π) * c₁ l := by have := h₁ l; positivity
  have le₀ : s * c₀ ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun l _ => pos l)
  have le₁ (l) : s * (2 * π) * c₁ l ≤ C :=
    (Finset.single_le_sum (fun l _ => pos l) (Finset.mem_univ l)).trans
      (le_add_of_nonneg_left (by positivity))
  refine ⟨C, (by positivity : 0 ≤ s * c₀).trans le₀, fun M m hm a ha => ⟨?_, fun l => ?_⟩⟩
  · have W := weight_inv k ha (part_smooth hψ ha hm.smooth) (part_compact hψ ha m) (b₀ M m hm a ha)
    refine ⟨W.1, W.2.trans ?_⟩
    calc _ = (s * c₀ * |M|) ^ 2 * a ^ n := by
          rw [mul_pow _ √(a ^ n), Real.sq_sqrt (by positivity), mul_assoc s, mul_pow s, Real.sq_sqrt q]
          ring
      _ ≤ _ := by gcongr
  · have sm := part_smooth hψ ha hm.smooth
    have co := part_compact hψ ha m
    -- `ξ_l m_a = a · (part of m that is cut out by η_l ψ(η))`
    have e : (fun ξ : Sp n => (2 * π * Complex.I) * ((ξ l : ℂ) * part ψ a m ξ)) =
        (2 * π * Complex.I * a) • part (θ l) a m := by
      funext ξ
      simp only [part, θ, Pi.smul_apply, smul_eq_mul, Complex.real_smul, PiLp.smul_apply]
      have : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
      push_cast; field_simp
    have E : D l (𝓕⁻ (part ψ a m)) = fun x => (2 * π * Complex.I * a) * 𝓕⁻ (part (θ l) a m) x := by
      rw [(D_inv sm.continuous co).2 l, e]
      funext x
      simp only [Real.fourierInv_eq, Pi.smul_apply, smul_eq_mul, Circle.smul_def, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun v => ?_)
      simp only; ring
    have cT := part_compact (hθ l) ha m
    have sT := part_smooth (hθ l) ha hm.smooth
    have W := weight_inv k ha sT cT (b₁ l M m hm a ha)
    have E2 (x : Sp n) : (1 + (a * ‖x‖) ^ 2) ^ k * ‖D l (𝓕⁻ (part ψ a m)) x‖ ^ 2 =
        (2 * π * a) ^ 2 * ((1 + (a * ‖x‖) ^ 2) ^ k * ‖𝓕⁻ (part (θ l) a m) x‖ ^ 2) := by
      rw [E, norm_mul]
      simp only [norm_mul, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos pi_pos, abs_of_pos ha]
      ring
    refine ⟨?_, by simp_rw [E2]; exact W.1.const_mul _, ?_⟩
    · rw [E]
      have : Continuous (𝓕⁻ (part (θ l) a m)) := by
        rw [show 𝓕⁻ (part (θ l) a m) = fun x => 𝓕 (part (θ l) a m) (-x) from
          funext fun x => Real.fourierInv_eq_fourier_neg _ x]
        exact (FourierMeans.Transform.fourier_cont
          (sT.continuous.integrable_of_hasCompactSupport cT)).comp continuous_neg
      fun_prop
    · simp_rw [E2]
      rw [integral_const_mul]
      calc _ ≤ (2 * π * a) ^ 2 * ((1 + n : ℝ) ^ k * (c₁ l * |M| * √(a ^ n)) ^ 2) := by
            gcongr; exact W.2
        _ = (s * (2 * π) * c₁ l * |M| * a) ^ 2 * a ^ n := by
            rw [mul_pow _ √(a ^ n), Real.sq_sqrt (by positivity)]
            have : s ^ 2 = (1 + n : ℝ) ^ k := Real.sq_sqrt q
            rw [← this]; ring
        _ ≤ _ := by
            have := pos l
            gcongr
            exact le₁ l

/-! ### Step 2: integrals of the kernel -/

/-- `∫ (1+|x|²)^(-k)`. -/
def c₀ (n k : ℕ) : ℝ := ∫ x : Sp n, ((1 + ‖x‖ ^ 2) ^ k)⁻¹

lemma c₀_int {k : ℕ} (hk : (n : ℝ) / 2 < k) : Integrable fun x : Sp n => ((1 + ‖x‖ ^ 2) ^ k)⁻¹ := by
  have := integrable_rpow_neg_one_add_norm_sq (E := Sp n) (μ := volume) (r := 2 * k)
    (by rw [finrank_euclideanSpace, Fintype.card_fin]; linarith)
  refine this.congr (.of_forall fun x => ?_)
  simp only
  rw [show (-(2 * k : ℝ) / 2) = -(k : ℝ) by ring, Real.rpow_neg (by positivity), Real.rpow_natCast]

lemma c₀_nonneg (n k : ℕ) : 0 ≤ c₀ n k := integral_nonneg fun x => by positivity

/-- The same integral at the scale `b`. -/
lemma scale {k : ℕ} (hk : (n : ℝ) / 2 < k) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : Sp n => ((1 + (b * ‖x‖) ^ 2) ^ k)⁻¹) ∧
      ∫ x : Sp n, ((1 + (b * ‖x‖) ^ 2) ^ k)⁻¹ = (b ^ n)⁻¹ * c₀ n k := by
  have e : (fun x : Sp n => ((1 + (b * ‖x‖) ^ 2) ^ k)⁻¹) =
      fun x => (fun x : Sp n => ((1 + ‖x‖ ^ 2) ^ k)⁻¹) (b • x) := by
    funext x; simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hb]
  rw [e]
  refine ⟨(c₀_int hk).comp_smul hb.ne', ?_⟩
  rw [Measure.integral_comp_smul volume (fun x : Sp n => ((1 + ‖x‖ ^ 2) ^ k)⁻¹) b, finrank_euclideanSpace, Fintype.card_fin,
    abs_of_pos (by positivity), smul_eq_mul, c₀]

/-- The Cauchy–Schwarz inequality with the weight, on a set `S`. -/
lemma schwarz {k : ℕ} (hk : (n : ℝ) / 2 < k) {a E : ℝ} (ha : 0 < a) (hE : 0 ≤ E) {K : Sp n → ℂ}
    (hK : Continuous K) (i : Integrable fun x : Sp n => (1 + (a * ‖x‖) ^ 2) ^ k * ‖K x‖ ^ 2)
    (b : ∫ x : Sp n, (1 + (a * ‖x‖) ^ 2) ^ k * ‖K x‖ ^ 2 ≤ E ^ 2 * a ^ n) (S : Set (Sp n)) :
    Integrable K ∧ ∫ x in S, ‖K x‖ ≤
      E * √(a ^ n) * √(∫ x in S, ((1 + (a * ‖x‖) ^ 2) ^ k)⁻¹) := by
  let u : Sp n → ℝ := fun x => √((1 + (a * ‖x‖) ^ 2) ^ k)
  have p (x : Sp n) : 0 < (1 + (a * ‖x‖) ^ 2) ^ k := by positivity
  have u0 (x) : 0 < u x := Real.sqrt_pos.2 (p x)
  have cu : Continuous u := by fun_prop
  let f : Sp n → ℝ := fun x => u x * ‖K x‖
  let g : Sp n → ℝ := fun x => (u x)⁻¹
  have cf : Continuous f := by fun_prop
  have cg : Continuous g := cu.inv₀ fun x => (u0 x).ne'
  have f2 (x) : ‖f x‖ ^ 2 = (1 + (a * ‖x‖) ^ 2) ^ k * ‖K x‖ ^ 2 := by
    simp only [f, u, Real.norm_eq_abs, sq_abs]
    rw [mul_pow, Real.sq_sqrt (p x).le]
  have g2 (x) : ‖g x‖ ^ 2 = ((1 + (a * ‖x‖) ^ 2) ^ k)⁻¹ := by
    simp only [g, u, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (p x).le]
  have mf : MemLp f 2 := (memLp_two_iff_integrable_sq_norm cf.aestronglyMeasurable).2
    (i.congr (.of_forall fun x => (f2 x).symm))
  have mg : MemLp g 2 := (memLp_two_iff_integrable_sq_norm cg.aestronglyMeasurable).2
    ((scale hk ha).1.congr (.of_forall fun x => (g2 x).symm))
  have fg (x) : ‖f x‖ * ‖g x‖ = ‖K x‖ := by
    have := u0 x
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    simp only [f, g]; field_simp
  have iK : Integrable fun x => ‖f x‖ * ‖g x‖ :=
    memLp_one_iff_integrable.1 (MemLp.smul (p := 2) (q := 2) (r := 1) mf.norm mg.norm)
  simp_rw [fg] at iK
  refine ⟨(integrable_norm_iff hK.aestronglyMeasurable).1 iK, ?_⟩
  have cs := integral_mul_norm_le_Lp_mul_Lq (μ := volume.restrict S) (f := f) (g := g)
    (p := 2) (q := 2) (by constructor <;> norm_num) (by simpa using mf.restrict S)
    (by simpa using mg.restrict S)
  simp only [Real.rpow_ofNat, ← Real.sqrt_eq_rpow, fg, f2, g2] at cs
  refine cs.trans ?_
  gcongr
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact (setIntegral_le_integral i (.of_forall fun x => by positivity)).trans b

/-- A shift by `y` costs at most `|y|` times the integrals of the partial derivatives. -/
lemma shift {K : Sp n → ℂ} (d : Differentiable ℝ K) (c : ∀ l, Continuous (D l K)) {L : ℝ}
    (i : ∀ l, Integrable (D l K)) (b : ∀ l, ∫ x, ‖D l K x‖ ≤ L) (y : Sp n) :
    ∫ x, ‖K (x - y) - K x‖ ≤ n * L * ‖y‖ := by
  let G : Sp n → ℝ := fun z => ∑ l, |y l| * ‖D l K z‖
  have cG : Continuous G := by fun_prop
  have iG : Integrable G := integrable_finsetSum _ fun l _ => (i l).norm.const_mul _
  have G0 (z) : 0 ≤ G z := Finset.sum_nonneg fun l _ => by positivity
  have fd (z : Sp n) : fderiv ℝ K z y = ∑ l, y l • D l K z := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr y]
    simp [D]
  have key (x : Sp n) : ‖K (x - y) - K x‖ₑ ≤ ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (G (x - s • y)) := by
    have hd (s : ℝ) : HasDerivAt (fun s : ℝ => K (x - s • y)) (-∑ l, y l • D l K (x - s • y)) s := by
      have h1 : HasDerivAt (fun s : ℝ => x - s • y) (-y) s := by
        simpa using ((hasDerivAt_id s).smul_const y).const_sub x
      have := (d (x - s • y)).hasFDerivAt.comp_hasDerivAt s h1
      rwa [map_neg, fd] at this
    have cc : Continuous fun s : ℝ => -∑ l, y l • D l K (x - s • y) := by fun_prop
    have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun s _ => hd s) (cc.intervalIntegrable _ _)
    simp only [one_smul, zero_smul, sub_zero] at ft
    rw [← ft, intervalIntegral.integral_of_le zero_le_one]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun s => ?_)
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_neg]
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun l _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
  have cp : Continuous fun q : Sp n × ℝ => ENNReal.ofReal (G (q.1 - q.2 • y)) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  have T : ∫⁻ x, ‖K (x - y) - K x‖ₑ ≤ ENNReal.ofReal (∫ z, G z) :=
    calc _ ≤ ∫⁻ x, ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (G (x - s • y)) := lintegral_mono key
      _ = ∫⁻ s in Ioc (0 : ℝ) 1, ∫⁻ x, ENNReal.ofReal (G (x - s • y)) :=
        lintegral_lintegral_swap cp.measurable.aemeasurable
      _ = ∫⁻ _s in Ioc (0 : ℝ) 1, ENNReal.ofReal (∫ z, G z) := lintegral_congr fun s => by
        rw [lintegral_sub_right_eq_self (fun z => ENNReal.ofReal (G z)),
          ofReal_integral_eq_lintegral_ofReal iG (.of_forall G0)]
      _ = _ := by simp
  have cK : Continuous fun x => K (x - y) - K x := by
    have := d.continuous; fun_prop
  rw [integral_norm_eq_lintegral_eNorm cK.aestronglyMeasurable]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top T).trans ?_
  rw [ENNReal.toReal_ofReal (integral_nonneg G0),
    integral_finsetSum _ fun l _ => (i l).norm.const_mul _]
  simp_rw [integral_const_mul]
  calc _ ≤ ∑ _l : Fin n, ‖y‖ * L := by
        refine Finset.sum_le_sum fun l _ => mul_le_mul (PiLp.norm_apply_le y l) (b l)
          (integral_nonneg fun _ => norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

/-- Step 2, with the facts about `K` that the later steps use. -/
theorem integrals {ψ : Sp n → ℝ} (hψ : Cut ψ) {k : ℕ} (hk : (n : ℝ) / 2 < k) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (M : ℝ) (m : Sp n → ℂ), Cond k M m → ∀ a : ℝ, 0 < a →
      Continuous (𝓕⁻ (part ψ a m)) ∧ Integrable (𝓕⁻ (part ψ a m)) ∧
      ∫ x, ‖𝓕⁻ (part ψ a m) x‖ ≤ c * |M| ∧
      (∀ y, ∫ x, ‖𝓕⁻ (part ψ a m) (x - y) - 𝓕⁻ (part ψ a m) x‖ ≤ c * |M| * (a * ‖y‖)) ∧
      ∀ r : ℝ, 0 < r → ∫ x in {x | r ≤ ‖x‖}, ‖𝓕⁻ (part ψ a m) x‖ ≤
        c * |M| * (a * r) ^ ((n : ℝ) / 2 - k) := by
  obtain ⟨c, hc, H⟩ := size hψ k
  have z := c₀_nonneg n k
  let C := c * √(c₀ n k) + n * (c * √(c₀ n k)) + c * √(2 ^ k * c₀ n k)
  have l1 : c * √(c₀ n k) ≤ C := by
    have : 0 ≤ n * (c * √(c₀ n k)) + c * √(2 ^ k * c₀ n k) := by positivity
    simp only [C]; linarith
  have l2 : n * (c * √(c₀ n k)) ≤ C := by
    have : 0 ≤ c * √(c₀ n k) + c * √(2 ^ k * c₀ n k) := by positivity
    simp only [C]; linarith
  have l3 : c * √(2 ^ k * c₀ n k) ≤ C := le_add_of_nonneg_left (by positivity)
  refine ⟨C, by positivity, fun M m hm a ha => ?_⟩
  obtain ⟨S, S'⟩ := H M m hm a ha
  have sm := part_smooth hψ ha hm.smooth
  have dK := (D_inv sm.continuous (part_compact hψ ha m)).1
  have cK := dK.continuous
  set K := 𝓕⁻ (part ψ a m)
  have whole {E : ℝ} : E * √(a ^ n) * √(∫ x : Sp n in univ, ((1 + (a * ‖x‖) ^ 2) ^ k)⁻¹) =
      E * √(c₀ n k) := by
    have : √(a ^ n) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    rw [Measure.restrict_univ, (scale hk ha).2, Real.sqrt_mul (by positivity), Real.sqrt_inv]
    field_simp
  have I := fun T => schwarz hk ha (by positivity : 0 ≤ c * |M|) cK S.1 S.2 T
  have I' := fun l => schwarz hk ha (by positivity : 0 ≤ c * |M| * a) (S' l).1 (S' l).2.1 (S' l).2.2 univ
  refine ⟨cK, (I univ).1, ?_, fun y => ?_, fun r hr => ?_⟩
  · have := (I univ).2
    rw [whole, Measure.restrict_univ] at this
    calc _ ≤ _ := this
      _ = c * √(c₀ n k) * |M| := by ring
      _ ≤ _ := by gcongr
  · have := shift dK (fun l => (S' l).1) (L := c * |M| * a * √(c₀ n k)) (fun l => (I' l).1)
      (fun l => by
        have := (I' l).2
        rwa [whole, Measure.restrict_univ] at this) y
    calc _ ≤ _ := this
      _ = n * (c * √(c₀ n k)) * |M| * (a * ‖y‖) := by ring
      _ ≤ _ := by gcongr
  · -- far out the weight is small
    have ar : 0 < a * r := by positivity
    have mS : MeasurableSet {x : Sp n | r ≤ ‖x‖} := (isClosed_le continuous_const continuous_norm).measurableSet
    have R := scale (n := n) hk (inv_pos.2 hr)
    have far : ∫ x in {x : Sp n | r ≤ ‖x‖}, ((1 + (a * ‖x‖) ^ 2) ^ k)⁻¹ ≤
        2 ^ k * c₀ n k * (r ^ n * ((a * r) ^ (2 * k))⁻¹) := by
      calc _ ≤ ∫ x in {x : Sp n | r ≤ ‖x‖}, (2 ^ k * ((a * r) ^ (2 * k))⁻¹) *
              ((1 + (r⁻¹ * ‖x‖) ^ 2) ^ k)⁻¹ := by
            refine setIntegral_mono_on (scale hk ha).1.integrableOn (R.1.const_mul _).integrableOn mS
              fun x hx => ?_
            have h1 : 1 ≤ r⁻¹ * ‖x‖ := by
              rw [inv_mul_eq_div, le_div_iff₀ hr, one_mul]; exact hx
            rw [pow_mul, ← inv_pow, ← inv_pow, ← inv_pow, ← inv_pow, ← mul_pow, ← mul_pow]
            refine pow_le_pow_left₀ (by positivity) ?_ k
            have t : a * ‖x‖ = (a * r) * (r⁻¹ * ‖x‖) := by field_simp
            rw [t, inv_pow (a * r), ← div_eq_mul_inv, ← div_eq_mul_inv, div_div, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ h1 (n := 2)) (sq_nonneg (a * r))]
        _ ≤ ∫ x : Sp n, (2 ^ k * ((a * r) ^ (2 * k))⁻¹) * ((1 + (r⁻¹ * ‖x‖) ^ 2) ^ k)⁻¹ :=
            setIntegral_le_integral (R.1.const_mul _) (.of_forall fun x => by positivity)
        _ = _ := by rw [integral_const_mul, R.2, inv_pow, inv_inv]; ring
    calc _ ≤ _ := (I _).2
      _ ≤ c * |M| * √(a ^ n) * √(2 ^ k * c₀ n k * (r ^ n * ((a * r) ^ (2 * k))⁻¹)) := by gcongr
      _ = c * √(2 ^ k * c₀ n k) * |M| * (a * r) ^ ((n : ℝ) / 2 - k) := by
          have : √(a ^ n) * √(r ^ n * ((a * r) ^ (2 * k))⁻¹) = (a * r) ^ ((n : ℝ) / 2 - k) := by
            rw [← Real.sqrt_mul (by positivity), ← mul_assoc, ← mul_pow, Real.sqrt_eq_rpow,
              ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_neg ar.le, ← Real.rpow_add ar,
              ← Real.rpow_mul ar.le]
            congr 1; push_cast; ring
          rw [Real.sqrt_mul (by positivity), ← this]; ring
      _ ≤ _ := by gcongr

end
end Arche.Lessons.Multipliers.PieceKernel
