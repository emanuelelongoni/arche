import Arche.Lessons.Unbounded.SelfAdjoint
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Small perturbations of self-adjoint operators

Certificate for `ana.unbounded.kato-rellich.proof`: take out the large operator `A + λ`.
-/

namespace Arche.Lessons.Unbounded.KatoRellich

open LinearPMap Filter Topology Basics Closed Adjoint SelfAdjoint Complex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- `A + B` with the domain of `A`, for `D(A) ⊆ D(B)`. -/
def sum (A B : E →ₗ.[ℂ] E) (h : A.domain ≤ B.domain) : E →ₗ.[ℂ] E :=
  ⟨A.domain, A.toFun + B.toFun ∘ₗ Submodule.inclusion h⟩

theorem sum_apply (A B : E →ₗ.[ℂ] E) (h : A.domain ≤ B.domain) (x : A.domain) :
    sum A B h x = A x + B ⟨x, h x.2⟩ := rfl

theorem sum_symmetric {A B : E →ₗ.[ℂ] E} (h : A.domain ≤ B.domain) (hA : Symmetric A)
    (hB : ∀ x y : B.domain, ⟪B x, (y : E)⟫ = ⟪(x : E), B y⟫) : Symmetric (sum A B h) := by
  refine ⟨hA.dense, fun (x : A.domain) (y : A.domain) => ?_⟩
  rw [sum_apply, sum_apply, inner_add_left, inner_add_right, hA.inner_eq]
  exact congrArg _ (hB ⟨x, h x.2⟩ ⟨y, h y.2⟩)

variable [CompleteSpace E]

/-- `1 + T` is surjective for a contraction `T`, by Banach's theorem. -/
theorem surjective_one_add (T : E →L[ℂ] E) {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ < 1)
    (hT : ∀ y, ‖T y‖ ≤ κ * ‖y‖) : Function.Surjective fun x => x + T x := by
  intro y
  let k : NNReal := ⟨κ, h0⟩
  have hc : ContractingWith k fun x => y - T x := by
    refine ⟨by exact_mod_cast h1, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    rw [dist_eq_norm, dist_eq_norm, show y - T u - (y - T v) = T (v - u) by rw [_root_.map_sub]; abel,
      ← norm_neg (u - v), neg_sub]
    exact hT _
  exact ⟨hc.fixedPoint _, by
    have := hc.fixedPoint_isFixedPt
    exact (sub_eq_iff_eq_add.1 this).symm⟩

/-- `L + N = (1 + N L⁻¹) L`. If `N` is smaller than `L`, the image of `L + N` is dense, or
everything, as soon as the image of `L` is. -/
theorem image_add {D : Submodule ℂ E} (L N : D →ₗ[ℂ] E) (hL : Function.Injective L) {κ : ℝ}
    (h0 : 0 ≤ κ) (h1 : κ < 1) (hN : ∀ x, ‖N x‖ ≤ κ * ‖L x‖) :
    (Dense (LinearMap.range L : Set E) → Dense (LinearMap.range (L + N) : Set E)) ∧
    (LinearMap.range L = ⊤ → LinearMap.range (L + N) = ⊤) := by
  -- `T = N L⁻¹` on the image `R` of `L`
  let e : D ≃ₗ[ℂ] LinearMap.range L := LinearEquiv.ofInjective L hL
  have he : ∀ x, (e x : E) = L x := fun x => rfl
  let T₀ : LinearMap.range L →L[ℂ] E := (N ∘ₗ e.symm.toLinearMap).mkContinuous κ fun y => by
    obtain ⟨x, rfl⟩ := e.surjective y
    simpa [he] using hN x
  have hT₀ : ∀ x, T₀ (e x) = N x := fun x => by simp [T₀]
  -- its continuous extension
  have main : Dense (LinearMap.range L : Set E) → ∃ T : E →L[ℂ] E, (∀ x, T (L x) = N x) ∧
      ∀ y, ‖T y‖ ≤ κ * ‖y‖ := fun hd => by
    have dr : DenseRange (LinearMap.range L).subtypeL := by
      have : Set.range (LinearMap.range L).subtypeL = (LinearMap.range L : Set E) :=
        Subtype.range_coe
      rw [DenseRange, this]; exact hd
    have ui : IsUniformInducing (LinearMap.range L).subtypeL := isUniformInducing_val _
    refine ⟨T₀.extend (LinearMap.range L).subtypeL, fun x => ?_, ?_⟩
    · rw [← hT₀, ← ContinuousLinearMap.extend_eq T₀ dr ui]; rfl
    · intro z
      refine dr.induction_on (p := fun y => ‖T₀.extend (LinearMap.range L).subtypeL y‖ ≤ κ * ‖y‖)
        z (isClosed_le (by fun_prop) (by fun_prop)) fun y => ?_
      rw [ContinuousLinearMap.extend_eq T₀ dr ui]
      obtain ⟨x, rfl⟩ := e.surjective y
      rw [hT₀]; exact hN x
  have eq : ∀ T : E →L[ℂ] E, (∀ x, T (L x) = N x) →
      (LinearMap.range (L + N) : Set E) = (fun x => x + T x) '' (LinearMap.range L : Set E) :=
    fun T hT => by
      ext y
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨L x, ⟨x, rfl⟩, by simp [hT]⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, by simp [hT]⟩
  constructor
  · intro hd
    obtain ⟨T, hT, bT⟩ := main hd
    rw [eq T hT]
    exact (surjective_one_add T h0 h1 bT).denseRange.dense_image (by fun_prop) hd
  · intro ht
    obtain ⟨T, hT, bT⟩ := main (by rw [ht]; exact dense_univ)
    refine SetLike.coe_injective ?_
    rw [eq T hT, ht, Submodule.top_coe, Set.image_univ]
    exact (surjective_one_add T h0 h1 bT).range_eq

section Bounds

variable {A B : E →ₗ.[ℂ] E} (h : A.domain ≤ B.domain) {a b : ℝ}

omit [CompleteSpace E] in
/-- Step 1. For large `s` the perturbation is small compared with `A ± is`. -/
theorem small (hA : Symmetric A) (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b)
    (bound : ∀ x : A.domain, ‖B ⟨x, h x.2⟩‖ ≤ a * ‖A x‖ + b * ‖(x : E)‖) :
    ∃ s κ : ℝ, 0 < s ∧ 0 ≤ κ ∧ κ < 1 ∧ ∀ t : ℝ, |t| = s → ∀ x : A.domain,
      ‖B ⟨x, h x.2⟩‖ ≤ κ * ‖A x + ((t : ℂ) * I) • (x : E)‖ := by
  have h1a : 0 < 1 - a := by linarith
  have hs : 0 < (b + 1) / (1 - a) := by positivity
  refine ⟨(b + 1) / (1 - a), a + b / ((b + 1) / (1 - a)), hs, by positivity, ?_, ?_⟩
  · have : b / ((b + 1) / (1 - a)) = (1 - a) * (b / (b + 1)) := by field_simp
    have h2 : b / (b + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    rw [this]; nlinarith
  · intro t ht x
    have h1 := norm_apply_le_image hA t x
    have h2 := norm_le_image hA t x
    rw [ht] at h2
    have h3 : b * ‖(x : E)‖ ≤ b / ((b + 1) / (1 - a)) * ‖A x + ((t : ℂ) * I) • (x : E)‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hs]
      nlinarith
    calc _ ≤ _ := bound x
      _ ≤ a * ‖A x + ((t : ℂ) * I) • (x : E)‖ + _ := add_le_add (by gcongr) h3
      _ = _ := by ring

/-- Step 2. The images of `A + B ± is`. -/
theorem image_sum (hA : Symmetric A) {κ s : ℝ} (hs : s ≠ 0) (h0 : 0 ≤ κ) (h1 : κ < 1)
    (small : ∀ x : A.domain, ‖B ⟨x, h x.2⟩‖ ≤ κ * ‖A x + ((s : ℂ) * I) • (x : E)‖) :
    (Dense (image A ((s : ℂ) * I) : Set E) → Dense (image (sum A B h) ((s : ℂ) * I) : Set E)) ∧
    (image A ((s : ℂ) * I) = ⊤ → image (sum A B h) ((s : ℂ) * I) = ⊤) := by
  let L : A.domain →ₗ[ℂ] E := (shift A ((s : ℂ) * I)).toFun
  have e : (shift (sum A B h) ((s : ℂ) * I)).toFun = L + B.toFun ∘ₗ Submodule.inclusion h := by
    refine LinearMap.ext fun (x : A.domain) => ?_
    change A x + B ⟨x, h x.2⟩ + ((s : ℂ) * I) • (x : E) =
      A x + ((s : ℂ) * I) • (x : E) + B ⟨x, h x.2⟩
    abel
  have := image_add L (B.toFun ∘ₗ Submodule.inclusion h) (injective_image hA hs) h0 h1 small
  rw [← e] at this
  exact this

/-- Step 2: part (a). -/
theorem partA (hA : Symmetric A) (hB : Symmetric B) (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b)
    (bound : ∀ x : A.domain, ‖B ⟨x, h x.2⟩‖ ≤ a * ‖A x‖ + b * ‖(x : E)‖)
    (hs : IsSelfAdjoint A) : IsSelfAdjoint (sum A B h) := by
  obtain ⟨s, κ, s0, h0, h1, sm⟩ := small h hA ha ha1 hb bound
  have n : -s ≠ 0 := neg_ne_zero.2 s0.ne'
  obtain ⟨p, q⟩ := (isSelfAdjoint_iff_image hA s0.ne').1 hs
  exact (isSelfAdjoint_iff_image (sum_symmetric h hA hB.inner_eq) s0.ne').2
    ⟨(image_sum h hA s0.ne' h0 h1 (sm s (abs_of_pos s0))).2 p,
      (image_sum h hA n h0 h1 (sm (-s) (by rw [abs_neg, abs_of_pos s0]))).2 q⟩

/-- Step 2: part (b). -/
theorem partB (hA : Symmetric A) (hB : Symmetric B) (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b)
    (bound : ∀ x : A.domain, ‖B ⟨x, h x.2⟩‖ ≤ a * ‖A x‖ + b * ‖(x : E)‖)
    (hs : IsSelfAdjoint A.closure) : IsSelfAdjoint (sum A B h).closure := by
  obtain ⟨s, κ, s0, h0, h1, sm⟩ := small h hA ha ha1 hb bound
  have n : -s ≠ 0 := neg_ne_zero.2 s0.ne'
  obtain ⟨p, q⟩ := (closure_isSelfAdjoint_iff hA s0.ne').1 hs
  exact (closure_isSelfAdjoint_iff (sum_symmetric h hA hB.inner_eq) s0.ne').2
    ⟨(image_sum h hA s0.ne' h0 h1 (sm s (abs_of_pos s0))).1 p,
      (image_sum h hA n h0 h1 (sm (-s) (by rw [abs_neg, abs_of_pos s0]))).1 q⟩

end Bounds

/-- A closed operator with a lower bound for the lengths has a closed image. -/
theorem image_isClosed_of_bound {A : E →ₗ.[ℂ] E} (hc : A.IsClosed) (c : ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hb : ∀ x : A.domain, δ * ‖(x : E)‖ ≤ ‖A x + c • (x : E)‖) :
    _root_.IsClosed (image A c : Set E) := by
  refine IsSeqClosed.isClosed fun p y hp hl => ?_
  choose x hx using fun n => mem_image.1 (hp n)
  have hsub : ∀ m n, A (x m - x n) + c • ((x m - x n : A.domain) : E) = p m - p n := by
    intro m n
    rw [← hx m, ← hx n]
    exact _root_.map_sub (shift A c).toFun (x m) (x n)
  have hC := hl.cauchySeq
  have hxC : CauchySeq fun n => (x n : E) := by
    rw [Metric.cauchySeq_iff] at hC ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hC (δ * ε) (mul_pos hδ hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h := hN m hm n hn
    rw [dist_eq_norm, ← hsub] at h
    rw [dist_eq_norm]
    exact lt_of_mul_lt_mul_left ((hb (x m - x n)).trans_lt h) hδ.le
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hxC
  have hAz : Tendsto (fun n => A (x n)) atTop (𝓝 (y - c • z)) := by
    refine (hl.sub (hz.const_smul c)).congr fun n => ?_
    rw [← hx n, add_sub_cancel_right]
  obtain ⟨h, e⟩ := isClosed_iff.1 hc x z _ hz hAz
  exact mem_image.2 ⟨⟨z, h⟩, by rw [e, sub_add_cancel]⟩

/-- Step 3 for `A₁ = A - m ≥ 0`: the length formula and the solution of `(A₁ + s) x = y`. -/
theorem positive_part {A : E →ₗ.[ℂ] E} (hs : IsSelfAdjoint A) {m : ℝ}
    (hm : ∀ x : A.domain, m * ‖(x : E)‖ ^ 2 ≤ (⟪A x, (x : E)⟫).re) {s : ℝ} (s0 : 0 < s) :
    (∀ x : A.domain, ‖A x - (m : ℂ) • (x : E)‖ ≤ ‖A x + ((s - m : ℝ) : ℂ) • (x : E)‖) ∧
    (∀ x : A.domain, s * ‖(x : E)‖ ≤ ‖A x + ((s - m : ℝ) : ℂ) • (x : E)‖) ∧
    image A ((s - m : ℝ) : ℂ) = ⊤ := by
  have formula : ∀ x : A.domain, ‖A x - (m : ℂ) • (x : E)‖ ^ 2 + s ^ 2 * ‖(x : E)‖ ^ 2 ≤
      ‖A x + ((s - m : ℝ) : ℂ) • (x : E)‖ ^ 2 := fun x => by
    have e : A x + ((s - m : ℝ) : ℂ) • (x : E) = (A x - (m : ℂ) • (x : E)) + (s : ℂ) • (x : E) := by
      push_cast; module
    have q : (⟪A x - (m : ℂ) • (x : E), (s : ℂ) • (x : E)⟫).re =
        s * ((⟪A x, (x : E)⟫).re - m * ‖(x : E)‖ ^ 2) := by
      rw [inner_smul_right, inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K,
        conj_ofReal, re_ofReal_mul, sub_re, re_ofReal_mul]
      congr 3
      exact (congrArg re (ofReal_pow ‖(x : E)‖ 2).symm).trans (ofReal_re _)
    have n := norm_add_sq (𝕜 := ℂ) (A x - (m : ℂ) • (x : E)) ((s : ℂ) • (x : E))
    rw [e, n, norm_smul, norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have : 0 ≤ s * ((⟪A x, (x : E)⟫).re - m * ‖(x : E)‖ ^ 2) :=
      mul_nonneg s0.le (sub_nonneg.2 (hm x))
    change _ ≤ _ + 2 * (⟪A x - (m : ℂ) • (x : E), (s : ℂ) • (x : E)⟫).re + _
    rw [q]; linarith
  have f2 : ∀ x : A.domain, s * ‖(x : E)‖ ≤ ‖A x + ((s - m : ℝ) : ℂ) • (x : E)‖ := fun x => by
    refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
    rw [mul_pow]; exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) (formula x)
  refine ⟨fun x => ?_, f2, ?_⟩
  · refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
    exact le_trans (le_add_of_nonneg_right (by positivity)) (formula x)
  · have hc : A.IsClosed := isSelfAdjoint_def.1 hs ▸ Adjoint.adjoint_isClosed hs.dense_domain
    rw [← (image_isClosed_of_bound hc _ s0 f2).submodule_topologicalClosure_eq,
      Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro y hy
    obtain ⟨hd, e⟩ := (mem_image_orthogonal hs.dense_domain _ y).1 hy
    -- `y` is in the kernel of `(A₁ + s)* = A₁ + s`
    have g : ∃ hd : y ∈ A.domain, A ⟨y, hd⟩ + ((s - m : ℝ) : ℂ) • y = 0 := by
      rw [conj_ofReal] at e
      have : ∀ T : E →ₗ.[ℂ] E, T = A → (∃ hd : y ∈ T.domain, T ⟨y, hd⟩ + ((s - m : ℝ) : ℂ) • y = 0) →
          ∃ hd : y ∈ A.domain, A ⟨y, hd⟩ + ((s - m : ℝ) : ℂ) • y = 0 := by
        rintro _ rfl h; exact h
      exact this _ (isSelfAdjoint_def.1 hs) ⟨hd, e⟩
    obtain ⟨hd, e⟩ := g
    have := f2 ⟨y, hd⟩
    rw [e, norm_zero] at this
    exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right this s0)

section Lower

variable {A B : E →ₗ.[ℂ] E} (h : A.domain ≤ B.domain) {a b m : ℝ}

/-- Step 3. -/
theorem bijective (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b)
    (bound : ∀ x : A.domain, ‖B ⟨x, h x.2⟩‖ ≤ a * ‖A x‖ + b * ‖(x : E)‖)
    (hs : IsSelfAdjoint A) (hm : ∀ x : A.domain, m * ‖(x : E)‖ ^ 2 ≤ (⟪A x, (x : E)⟫).re) :
    ∃ s₀ δ : ℝ, 0 < s₀ ∧ 0 < δ ∧ ∀ s, s₀ ≤ s →
      (∀ x : A.domain, δ * s * ‖(x : E)‖ ≤ ‖sum A B h x + (s : ℂ) • (x : E)‖) ∧
      Function.Bijective fun x : A.domain => sum A B h x + (s : ℂ) • (x : E) := by
  let b₁ : ℝ := b + (1 + a) * |m|
  have hb₁ : 0 ≤ b₁ := by positivity
  have h1a : 0 < 1 - a := by linarith
  let s₀ : ℝ := (b₁ + 1) / (1 - a)
  let κ : ℝ := a + b₁ / s₀
  have hs₀ : 0 < s₀ := by positivity
  have hκ : κ < 1 := by
    have e : b₁ / s₀ = (1 - a) * (b₁ / (b₁ + 1)) := by simp only [s₀]; field_simp
    have h2 : b₁ / (b₁ + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    simp only [κ]; rw [e]; nlinarith
  have hκ0 : 0 ≤ κ := by positivity
  -- the bound for `B₁ = B + m`
  have bound₁ : ∀ x : A.domain, ‖B ⟨x, h x.2⟩ + (m : ℂ) • (x : E)‖ ≤
      a * ‖A x - (m : ℂ) • (x : E)‖ + b₁ * ‖(x : E)‖ := fun x => by
    have nm : ‖(m : ℂ) • (x : E)‖ = |m| * ‖(x : E)‖ := by
      rw [norm_smul, norm_real, Real.norm_eq_abs]
    have t1 := norm_add_le (B ⟨x, h x.2⟩) ((m : ℂ) • (x : E))
    have t2 : ‖A x‖ ≤ ‖A x - (m : ℂ) • (x : E)‖ + |m| * ‖(x : E)‖ := by
      rw [← nm]; simpa using norm_add_le (A x - (m : ℂ) • (x : E)) ((m : ℂ) • (x : E))
    have t3 := mul_le_mul_of_nonneg_left t2 ha
    rw [nm] at t1
    have := bound x
    simp only [b₁]
    nlinarith
  refine ⟨s₀, 1 - κ, hs₀, by linarith, fun s hs' => ?_⟩
  have s0 : 0 < s := hs₀.trans_le hs'
  obtain ⟨f1, f2, f3⟩ := positive_part hs hm s0
  let L : A.domain →ₗ[ℂ] E := (shift A ((s - m : ℝ) : ℂ)).toFun
  let N : A.domain →ₗ[ℂ] E := B.toFun ∘ₗ Submodule.inclusion h + (m : ℂ) • A.domain.subtype
  have hN : ∀ x, ‖N x‖ ≤ κ * ‖L x‖ := fun x => by
    have h2 : b₁ * ‖(x : E)‖ ≤ b₁ / s₀ * ‖L x‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hs₀, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hb₁
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right hs' (norm_nonneg _)).trans (f2 x)
    calc _ ≤ _ := bound₁ x
      _ ≤ a * ‖L x‖ + b₁ / s₀ * ‖L x‖ := add_le_add (mul_le_mul_of_nonneg_left (f1 x) ha) h2
      _ = _ := by simp only [κ]; ring
  have hL : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have := f2 x
    rw [show A x + ((s - m : ℝ) : ℂ) • (x : E) = 0 from hx, norm_zero] at this
    exact Subtype.ext (norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right this s0))
  have e : ∀ x : A.domain, sum A B h x + (s : ℂ) • (x : E) = (L + N) x := fun x => by
    change A x + B ⟨x, h x.2⟩ + (s : ℂ) • (x : E) =
      A x + ((s - m : ℝ) : ℂ) • (x : E) + (B ⟨x, h x.2⟩ + (m : ℂ) • (x : E))
    push_cast; module
  have low : ∀ x : A.domain, (1 - κ) * s * ‖(x : E)‖ ≤ ‖(L + N) x‖ := fun x => by
    have t : ‖L x‖ - ‖N x‖ ≤ ‖(L + N) x‖ := norm_sub_le_norm_add (L x) (N x)
    have t2 : (1 - κ) * (s * ‖(x : E)‖) ≤ (1 - κ) * ‖L x‖ :=
      mul_le_mul_of_nonneg_left (f2 x) (by linarith)
    linarith [hN x]
  simp only [e]
  refine ⟨low, ?_, LinearMap.range_eq_top.1 ((image_add L N hL hκ0 hκ hN).2 f3)⟩
  change Function.Injective (L + N)
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have := low x
  rw [hx, norm_zero] at this
  exact Subtype.ext (norm_le_zero_iff.1
    (nonpos_of_mul_nonpos_right this (mul_pos (by linarith) s0)))

omit [CompleteSpace E] in
/-- Step 4, for a symmetric operator `C` for which Step 3 holds. -/
theorem positive {C : E →ₗ.[ℂ] E} (hC : Symmetric C) {s₀ δ : ℝ} (hs₀ : 0 < s₀) (hδ : 0 < δ)
    (low : ∀ s, s₀ ≤ s → ∀ x : C.domain, δ * s * ‖(x : E)‖ ≤ ‖C x + (s : ℂ) • (x : E)‖)
    (bij : ∀ s, s₀ ≤ s → Function.Bijective fun x : C.domain => C x + (s : ℂ) • (x : E))
    (x : C.domain) : 0 ≤ (⟪C x + (s₀ : ℂ) • (x : E), (x : E)⟫).re := by
  set y : E := C x + (s₀ : ℂ) • (x : E) with hy
  -- `g s = R_s y`
  have ex : ∀ s, ∃ u : C.domain, s₀ ≤ s → C u + (s : ℂ) • (u : E) = y := fun s => by
    by_cases hs : s₀ ≤ s
    · obtain ⟨u, hu⟩ := (bij s hs).2 y; exact ⟨u, fun _ => hu⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose g hg using ex
  have g0 : g s₀ = x := (bij s₀ le_rfl).1 (hg s₀ le_rfl)
  let φ : ℝ → ℝ := fun s => (⟪y, (g s : E)⟫).re
  have pos : ∀ s, s₀ ≤ s → 0 < δ * s := fun s hs => mul_pos hδ (hs₀.trans_le hs)
  have size : ∀ s, s₀ ≤ s → ‖(g s : E)‖ ≤ ‖y‖ / (δ * s) := fun s hs => by
    rw [le_div_iff₀ (pos s hs), mul_comm, ← hg s hs]; exact low s hs (g s)
  -- `φ s - φ r = (r - s) ⟨R_r y, R_s y⟩`
  have diff : ∀ s r, s₀ ≤ s → s₀ ≤ r → φ s - φ r = (r - s) * (⟪(g r : E), (g s : E)⟫).re := by
    intro s r hs hr
    have e1 : φ s = (⟪C (g r), (g s : E)⟫).re + r * (⟪(g r : E), (g s : E)⟫).re := by
      simp only [φ]
      rw [← hg r hr, inner_add_left, inner_smul_left, conj_ofReal, add_re, re_ofReal_mul]
    have e2 : φ r = (⟪C (g r), (g s : E)⟫).re + s * (⟪(g r : E), (g s : E)⟫).re := by
      simp only [φ]
      rw [← hg s hs, ← inner_conj_symm, conj_re, inner_add_right, inner_smul_right, add_re,
        re_ofReal_mul, hC.inner_eq]
    rw [e1, e2]; ring
  -- `R_s y → R_r y`
  have cont : ∀ r, s₀ ≤ r → Tendsto (fun s => (g s : E)) (𝓝[Set.Ici s₀] r) (𝓝 (g r)) := by
    intro r hr
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have b : ∀ᶠ s in 𝓝[Set.Ici s₀] r, ‖(g s : E) - g r‖ ≤ |r - s| * ‖(g r : E)‖ / (δ * s₀) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs : s₀ ≤ s := hs
      have e : C (g s - g r) + (s : ℂ) • ((g s - g r : C.domain) : E) =
          ((r - s : ℝ) : ℂ) • (g r : E) := by
        rw [LinearPMap.map_sub, Submodule.coe_sub, smul_sub]
        have h1 := hg s hs
        have h2 := hg r hr
        have : C (g s) - C (g r) + ((s : ℂ) • (g s : E) - (s : ℂ) • (g r : E)) =
          (C (g s) + (s : ℂ) • (g s : E)) - (C (g r) + (r : ℂ) • (g r : E)) +
            ((r - s : ℝ) : ℂ) • (g r : E) := by push_cast; module
        rw [this, h1, h2, sub_self, zero_add]
      have l := low s hs (g s - g r)
      rw [e, norm_smul, norm_real, Real.norm_eq_abs, Submodule.coe_sub] at l
      rw [le_div_iff₀ (pos s₀ le_rfl), mul_comm]
      refine le_trans ?_ l
      gcongr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) b ?_
    have : Continuous fun s : ℝ => |r - s| * ‖(g r : E)‖ / (δ * s₀) := by fun_prop
    simpa using (this.tendsto r).mono_left nhdsWithin_le_nhds
  have der : ∀ r, s₀ ≤ r → HasDerivWithinAt φ (-‖(g r : E)‖ ^ 2) (Set.Ici s₀) r := fun r hr => by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have t : Tendsto (fun s => -(⟪(g r : E), (g s : E)⟫).re) (𝓝[Set.Ici s₀ \ {r}] r)
        (𝓝 (-‖(g r : E)‖ ^ 2)) := by
      have t1 := (cont r hr).mono_left (nhdsWithin_mono r (Set.sdiff_subset (t := {r})))
      have t2 := ((continuous_re.tendsto _).comp
        ((tendsto_const_nhds (x := (g r : E))).inner (𝕜 := ℂ) t1)).neg
      have e : (⟪(g r : E), (g r : E)⟫).re = ‖(g r : E)‖ ^ 2 := by
        exact inner_self_eq_norm_sq (𝕜 := ℂ) (g r : E)
      rw [e] at t2
      exact t2
    refine t.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have ne : s - r ≠ 0 := sub_ne_zero.2 hs.2
    rw [slope_def_field, diff s r hs.1 hr]
    field_simp
    ring
  have anti : AntitoneOn φ (Set.Ici s₀) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici s₀) (fun r hr => (der r hr).continuousWithinAt)
      (fun r hr => (der r (interior_subset hr)).mono interior_subset)
      (fun r _ => by have := sq_nonneg ‖(g r : E)‖; linarith)
  have zero : Tendsto φ atTop (𝓝 0) := by
    have t : Tendsto (fun s : ℝ => ‖y‖ * (‖y‖ / (δ * s))) atTop (𝓝 0) := by
      have : Tendsto (fun s : ℝ => δ * s) atTop atTop := tendsto_id.const_mul_atTop hδ
      simpa using (this.const_div_atTop ‖y‖).const_mul ‖y‖
    refine squeeze_zero_norm' ?_ t
    filter_upwards [eventually_ge_atTop s₀] with s hs
    exact ((abs_re_le_norm _).trans (norm_inner_le_norm _ _)).trans (by gcongr; exact size s hs)
  have : 0 ≤ φ s₀ := le_of_tendsto zero (by
    filter_upwards [eventually_ge_atTop s₀] with s hs
    exact anti (Set.mem_Ici.2 le_rfl) hs hs)
  simpa only [φ, g0] using this

end Lower

/-- **ana.unbounded.kato-rellich.proof.** Parts (a), (b) and (c). -/
theorem katoRellich (A B : E →ₗ.[ℂ] E) (hA : Symmetric A) (hB : Symmetric B)
    (h : A.domain ≤ B.domain) (a b : ℝ) (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b)
    (bound : ∀ x : A.domain, ‖B ⟨x, h x.2⟩‖ ≤ a * ‖A x‖ + b * ‖(x : E)‖) :
    (IsSelfAdjoint A → IsSelfAdjoint (sum A B h)) ∧
    (IsSelfAdjoint A.closure → IsSelfAdjoint (sum A B h).closure) ∧
    (IsSelfAdjoint A →
      (∃ m : ℝ, ∀ x : A.domain, m * ‖(x : E)‖ ^ 2 ≤ (⟪A x, (x : E)⟫).re) →
      ∃ m' : ℝ, ∀ x : A.domain, m' * ‖(x : E)‖ ^ 2 ≤ (⟪sum A B h x, (x : E)⟫).re) := by
  refine ⟨partA h hA hB ha ha1 hb bound, partB h hA hB ha ha1 hb bound, fun hs ⟨m, hm⟩ => ?_⟩
  obtain ⟨s₀, δ, hs₀, hδ, H⟩ := bijective h ha ha1 hb bound hs hm
  refine ⟨-s₀, fun x => ?_⟩
  have p := positive (sum_symmetric h hA hB.inner_eq) hs₀ hδ (fun s hs => (H s hs).1)
    (fun s hs => (H s hs).2) x
  rw [inner_add_left, inner_smul_left, conj_ofReal, add_re, re_ofReal_mul] at p
  have e : (⟪(x : E), (x : E)⟫).re = ‖(x : E)‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (x : E)
  rw [e] at p
  linarith

end Arche.Lessons.Unbounded.KatoRellich
